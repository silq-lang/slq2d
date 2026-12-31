// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

// The HQIR frontend of slq2d: what `silq --compile` and `hqir --dump` write,
// read and translated to D on the runtime of the Silq frontend. A file of
// HQIR is a list of functions, each a list of statements on registers in SSA
// form: `$x` holds a classical value, `%x` a quantum one. See README.md.
module hqir2d;

import std.algorithm, std.array, std.range : zip, iota;
import std.ascii : isAlpha, isDigit, isAlphaNum, isHexDigit;
import std.bigint : BigInt;
import std.conv : to, text;
import std.format : format;
import std.string : startsWith, endsWith, strip, stripRight;

// A list that grows, with room that can be used again (`length=0`).
struct List(T){
	T[] room;
	size_t length;
	void put(T x){ if(length==room.length) grow(length+1); room[length++]=x; }
	static if(T.sizeof>16) void put(ref T x){ if(length==room.length) grow(length+1); room[length++]=x; }
	static if(is(const(T):T)) alias Some=const(T)[]; else alias Some=T[];
	void put(Some xs){
		if(length+xs.length>room.length) grow(length+xs.length);
		room[length..length+xs.length]=xs[];
		length+=xs.length;
	}
	// `n` times the same, instead of what it has, or up to `n`.
	void fill(size_t n,T x){ length=0; extend(n,x); }
	void extend(size_t n,T x){ if(n<=length) return; if(n>room.length) grow(n); room[length..n]=x; length=n; }
	T pop(){ return room[--length]; }
	inout(T)[] opSlice() inout { return room[0..length]; }
	ref inout(T) opIndex(size_t i) inout { return room[0..length][i]; }
	void grow(size_t n){
		import core.memory : GC;
		import std.traits : hasIndirections;
		if(n<=room.length) return;
		auto old=room;
		n=max(n,2*old.length,64);
		static if(hasIndirections!T) room=new T[](n); else room=uninitializedArray!(T[])(n);
		room[0..length]=old[0..length];
		if(old.length) GC.free(GC.addrOf(old.ptr)); // (nothing else has it: what is taken out of a list is a copy)
	}
}
// Copies of small arrays, one after the other in large blocks.
struct Copies(T){
	private T[] left;
	T[] keep(const(T)[] xs){
		if(!xs.length) return null;
		if(xs.length>left.length) left=new T[](max(xs.length,4096));
		auto r=left[0..xs.length];
		left=left[xs.length..$];
		r[]=xs[];
		return r;
	}
}

// ---- Tokens ----
// As hqir has them: a line is a statement, `#` starts a comment, what is in brackets is a
// block of its own, and a JSON object (of a `!debug` record) is one token.
enum TK: ubyte{ op, int_, str, ident, reg, block, json }
struct Tok{
	string s;        // an operator, an identifier, a string, the name of a register, a number, a JSON object, or what is in a block, as the text has it
	TK k;
	char sigil;      // of a register; of a block, its opening bracket
	uint line;
	uint length;     // of a block: how many tokens it has, which come right after it,
	uint endLine;    // and where it ends
}
class HqirError: Exception{
	string file; uint line;
	this(string file,uint line,string msg){ super(msg); this.file=file; this.line=line; }
}
private bool identStart(char c){ return c=='.'||c=='_'||isAlpha(c); }
private bool identCont(char c){ return c=='.'||c=='_'||c=='-'||isAlphaNum(c); }
private bool regChar(char c){ return c=='.'||c=='_'||isAlphaNum(c); }

// A text, read line by line: the tokens of one are there until the next one is read. (A program can have tens of millions of them.)
final class Lines{
	string b, file;
	const string[string] rename; // identifiers that are to be others
	size_t pos;
	uint line=1;
	private Tok[] room;
	private uint[] open; // the blocks that are open
	this(string b,string file,const string[string] rename){ this.b=b; this.file=file; this.rename=rename; }
	noreturn fail(string msg){ throw new HqirError(file,line,msg); }
	// The next one, up to the end of a line that is in no brackets; none at the end of the text.
	Tok[] next(){
		size_t n=0, depth=0;
		Tok* put(TK k,string s,char sigil=0){
			if(n==room.length) room.length=n?2*n:64;
			auto t=&room[n++];
			*t=Tok(s,k,sigil,line);
			return t;
		}
		for(;;){
			while(pos<b.length){
				immutable c=b[pos];
				if(c==' '||c=='\t'||c=='\r'){ pos++; continue; }
				if(c=='#'){ while(pos<b.length&&b[pos]!='\n') pos++; continue; }
				break;
			}
			if(pos>=b.length){
				if(depth) fail("unexpected end of file");
				return room[0..n];
			}
			immutable ch=b[pos], start=pos;
			switch(ch){
				case ')', ']', '}':{
					immutable char by=depth?room[open[depth-1]].sigil:'\0';
					if(ch!=(by=='('?')':by=='['?']':'\0')) fail(by?format("open %s with mismatching %s",by,ch):format("%s that closes nothing",ch));
					pos++;
					auto t=&room[open[--depth]];
					t.length=cast(uint)(n-open[depth]-1); t.endLine=line;
					t.s=t.s.ptr[0..b.ptr+start-t.s.ptr];
					continue;
				}
				case '(', '[':
					pos++;
					if(depth==open.length) open.length=depth?2*depth:16;
					open[depth++]=cast(uint)n;
					put(TK.block,b[pos..pos],ch);
					continue;
				case '\n':
					pos++;
					put(TK.op,"\n");
					line++;
					if(!depth) return room[0..n];
					continue;
				case '{':{
					// A JSON object, up to its matching brace (outside its strings).
					auto t=put(TK.json,null);
					int braces=0;
					bool inString=false, escaped=false;
					for(;pos<b.length;pos++){
						immutable d=b[pos];
						if(d=='\n') line++;
						if(inString){
							if(escaped) escaped=false;
							else if(d=='\\') escaped=true;
							else if(d=='"') inString=false;
							continue;
						}
						if(d=='"') inString=true;
						else if(d=='{'||d=='[') braces++;
						else if(d=='}'||d==']'){ if(--braces==0){ pos++; break; } }
					}
					if(braces) fail("invalid JSON");
					t.s=b[start..pos];
					continue;
				}
				case '<', ':':
					if(pos+1<b.length&&b[pos+1]==(ch=='<'?'-':'=')){ pos+=2; put(TK.op,b[start..pos]); continue; }
					if(ch==':') goto case '=';
					break;
				case '=', ',', '!': pos++; put(TK.op,b[start..pos]); continue;
				case '$', '%':
					pos++;
					while(pos<b.length&&regChar(b[pos])) pos++;
					if(pos==start+1) fail(format("expected the name of a register after %s",ch));
					put(TK.reg,b[start+1..pos],ch);
					continue;
				case '"': pos++; put(TK.str,readString(b,pos,line,file)); continue;
				default: break;
			}
			if(isDigit(ch)||(ch=='-'&&pos+1<b.length&&isDigit(b[pos+1]))){
				pos++;
				while(pos<b.length&&isDigit(b[pos])) pos++;
				put(TK.int_,b[start..pos]);
				continue;
			}
			if(identStart(ch)){
				pos++;
				while(pos<b.length&&identCont(b[pos])) pos++;
				auto s=b[start..pos];
				if(rename.length) if(auto p=s in rename) s=*p;
				put(TK.ident,s);
				continue;
			}
			fail(format("unexpected %s",ch));
		}
		assert(0);
	}
}
// A whole number of the text. Most fit into 64 bits.
struct Num{
	long v;
	string large; // (one that does not, in digits)
	this(long v){ this.v=v; }
	this(string s){
		immutable neg=s[0]=='-';
		if(s.length-neg<19){ foreach(c;s[neg..$]) v=10*v+(c-'0'); if(neg) v=-v; return; }
		auto x=BigInt(s);
		if(x>=long.min&&x<=long.max) v=x.toLong(); else large=text(x);
	}
	bool opEquals(long x) const { return !large.length&&v==x; }
	bool opEquals(const Num x) const { return v==x.v&&large==x.large; }
	size_t toHash() const @safe nothrow { return hashOf(large,cast(size_t)v); }
	string toString() const { return large.length?large:text(v); }
}
private string readString(string b,ref size_t pos,uint line,string file){
	import std.utf : encode;
	// (Most have nothing that stands for something else.)
	for(auto i=pos;i<b.length&&b[i]!='\\';i++) if(b[i]=='"'){ auto s=b[pos..i]; pos=i+1; return s; }
	char[] r;
	void fail(string msg){ throw new HqirError(file,line,msg); }
	uint hex(size_t n){
		if(pos+n>b.length) fail("incomplete hexadecimal escape");
		uint v=0;
		foreach(c;b[pos..pos+n]){
			if(!isHexDigit(c)) fail("invalid hexadecimal escape");
			v=v*16+(isDigit(c)?c-'0':(c|0x20)-'a'+10);
		}
		pos+=n;
		return v;
	}
	for(;;){
		if(pos>=b.length) fail("unterminated string");
		immutable c=b[pos++];
		if(c=='"') return r.idup;
		if(c!='\\'){ r~=c; continue; }
		if(pos>=b.length) fail("unterminated string");
		immutable e=b[pos++];
		switch(e){
			case '\\': r~='\\'; break;
			case '"': r~='"'; break;
			case '/': r~='/'; break;
			case '\'': r~='\''; break;
			case '0': r~='\0'; break;
			case 'a': r~='\x07'; break;
			case 'b': r~='\x08'; break;
			case 't': r~='\t'; break;
			case 'n': r~='\n'; break;
			case 'v': r~='\x0B'; break;
			case 'f': r~='\x0C'; break;
			case 'r': r~='\r'; break;
			case 'e': r~='\x1B'; break;
			case 'x': encode(r,cast(dchar)hex(2)); break;
			case 'u':{
				uint v=hex(4);
				if(v>=0xD800&&v<0xDC00){
					if(pos+2>b.length||b[pos..pos+2]!="\\u") fail("unpaired surrogate");
					pos+=2;
					immutable lo=hex(4);
					if(lo<0xDC00||lo>=0xE000) fail("unpaired surrogate");
					v=0x10000+((v-0xD800)<<10)+(lo-0xDC00);
				}
				encode(r,cast(dchar)v);
				break;
			}
			case 'U': encode(r,cast(dchar)hex(8)); break;
			default: fail(format("unknown escape \\%s",e));
		}
	}
}
// A cursor over the tokens of a block, or over those of a text.
struct Lex{
	Tok[] t;
	size_t p;
	uint endLine;
	string file;
	Lines lines; // (where more come from, line by line)
	string text; // of a block: what is in it
	bool any(){
		if(p<t.length) return true;
		if(!lines) return false;
		t=lines.next(); p=0; endLine=lines.line;
		return t.length!=0;
	}
	uint line(){ return any()?t[p].line:endLine; }
	noreturn fail(string msg){ throw new HqirError(file,line,msg); }
	Tok* peek(){ return any()?&t[p]:null; }
	bool tryOp(string s){
		if(!any()||t[p].k!=TK.op) return false;
		auto o=t[p].s;
		if(o.length!=s.length||o[0]!=s[0]||s.length>1&&o[1]!=s[1]) return false;
		p++;
		return true;
	}
	void expectOp(string s){ if(!tryOp(s)) fail(format("expected %s",s=="\n"?"the end of the line":"`"~s~"`")); }
	bool tryIdent(string s){ if(any()&&t[p].k==TK.ident&&t[p].s==s){ p++; return true; } return false; }
	string tryIdent(){ if(any()&&t[p].k==TK.ident) return t[p++].s; return null; }
	string expectIdent(){ if(any()&&t[p].k==TK.ident) return t[p++].s; fail("expected a name"); }
	bool tryInt(out Num v){ if(any()&&t[p].k==TK.int_){ v=Num(t[p++].s); return true; } return false; }
	Num expectInt(){ Num v; if(!tryInt(v)) fail("expected an integer"); return v; }
	long expectLong(){ auto v=expectInt(); if(v.large.length) fail("integer out of range"); return v.v; }
	string expectStr(){ if(any()&&t[p].k==TK.str) return t[p++].s; fail("expected a string"); }
	bool tryBlock(char lp,out Lex sub){
		if(any()&&t[p].k==TK.block&&t[p].sigil==lp){ immutable n=t[p].length; sub=Lex(t[p+1..p+1+n],0,t[p].endLine,file,null,t[p].s); p+=1+n; return true; }
		return false;
	}
	Lex expectBlock(char lp){ Lex sub; if(!tryBlock(lp,sub)) fail(format("expected `%s`",lp)); return sub; }
	void expectEnd(){ if(any()) fail("unexpected "~describe(t[p])); }
}
private string describe(ref Tok t){
	final switch(t.k){
		case TK.op: return t.s=="\n"?"end of the line":"`"~t.s~"`";
		case TK.int_: return t.s;
		case TK.str: return format("%(%s%)",[t.s]);
		case TK.ident: return t.s;
		case TK.reg: return t.sigil~t.s;
		case TK.block: return t.sigil~"…";
		case TK.json: return "{…}";
	}
}

// ---- Values ----
// The type of a quantum value: what its qubits make up.
final class QType{
	enum K{ unit, qubit, vector, tuple }
	K k;
	uint length;   // of a vector
	QType item;    // of a vector
	QType[] items; // of a tuple
	private this(K k){ this.k=k; }
	static QType unit, qubit;
	static this(){ unit=new QType(K.unit); qubit=new QType(K.qubit); }
	// As hqir builds them: what holds no qubits is the unit, a tuple of one type a vector.
	static QType vector(uint n,QType v){
		if(n==0||v.k==K.unit) return unit;
		auto r=new QType(K.vector); r.length=n; r.item=v;
		return r;
	}
	static QType tuple(QType[] items){
		if(!items.length) return unit;
		if(items.all!(x=>x==items[0])){
			if(items[0].k==K.unit) return unit;
			return vector(cast(uint)items.length,items[0]);
		}
		auto r=new QType(K.tuple); r.items=items;
		return r;
	}
	uint qubits(){
		final switch(k){
			case K.unit: return 0;
			case K.qubit: return 1;
			case K.vector: return length*item.qubits();
			case K.tuple: return items.map!(x=>x.qubits()).sum;
		}
	}
	override bool opEquals(Object o){
		auto b=cast(QType)o;
		if(!b||b.k!=k) return false;
		final switch(k){
			case K.unit, K.qubit: return true;
			case K.vector: return length==b.length&&item==b.item;
			case K.tuple: return items.length==b.items.length&&zip(items,b.items).all!(x=>x[0]==x[1]);
		}
	}
	override size_t toHash() @trusted nothrow{
		try return hashOf(toString()); catch(Exception) return 0;
	}
	override string toString(){
		final switch(k){
			case K.unit: return "qt_unit";
			case K.qubit: return "qt_qubit";
			case K.vector: return format("qt_vector[%s](%s)",length,item);
			case K.tuple: return format("qt_tuple(%-(%s,%))",items);
		}
	}
}
// A classical value written out in the text (`literal[…]`).
final class Lit{
	enum K{ null_, bool_, int_, float_, box, func, qtype }
	K k;
	bool b;
	Num i;
	double f;
	Name name;   // the tag of a box, the function of a func
	Lit[] items; // of a box; what a func has been given
	QType qt;
	uint number; // (its number in the table of the words, plus 1)
	this(K k){ this.k=k; }
	override string toString(){
		final switch(k){
			case K.null_: return "null";
			case K.bool_: return b?"true":"false";
			case K.int_: return i.toString();
			case K.float_: return format("%a",f);
			case K.box: return format("box[%s](%-(%s,%))",name.s,items);
			case K.func: return format("func[%s](%-(%s,%))",name?name.s:"",items);
			case K.qtype: return qt.toString();
		}
	}
}
// `float(m, e)` is m·2^e.
double floatOf(Num mantissa,long e){
	import std.math : ldexp;
	// (Exactly, where the mantissa fits a double, as hqir writes them.)
	if(!mantissa.large.length&&mantissa.v>-(1L<<53)&&mantissa.v<1L<<53) return ldexp(cast(double)mantissa.v,cast(int)e);
	auto m=BigInt(mantissa.toString());
	immutable neg=m<0;
	if(neg) m=-m;
	long shift=0;
	while(m>=(BigInt(1)<<53)){ m>>=1; shift++; }
	auto r=ldexp(cast(double)m.toLong(),cast(int)(e+shift));
	return neg?-r:r;
}
Lit parseLit(ref Lex p){
	auto line=p.line;
	if(auto s=p.tryIdent()){
		switch(s){
			case "true", "false": auto r=new Lit(Lit.K.bool_); r.b=s=="true"; return r;
			case "null": return new Lit(Lit.K.null_);
			case "qt_unit": auto r=new Lit(Lit.K.qtype); r.qt=QType.unit; return r;
			case "qt_qubit": auto r=new Lit(Lit.K.qtype); r.qt=QType.qubit; return r;
			case "float":{
				auto sub=p.expectBlock('(');
				auto m=sub.expectInt();
				sub.expectOp(",");
				auto e=sub.expectLong();
				sub.expectEnd();
				auto r=new Lit(Lit.K.float_); r.f=floatOf(m,e);
				return r;
			}
			case "box", "func":{
				auto sub=p.expectBlock('[');
				string name;
				if(s=="box"||sub.any()) name=sub.expectIdent();
				sub.expectEnd();
				auto r=new Lit(s=="box"?Lit.K.box:Lit.K.func);
				if(name.length) r.name=nameOf(name);
				auto args=p.expectBlock('(');
				r.items=parseLits(args);
				return r;
			}
			case "qt_vector":{
				auto sub=p.expectBlock('[');
				auto n=sub.expectLong();
				sub.expectEnd();
				auto args=p.expectBlock('(');
				auto item=parseQType(args);
				args.expectEnd();
				if(n<0||n>uint.max) p.fail("vector length out of range");
				auto r=new Lit(Lit.K.qtype); r.qt=QType.vector(cast(uint)n,item);
				return r;
			}
			case "qt_tuple":{
				auto args=p.expectBlock('(');
				QType[] items;
				foreach(x;parseLits(args)){ if(x.k!=Lit.K.qtype) p.fail("expected a quantum type"); items~=x.qt; }
				auto r=new Lit(Lit.K.qtype); r.qt=QType.tuple(items);
				return r;
			}
			default: throw new HqirError(p.file,line,"unexpected "~s);
		}
	}
	Num v;
	if(p.tryInt(v)){ auto r=new Lit(Lit.K.int_); r.i=v; return r; }
	p.fail(p.any()?"unexpected "~describe(p.t[p.p]):"expected a value");
}
QType parseQType(ref Lex p){
	auto v=parseLit(p);
	if(v.k!=Lit.K.qtype) p.fail("expected a quantum type");
	return v.qt;
}
Lit[] parseLits(ref Lex p){
	Lit[] r;
	while(p.any()){
		r~=parseLit(p);
		if(!p.tryOp(",")) break;
	}
	p.expectEnd();
	return r;
}

// ---- Functions ----
struct Reg{ bool q; uint id; }  // `$` or `%`, numbered in its function
struct Fact{ Reg r; bool v; }    // a condition: that register is 0 or 1
// What a call does with its callee (and the statements that are no calls).
enum Mode: ubyte{
	none,
	measure,      // `call`: may measure
	qfree,        // `qfree_call`
	qfreeRev,     // `qfree_call_rev`
	mfree,        // `mfree_call`
	mfreeRev,     // `mfree_call_rev`
	circuit,      // `circuit_call`: the callee applies its controls itself
	circuitRev,   // `circuit_call_rev`
	classical,    // `classical_call`: what the callee computes classically, without its quantum part
	asClassical,  // `call_as_classical`: the callee on classical values for its qubits
}
enum Kind: ubyte{ abort, cond, literal, builtin, call, csplit, qsplit, cmerge, qmerge, forget, garbagePut, garbageGet }
// A name that the text has: of a function, of a classical builtin, or a tag. Each is there once.
final class Name{
	string s;
	int numbers=int.min; // of a classical builtin: what its brackets take (see `builtinArgs`)
	bool builtin;        // whether the runtime does the function itself
	this(string s){ this.s=s; if(auto p=s in builtinArgs) numbers=*p; builtin=isBuiltin(s); }
	// What the translator knows of it (see `Lowering`).
	Fn f;                // what the program defines it as
	bool aborts, prints; // whether the function can (see `knowEffects`)
	ubyte classical;     // whether it has nothing to do with qubits: 1 if so, 2 if not (see `onlyClassical`)
	uint seen;           // the last search that got to it
	uint[7] made;        // the numbers of its lowered functions, plus 1
	uint value, tag, text; // its numbers in the table of values, in that of the tags and in that of the strings, plus 1
}
Name nameOf(string s){
	static Name[string] all;
	if(auto p=s in all) return *p;
	return all[s]=new Name(s);
}
struct Stmt{
	Fact[] cond;
	Name to;         // the function a call calls (none: the first classical argument is the function), or the builtin
	Name tag;        // in a box builtin's brackets, or the function of a `func`
	Lit lit;         // of a literal
	Num[] ints;      // the numbers in a builtin's brackets: `int_linear[b, c…]`, `int_bit_and[b]`
	string why;      // of an abort, if it says
	Reg[] cret, qret, cargs, qcargs, qiargs;
	int gout=-1, gin=-1; // garbage it puts away or takes back
	int save=-1;     // of a computation that has its uncomputation in the same function: where what it takes is kept (see `pairs`)
	int restore=-1;  // of that uncomputation: where it finds what it gives back
	uint at;         // where it is in the source that the program was made from (see `Program.places`)
	uint line;       // and in the file of HQIR
	Kind kind;
	Mode mode;
	bool never;      // `if[0]`
	bool whole;      // a call of a whole function (`measure`) that was a classical call and a quantum one (see `mergeCalls`)
	bool qfreeWhole; // of those, one whose quantum call was `qfree`
	string fn() const { return to?to.s:null; }
}
// A place where the function `fn` of HQIR was called, which is there no more.
struct Where{ string file; int line; string fn; bool loop; }
// A place in the source: for what hqir has put into another function, with the calls that it was in, the innermost first.
struct Place{ string file; int line; bool known; Where[] calls; }
final class Fn{
	string name;
	Reg[] cargs, qcargs, qiargs, cret, qret;
	bool loop; // (`[silq-loop]`)
	Stmt[] body;
	uint ncregs, nqregs;
	string file;
	uint line;
	Stmt[] quantum; bool quantumKnown; // see `quantumPart`
}
final class Program{
	Fn[string] fns;
	string[] order;             // as they come in the files
	Place[] places=[Place()];   // where statements are in the source (`Stmt.at`; 0: nothing says it)
	// The file and the line of a statement, for messages.
	string fileOf(Fn f,ref const Stmt s){ return s.at&&places[s.at].known?places[s.at].file:f.file; }
	uint lineOf(ref const Stmt s){ return s.at&&places[s.at].known?places[s.at].line:s.line; }
}
// The builtins of `hqir`'s table that are classical, and how many numbers
// their brackets take (-1: a bias and any number of coefficients; -2: an
// optional bias; -3: a tag; -4: an optional function name).
immutable int[string] builtinArgs;
shared static this(){
	int[string] r;
	r["bool_xor"]=0;
	r["int_linear"]=-1;
	foreach(n;["int_mul","int_div","int_mod","int_pow","int_gcd","int_cmp_eq","int_cmp_lt"]) r[n]=0;
	foreach(n;["int_bit_xor","int_bit_or","int_bit_and"]) r[n]=-2;
	foreach(n;["float_neg","float_add","float_sub","float_mul","float_div","float_pow","float_sqrt","float_cbrt","float_hypot2","float_hypot3",
		"float_exp","float_exp2","float_expm1","float_log","float_log1p","float_log10","float_log2","float_sin","float_cos","float_tan",
		"float_asin","float_acos","float_atan","float_atan2","float_cosh","float_sinh","float_tanh","float_acosh","float_asinh","float_atanh",
		"float_erf","float_erfc","float_tgamma","float_lgamma","float_floor_int","float_ceil_int","float_nearest_int_even","float_from_int",
		"float_cmp_eq","float_cmp_lt"]) r[n]=0;
	foreach(n;["box","box_repeat","box_cat","box_index","box_replace","box_slice","box_reverse"]) r[n]=-3;
	r["func"]=-4;
	foreach(n;["qt_size","qt_dummy","qt_tuple","qt_vector","qt_array"]) r[n]=0;
	builtinArgs=cast(immutable)r;
}
// Reads the functions of HQIR `text` (from `file`) into `prog`.
void read(Program prog,string text,string file,const string[string] rename=null){
	auto quiet=NoCollections(true);
	(new Reader(prog,text,file,rename)).read();
}
// What a program is read into is needed up to the end, and it is translated in lists that are used again: there is next to nothing to collect.
private struct NoCollections{
	import core.memory : GC;
	@disable this(this);
	this(bool){ GC.disable(); }
	~this(){ GC.enable(); }
}
private final class Reader{
	Program prog;
	string file;
	Lex lx;
	this(Program prog,string text,string file,const string[string] rename){ this.prog=prog; this.file=file; lx=Lex(null,0,0,file,new Lines(text,file,rename)); }
	void read(){
		// The records that `!loc N` refers to: a place, in a function that was put there by the call of `inlined`, and the functions.
		static struct Record{ string file; int line; long inlined=-1; bool known; Where[] calls; }
		Record[long] records;
		long[2][long] inlines; // the function, and the place of the call
		Where[long] scopes;
		Where[] callsOf(long at){
			auto q=at in records;
			if(!q) return null;
			if(q.known) return q.calls;
			q.known=true; // (also if they name each other in a circle)
			if(auto i=q.inlined in inlines) if(auto o=(*i)[1] in records){
				auto w=(*i)[0] in scopes;
				auto here=Where(o.file,o.line,w?w.fn:null,w?w.loop:false);
				auto more=callsOf((*i)[1]);
				q=at in records;
				q.calls=[here]~more;
			}
			return q.calls;
		}
		scope(success) foreach(n,at;recordAt) if(auto q=n in records) prog.places[at]=Place(q.file,q.line,true,callsOf(n));
		while(lx.any()){
			if(lx.tryOp("\n")) continue;
			if(lx.tryOp("!")){
				// A `!debug` record: what the text says of scopes and places (`!debug location N {"file":…,"line":…}`,
				// which statements refer to as `!loc N`).
				if(!lx.tryIdent("debug")) lx.fail("expected `!debug`");
				auto what=lx.tryIdent("location")?0:lx.tryIdent("inline_scope")?1:lx.tryIdent("function_scope")?2:-1;
				if(what>=0){
					Num v;
					if(lx.tryInt(v)){
						immutable n=v.v;
						if(auto t=lx.peek()) if(t.k==TK.json){
							try{
								import std.json : parseJSON, JSONType;
								auto j=parseJSON(t.s);
								string word(string k){ if(auto x=k in j) if(x.type==JSONType.string) return x.str; return null; }
								long number(string k){ if(auto x=k in j) if(x.type==JSONType.integer) return x.integer; return -1; }
								if(what==0){ immutable l=number("line"); records[n]=Record(word("file"),l>0&&l<=int.max?cast(int)l:0,number("inlined")); }
								else if(what==1) inlines[n]=[number("origin"),number("location")];
								else{
									bool loop=false;
									if(auto x="attributes" in j) if(x.type==JSONType.array) foreach(a;x.array) if(a.type==JSONType.string&&a.str=="silq-loop") loop=true;
									scopes[n]=Where(null,0,word("function"),loop);
								}
							}catch(Exception){}
						}
					}
				}
				while(lx.any()&&!lx.tryOp("\n")) lx.p++;
				continue;
			}
			immutable line=lx.line;
			if(!lx.tryIdent("def")) lx.fail("expected `def`");
			auto f=function_(line);
			if(f.name in prog.fns) throw new HqirError(file,line,format("function %s defined twice",f.name));
			prog.fns[f.name]=f;
			prog.order~=f.name;
		}
	}
	// Places: by their file and line, and by the numbers of the records.
	static struct Key{ string file; int line; }
	uint[Key] placeAt; Key lastPlace; uint lastAt;
	uint[long] recordAt;
	uint place(string file,int line){
		if(lastAt&&line==lastPlace.line&&file==lastPlace.file) return lastAt;
		lastPlace=Key(file,line);
		if(auto p=lastPlace in placeAt) return lastAt=*p;
		lastAt=cast(uint)prog.places.length;
		prog.places~=Place(file,line,true);
		return placeAt[lastPlace]=lastAt;
	}
	uint record(long n){
		if(auto p=n in recordAt) return *p;
		immutable at=cast(uint)prog.places.length;
		prog.places~=Place();
		return recordAt[n]=at;
	}
	// The registers of the function that is read: by their names, numbered as they come. Most names are numbers; the others are in a
	// table with open addressing. (`fn`: what a function that was read before has put there counts as nothing.)
	Fn f; uint fn;
	static struct Numbered{ uint fn, id; }
	Numbered[][2] numbered;
	static struct Named{ string name; uint fn, id; bool q; }
	Named[] named; size_t names;
	uint number(bool q,string name){
		uint fresh(){ return q?f.nqregs++:f.ncregs++; }
		if(name.length<7&&(name[0]!='0'||name.length==1)){
			uint v=0; bool all=true;
			foreach(c;name){ if(!isDigit(c)){ all=false; break; } v=10*v+(c-'0'); }
			if(all){
				if(v>=numbered[q].length) numbered[q].length=max(v+1,2*numbered[q].length,1024);
				auto t=&numbered[q][v];
				if(t.fn!=fn) *t=Numbered(fn,fresh());
				return t.id;
			}
		}
		if(2*(names+1)>named.length){
			auto old=named;
			named=new Named[](max(2*old.length,256));
			foreach(ref o;old) if(o.fn==fn) *find(o.q,o.name)=o;
		}
		auto t=find(q,name);
		if(t.fn!=fn){ *t=Named(name,fn,fresh(),q); names++; }
		return t.id;
	}
	Named* find(bool q,string name){
		uint h=q;
		foreach(c;name) h=(h^c)*0x01000193;
		for(size_t i=h^h>>15;;i++){
			auto t=&named[i&named.length-1];
			if(t.fn!=fn||t.q==q&&t.name==name) return t;
		}
	}
	// The registers that come next: classical ones in `cs`, quantum ones in `qs`. Gives whether a classical one comes after a quantum one.
	List!Reg cs, qs;
	bool regs(ref Lex q,bool end){
		cs.length=0; qs.length=0;
		bool after=false;
		while(q.any()&&q.t[q.p].k==TK.reg){
			auto t=&q.t[q.p++];
			if(t.sigil=='%') qs.put(Reg(true,number(true,t.s)));
			else{ after|=qs.length!=0; cs.put(Reg(false,number(false,t.s))); }
			if(!q.tryOp(",")) break;
		}
		if(end) q.expectEnd();
		return after;
	}
	Copies!Reg copies;
	Reg[] quantumOnes(ref Lex q){
		regs(q,false);
		if(cs.length) q.fail("expected a quantum register");
		return copies.keep(qs[]);
	}
	static void garbage(ref Lex q){ Num v; while(q.tryInt(v)) if(!q.tryOp(",")) break; }
	int[long] largeNumbers; // (of garbage: numbered, where they are too large)
	int garbageNumber(ref Lex q){
		immutable g=q.expectLong();
		if(g<int.max/2) return g<0?-1:cast(int)g;
		if(auto p=g in largeNumbers) return *p;
		return largeNumbers[g]=int.max/2+cast(int)largeNumbers.length;
	}
	List!Stmt body;
	Fn function_(uint line){
		f=new Fn; fn++; names=0;
		auto p=&lx;
		f.name=p.expectIdent();
		f.file=file; f.line=line;
		Lex sub;
		if(p.tryBlock('(',sub)){
			if(regs(sub,true)) sub.fail("a classical argument after a quantum one");
			f.cargs=copies.keep(cs[]); f.qcargs=copies.keep(qs[]);
		}
		if(p.tryOp("<-")) f.qiargs=quantumOnes(*p);
		if(p.tryOp("!")){ if(!p.tryIdent("garbage_in")) p.fail("expected `garbage_in`"); garbage(*p); }
		while(p.tryBlock('[',sub)){ if(sub.expectIdent()=="silq-loop") f.loop=true; sub.expectEnd(); }
		p.expectOp("\n");
		body.length=0;
		for(;;){
			if(p.tryOp("\n")) continue;
			if(!p.any()) break;
			if(p.tryOp("!")){ meta(); continue; }
			if(p.tryIdent("return")) break;
			body.put(Stmt.init);
			statement(body[body.length-1]);
		}
		f.body=body[].dup;
		regs(*p,false);
		f.qret=copies.keep(qs[]); f.cret=copies.keep(cs[]);
		if(p.tryOp("!")){ if(!p.tryIdent("garbage_out")) p.fail("expected `garbage_out`"); garbage(*p); }
		if(p.any()) p.expectOp("\n");
		return f;
	}
	// What is said of the function: the name that Silq has for it, registers that are 0 or 1 for certain, what is equivalent
	// to what, and which registers hold which variable of the source. None of it is needed.
	void meta(){
		auto kw=lx.expectIdent();
		switch(kw){
			case "func_name": lx.expectStr(); lx.expectOp("\n"); return;
			case "const_0", "const_1": regs(lx,false); lx.expectOp("\n"); return;
			case "equiv", "var": while(lx.any()&&!lx.tryOp("\n")) lx.p++; return;
			default: lx.fail("unknown `!"~kw~"`");
		}
	}
	// (Many literals are the same ones.)
	Lit[string] lits;
	Lit literal(ref Lex a,string text){
		if(auto p=text in lits){ a.p=a.t.length; return *p; }
		auto l=parseLit(a);
		if(!a.any()) lits[text]=l;
		return l;
	}
	List!Fact facts; Copies!Fact factCopies;
	void statement(ref Stmt s){
		auto p=&lx;
		s.line=p.line;
		if(p.tryIdent("if")){
			auto c=p.expectBlock('[');
			Num v;
			if(c.tryInt(v)){
				// `if[0]` never runs, `if[1]` always does.
				if(v==0) s.never=true;
				else if(!(v==1)) c.fail("expected 0 or 1");
				c.expectEnd();
			}else{
				facts.length=0;
				while(c.any()){
					auto t=c.peek();
					if(t.k!=TK.reg) c.fail("expected a register");
					c.p++;
					immutable q=t.sigil=='%';
					auto r=Reg(q,number(q,t.s));
					c.expectOp("=");
					auto x=c.expectInt();
					if(!(x==0||x==1)) c.fail("expected 0 or 1");
					facts.put(Fact(r,x==1));
					if(!c.tryOp(",")) break;
				}
				c.expectEnd();
				s.cond=factCopies.keep(facts[]);
			}
		}
		string name=p.tryIdent();
		if(name is null){
			regs(*p,false);
			s.qret=copies.keep(qs[]); s.cret=copies.keep(cs[]);
			p.expectOp(":=");
			name=p.expectIdent();
		}
		Lex a;
		immutable bracket=p.tryBlock('[',a);
		void call(Mode m){ s.kind=Kind.call; s.mode=m; if(bracket&&a.any()) s.to=nameOf(a.expectIdent()); }
		switch(name){
			case "abort":
				s.kind=Kind.abort;
				if(bracket&&a.any()) s.why=a.expectStr();
				break;
			case "cond": s.kind=Kind.cond; break;
			case "csplit": s.kind=Kind.csplit; break;
			case "qsplit": s.kind=Kind.qsplit; break;
			case "cmerge": s.kind=Kind.cmerge; break;
			case "qmerge": s.kind=Kind.qmerge; break;
			case "autoforget": s.kind=Kind.forget; break;
			case "garbage_put": s.kind=Kind.garbagePut; break;
			case "garbage_get": s.kind=Kind.garbageGet; break;
			case "literal":
				s.kind=Kind.literal;
				if(!bracket) p.fail("expected `[`");
				s.lit=literal(a,a.text);
				break;
			case "call": call(Mode.measure); break;
			case "qfree_call": call(Mode.qfree); break;
			case "qfree_call_rev": call(Mode.qfreeRev); break;
			case "mfree_call": call(Mode.mfree); break;
			case "mfree_call_rev": call(Mode.mfreeRev); break;
			case "circuit_call": call(Mode.circuit); break;
			case "circuit_call_rev": call(Mode.circuitRev); break;
			case "classical_call": call(Mode.classical); break;
			case "call_as_classical": call(Mode.asClassical); break;
			default:
				auto b=nameOf(name);
				if(b.numbers==int.min) p.fail("unknown operation "~name);
				s.kind=Kind.builtin;
				s.to=b;
				if(bracket) switch(b.numbers){
					case 0: break;
					case -1:
						s.ints~=a.expectInt();
						while(a.tryOp(",")) s.ints~=a.expectInt();
						break;
					case -2:{ Num v; if(a.tryInt(v)) s.ints~=v; break; }
					case -3: s.tag=nameOf(a.expectIdent()); break;
					case -4: if(a.any()) s.tag=nameOf(a.expectIdent()); break;
					default: assert(0);
				}
				if(b.numbers==-1&&!s.ints.length) p.fail("expected the numbers of int_linear");
				if(b.numbers==-3&&!s.tag) p.fail("expected a tag");
				break;
		}
		if(bracket) a.expectEnd();
		Lex b;
		if(p.tryBlock('(',b)){
			if(regs(b,true)) b.fail("a classical argument after a quantum one");
			s.cargs=copies.keep(cs[]); s.qcargs=copies.keep(qs[]);
		}
		if(p.tryOp("<-")) s.qiargs=quantumOnes(*p);
		while(p.tryOp("!")){
			auto kw=p.expectIdent();
			switch(kw){
				case "loc":{
					Num v;
					if(p.tryInt(v)){ if(v.v>=0) s.at=record(v.v); break; } // (a location record: see `read`)
					auto where=p.expectStr();
					p.expectOp(",");
					s.at=place(where,cast(int)p.expectLong());
					break;
				}
				case "garbage_out": s.gout=garbageNumber(*p); break;
				case "garbage_in": s.gin=garbageNumber(*p); break;
				default: p.fail("unknown annotation `!"~kw~"`");
			}
		}
		if(p.any()) p.expectOp("\n");
	}
}

// ---- Forgets as uncomputations ----
// As hqir's materialize_forgets (which hqir runs on everything it reads, so
// that what it dumps has none): each `autoforget` goes, and right after the
// last use of what it forgets come the reverses of the statements that
// computed that, the last first, with copies (`dup`) of what is consumed on
// the way where it is needed again. A function is then one that can be
// reversed, and its forgets uncompute. Where that cannot be done (a forget of
// what a measurement or a consumed argument made), the function stays as it
// is: a forget then goes as one that the rows tell apart (`hqForget`), and the
// function cannot be reversed.
private final class Edit{
	List!Stmt st;                 // by key; 0 and 1 are the ends
	List!uint next, prev;
	enum uint none=uint.max;
	List!uint producer, consumer; // of a quantum register: its statement
	uint qregs;
	int gregs;
	// (The lists are used for one function after the other.)
	void begin(Fn f){
		st.length=0; st.put(Stmt.init); st.put(Stmt.init);
		next.length=0; next.put(1); next.put(1);
		prev.length=0; prev.put(0); prev.put(0);
		producer.length=0; consumer.length=0;
		qregs=0; gregs=0;
		foreach(i;0..f.nqregs) fresh();
		foreach(ref s;f.body){ insertBefore(1,s); if(s.gin>=gregs) gregs=s.gin+1; if(s.gout>=gregs) gregs=s.gout+1; }
	}
	void keys(ref List!uint r){ r.length=0; for(auto k=next[0];k!=1;k=next[k]) r.put(k); }
	void note(uint k){ foreach(r;st[k].qret) producer[r.id]=k; foreach(r;st[k].qiargs) consumer[r.id]=k; }
	void unnote(uint k){
		foreach(r;st[k].qret) if(producer[r.id]==k) producer[r.id]=none;
		foreach(r;st[k].qiargs) if(consumer[r.id]==k) consumer[r.id]=none;
	}
	uint insertBefore(uint at,Stmt s){
		immutable k=cast(uint)st.length, p=prev[at];
		st.put(s);
		next.put(at); prev.put(p);
		next[p]=k; prev[at]=k;
		note(k);
		return k;
	}
	uint insertAfter(uint at,Stmt s){ return insertBefore(next[at],s); }
	void remove(uint k){ unnote(k); next[prev[k]]=next[k]; prev[next[k]]=prev[k]; }
	// Another statement in its place, with registers renamed (`subst_stmt`).
	void rename(uint k,uint from,uint to){
		unnote(k);
		auto s=&st[k];
		foreach(ref x;s.cond) if(x.r.q&&x.r.id==from) x.r.id=to;
		void change(Reg[] rs){ foreach(ref r;rs) if(r.id==from) r.id=to; }
		change(s.qcargs); change(s.qiargs); change(s.qret);
		note(k);
	}
	Reg fresh(){ producer.put(none); consumer.put(none); return Reg(true,qregs++); }
	// Of `materializeForgets`: what is known of the quantum registers, and where each is recomputed into; the statements that are undone.
	enum Is: ubyte{ alive=1, recomputed=2, twice=4, forgotten=8, pending=16, wanted=32 }
	List!ubyte flags; List!uint into, constant, index, order; List!bool undone;
	List!uint all, stack, found, wanted; List!(uint[2]) pairs;
	ref ubyte flag(uint r){ if(flags.length<=r){ flags.extend(r+1,0); into.extend(r+1,none); constant.extend(r+1,none); } return flags[r]; }
	void number(){ keys(all); index.fill(st.length,none); foreach(i,k;all[]) index[k]=cast(uint)i; }
}
// What a statement is: one that maps basis states to basis states, with
// nothing but a permutation (qfree).
private bool qfreeStmt(ref const Stmt s){
	final switch(s.kind){
		case Kind.csplit, Kind.cmerge, Kind.qsplit, Kind.qmerge, Kind.garbagePut, Kind.garbageGet: return true;
		case Kind.call: return s.mode==Mode.qfree||s.mode==Mode.qfreeRev;
		case Kind.abort, Kind.cond, Kind.literal, Kind.builtin, Kind.forget: return false;
	}
}
// The reverse of a statement's operation (`try_reverse`); false where there is none.
private bool reversedOp(ref Stmt t){
	final switch(t.kind){
		case Kind.csplit: t.kind=Kind.cmerge; return true;
		case Kind.cmerge: t.kind=Kind.csplit; return true;
		case Kind.qsplit: t.kind=Kind.qmerge; return true;
		case Kind.qmerge: t.kind=Kind.qsplit; return true;
		case Kind.garbagePut: t.kind=Kind.garbageGet; return true;
		case Kind.garbageGet: t.kind=Kind.garbagePut; return true;
		case Kind.call:
			final switch(t.mode){
				case Mode.qfree: if(!selfAdjoint(t.fn)) t.mode=Mode.qfreeRev; return true;
				case Mode.qfreeRev: t.mode=Mode.qfree; return true;
				case Mode.mfree: if(!selfAdjoint(t.fn)) t.mode=Mode.mfreeRev; return true;
				case Mode.mfreeRev: t.mode=Mode.mfree; return true;
				case Mode.circuit: t.mode=Mode.circuitRev; return true;
				case Mode.circuitRev: t.mode=Mode.circuit; return true;
				case Mode.measure, Mode.none, Mode.classical, Mode.asClassical: return false;
			}
		case Kind.abort, Kind.cond, Kind.literal, Kind.builtin, Kind.forget: return false;
	}
}
bool selfAdjoint(string fn){ return fn=="qbuiltin.I"||fn=="qbuiltin.X"||fn=="qbuiltin.Y"||fn=="qbuiltin.H"; }
// The condition under which a statement consumes its i-th quantum argument, or makes its i-th result.
private Fact[] consumedUnder(ref const Stmt s,size_t i){
	auto r=s.cond.dup;
	if(s.kind==Kind.cmerge&&s.cargs.length) r~=Fact(s.cargs[0],i==1);
	if(s.kind==Kind.qmerge&&s.qcargs.length) r~=Fact(s.qcargs[0],i==1);
	return r;
}
private Fact[] madeUnder(ref const Stmt s,size_t i){
	auto r=s.cond.dup;
	if(s.kind==Kind.csplit&&s.cargs.length) r~=Fact(s.cargs[0],i==1);
	if(s.kind==Kind.qsplit&&s.qcargs.length) r~=Fact(s.qcargs[0],i==1);
	return r;
}
private Stmt dupStmt(Reg to,Reg from,Fact[] cond,ref const Stmt at){
	Stmt d;
	d.cond=cond; d.kind=Kind.call; d.mode=Mode.qfree; d.to=nameOf("qbuiltin.dup");
	d.qret=[to]; d.qcargs=[from]; d.at=at.at; d.line=at.line;
	return d;
}
// `garbage_put <- %x !garbage_out g` and `%y := garbage_get !garbage_in g` after it: what is put away is there all the time, and has another
// name from there on.
void garbageStays(Fn f){
	if(!f.body.any!((ref s)=>s.kind==Kind.garbageGet)) return;
	size_t[int] put;
	uint[uint] now;
	auto gone=new bool[](f.body.length);
	void named(Reg[] rs){ foreach(ref r;rs) if(r.q) if(auto p=r.id in now) r.id=*p; }
	foreach(i,ref s;f.body){
		foreach(ref x;s.cond) if(x.r.q) if(auto p=x.r.id in now) x.r.id=*p;
		named(s.qcargs); named(s.qiargs);
		if(s.never) continue;
		if(s.kind==Kind.garbagePut&&s.gout>=0&&s.qiargs.length==1) put[s.gout]=i;
		else if(s.kind==Kind.garbageGet&&s.qret.length==1) if(auto p=s.gin in put){
			now[s.qret[0].id]=f.body[*p].qiargs[0].id;
			gone[i]=gone[*p]=true;
			put.remove(s.gin);
		}
	}
	named(f.qret);
	size_t n=0;
	foreach(i,ref s;f.body) if(!gone[i]){ if(n!=i) f.body[n]=s; n++; }
	f.body=f.body[0..n];
}
bool materializeForgets(Fn f,out string why){
	bool any=false;
	foreach(ref s;f.body) if(s.kind==Kind.forget&&!s.never){ any=true; if(!s.qiargs.length){ why="missing quantum argument"; return false; } }
	if(!any) return true;
	static Edit w;
	if(!w) w=new Edit;
	alias Is=Edit.Is; enum none=Edit.none;
	w.begin(f);
	w.flags.length=0; w.into.length=0; w.constant.length=0; w.undone.length=0; w.order.length=0; w.pairs.length=0;
	w.flag(w.qregs);
	w.undone.fill(w.st.length,false);
	foreach(r;f.qcargs) w.flag(r.id)|=Is.alive;
	foreach(r;f.qret) w.flag(r.id)|=Is.alive;
	Reg getConst(Reg qr,bool isCond){
		if(w.flag(qr.id)&(Is.alive|Is.forgotten|Is.twice)||w.into[qr.id]==none) return qr;
		if(w.flags[qr.id]&Is.recomputed||isCond){ w.flags[qr.id]|=Is.twice; return qr; }
		return Reg(true,w.into[qr.id]);
	}
	Reg getInput(Reg qr){
		if(w.flag(qr.id)&Is.forgotten) return qr;
		auto qr2=w.fresh();
		assert(w.into[qr.id]==none);
		w.into[qr.id]=qr2.id; w.order.put(qr.id);
		return qr2;
	}
	Reg getOutput(Reg qr){
		if(w.flag(qr.id)&Is.recomputed) throw new HqirError(f.file,f.line,"register recomputed twice, where a forget is made an uncomputation");
		w.flags[qr.id]|=Is.recomputed;
		if(w.into[qr.id]==none) throw new HqirError(f.file,f.line,"register not recorded, where a forget is made an uncomputation");
		return Reg(true,w.into[qr.id]);
	}
	// The statements that made `start` (and what they took, not alive), to be reversed.
	bool ensureForgotten(uint start){
		w.stack.length=0; w.stack.put(start);
		while(w.stack.length){
			immutable k=w.producer[w.stack.pop()];
			if(k==none){ why="Forget depends on consumed argument"; return false; }
			if(w.undone[k]) continue;
			if(!qfreeStmt(w.st[k])){ why="Forget depends on non-qfree statement"; return false; }
			w.undone[k]=true;
			w.found.put(k);
			auto s=&w.st[k];
			foreach(x;s.cond) if(x.r.q&&!(w.flag(x.r.id)&Is.alive)) w.stack.put(x.r.id);
			foreach(r;s.qcargs) if(!(w.flag(r.id)&Is.alive)) w.stack.put(r.id);
			foreach(r;s.qiargs) w.stack.put(r.id);
		}
		return true;
	}
	void doUncompute(uint computeKey,uint prevKey){
		auto compute=w.st[computeKey];
		Stmt u=compute;
		if(!reversedOp(u)) throw new HqirError(f.file,compute.line,"a qfree statement that cannot be reversed");
		foreach(ref x;u.cond) if(x.r.q) x.r=getConst(x.r,true);
		u.qcargs=compute.qcargs.map!(r=>getConst(r,false)).array;
		u.qiargs=compute.qret.map!(r=>getInput(r)).array;
		u.qret=compute.qiargs.map!(r=>getOutput(r)).array;
		u.cret=null; u.gin=-1; u.gout=-1; u.save=-1; u.restore=-1;
		u.at=w.st[prevKey].at; u.line=w.st[prevKey].line;
		immutable k=w.insertAfter(prevKey,u);
		w.undone.put(false);
		w.pairs.put([computeKey,k]);
	}
	bool flushForget(uint prevKey){
		w.found.length=0;
		foreach(qr;w.wanted[].sort) if(!ensureForgotten(qr)) return false;
		w.found[].sort!((a,b)=>w.index[a]<w.index[b]);
		foreach(i;0..w.found.length) doUncompute(w.found[i],prevKey);
		return true;
	}
	try{
		// The forgets go.
		size_t pending=0;
		w.keys(w.all);
		foreach(k;w.all[]) if(w.st[k].kind==Kind.forget&&!w.st[k].never){
			auto fl=&w.flag(w.st[k].qiargs[0].id);
			if(!(*fl&Is.pending)) pending++;
			*fl|=Is.forgotten|Is.pending;
			w.remove(k);
		}
		w.number();
		// Backward: each is uncomputed after its last use.
		foreach_reverse(k;w.all[]){
			auto s=w.st[k];
			foreach(r;s.qret) if(!(w.flag(r.id)&Is.forgotten)) w.flags[r.id]&=~Is.alive;
			w.wanted.length=0;
			void want(uint r){ if((w.flag(r)&(Is.pending|Is.wanted))==Is.pending){ w.flags[r]|=Is.wanted; w.wanted.put(r); } }
			foreach(r;s.qcargs) want(r.id);
			foreach(r;s.qiargs) want(r.id);
			foreach(r;s.qret) want(r.id);
			foreach(x;s.cond) if(x.r.q) want(x.r.id);
			if(w.wanted.length){
				if(!flushForget(k)) return false;
				foreach(r;w.wanted[]){ w.flags[r]&=~(Is.pending|Is.wanted); pending--; }
			}
			foreach(r;s.qiargs) w.flags[r.id]|=Is.alive;
		}
		// (What computes and what uncomputes are a pair: see `pairs` in the translator.)
		foreach(p;w.pairs[]) if(w.st[p[0]].gout<0&&w.st[p[1]].gin<0){ immutable g=w.gregs++; w.st[p[0]].gout=g; w.st[p[1]].gin=g; }
		if(pending){ why="forgotten register not flushed"; return false; }
		// The copies, where what a forget recomputes is needed again.
		w.number();
		bool constants=false;
		foreach(qr;w.order[]){
			immutable qr2=w.into[qr], computeKey=w.producer[qr], uncomputeKey=w.consumer[qr2];
			if(computeKey==none||uncomputeKey==none) throw new HqirError(f.file,f.line,"register without its statement, where a forget is made an uncomputation");
			if(!(w.flag(qr)&Is.recomputed)){
				w.flag(qr2); w.constant[qr2]=qr; constants=true;
				immutable consumeKey=w.consumer[qr];
				if(consumeKey==none||w.index[consumeKey]>w.index[uncomputeKey]){
					// (`qr` uncomputed as `qr2`, then consumed as `qr`: a copy right before the uncomputation.)
					auto at=w.st[uncomputeKey];
					size_t i=at.qiargs.countUntil!(r=>r.id==qr2);
					w.insertBefore(uncomputeKey,dupStmt(Reg(true,qr2),Reg(true,qr),consumedUnder(at,i),at));
				}else{
					// (`qr` consumed as `qr`, then uncomputed as `qr2`: the consumer takes a copy, `qr` is uncomputed later.)
					auto qr3=w.fresh();
					auto c=w.st[consumeKey];
					size_t i=c.qiargs.countUntil!(r=>r.id==qr);
					w.insertBefore(consumeKey,dupStmt(qr3,Reg(true,qr),consumedUnder(c,i),c));
					w.rename(consumeKey,qr,qr3.id);
					w.rename(uncomputeKey,qr2,qr);
				}
			}else{
				// (`qr` computed and consumed, then `qr2` unconsumed and uncomputed.)
				if(!(w.flags[qr]&Is.twice)) continue;
				w.flag(qr2); w.constant[qr2]=qr; constants=true;
				immutable consumeKey=w.consumer[qr], unconsumeKey=w.producer[qr2];
				auto qr3=w.fresh();
				w.rename(consumeKey,qr,qr3.id);
				auto c=w.st[consumeKey];
				size_t i=c.qiargs.countUntil!(r=>r.id==qr3.id);
				immutable g=w.gregs++;
				auto d=dupStmt(qr3,Reg(true,qr),consumedUnder(c,i),c);
				d.gout=g;
				w.insertBefore(consumeKey,d);
				w.rename(uncomputeKey,qr2,qr);
				auto un=w.st[unconsumeKey];
				size_t j=un.qret.countUntil!(r=>r.id==qr2);
				Stmt undo;
				undo.cond=madeUnder(un,j); undo.kind=Kind.call; undo.mode=Mode.qfreeRev; undo.to=nameOf("qbuiltin.dup");
				undo.qcargs=[Reg(true,qr)]; undo.qiargs=[Reg(true,qr2)]; undo.gin=g; undo.at=un.at; undo.line=un.line;
				w.insertAfter(unconsumeKey,undo);
			}
		}
		// What is read as a constant: the register it is a copy of.
		w.keys(w.all);
		if(constants) foreach(k;w.all[]){
			auto s=&w.st[k];
			void read(ref Reg r){ w.flag(r.id); if(w.constant[r.id]!=none) r.id=w.constant[r.id]; }
			foreach(ref x;s.cond) if(x.r.q) read(x.r);
			foreach(ref r;s.qcargs) read(r);
		}
	}catch(HqirError e){ why=e.msg; return false; }
	auto body=new Stmt[](w.all.length);
	foreach(i,k;w.all[]) body[i]=w.st[k];
	f.body=body;
	f.nqregs=w.qregs;
	return true;
}

// The words of a lowered program, as the runtime reads them (`hqVmLoad`): what
// both have to agree on. (In this module and, as text, in the runtime.)
immutable string vmShared=q"EOD
// The kinds of statements of a lowered function.
enum VOp: ubyte{ lit, cond, abort, cb, csplit, cmerge, qsplit, qmerge, forget, callCls, callAsC, callQ }
// `gin`: the half of a garbage pair that uncomputes (it checks nothing that goes); `errPath`: on the state, a
// qubit of its condition or a value it only reads can be an error.
enum VFl: ubyte{ gin=1, errPath=2, whole=4, owns=8 }
// The classical builtins.
enum CB: ushort{
	boolXor, intLinear, intMul, intDiv, intMod, intPow, intGcd, intEq, intLt, intXor, intOr, intAnd,
	float1, float2, floatHypot3, floatFloorInt, floatCeilInt, floatNearestEven, floatFromInt, floatEq, floatLt,
	box, boxRepeat, boxCat, boxIndex, boxReplace, boxSlice, boxReverse, func, qtSize, qtDummy, qtTuple, qtVector, qtArray,
}
immutable string[] vmFloat1=["neg","sqrt","cbrt","exp","exp2","expm1","log","log1p","log10","log2","sin","cos","tan",
	"asin","acos","atan","cosh","sinh","tanh","acosh","asinh","atanh","erf","erfc","tgamma","lgamma"];
immutable string[] vmFloat2=["add","sub","mul","div","pow","hypot2","atan2"];
// What a call calls: the function value that is its first classical argument, a builtin, or a lowered function.
enum VTarget: ubyte{ indirect, builtin, fn }
// A lowered function: its statements, a builtin that a value of it calls, or what it fails with.
enum VKind: ubyte{ code, builtin, fails }
// On what it runs: the state, classical values for the qubits, or only what is classical.
enum VMode: ubyte{ state, bits, cls }
// The functions of Silq's library that the machine does itself.
enum HqNative: ubyte{ none, qindex, qswap, promote, slice, repeat, measure }
enum uint vmNone=uint.max;
enum uint vmMagic=0x31425148; // "HQB1"
EOD";
mixin(vmShared);

// ---- Lowering ----
// Each function is lowered to a function of the runtime's machine for each way
// in which it is called: as it is (`full`: on the state, with the qubits that
// the call is controlled by), reversed (`rev`), its classical part alone
// (`cls`), and on classical values for its qubits (`asC`). A call through a
// function value goes through a table of them, which has the functions that
// values can be, with the ways in which the program calls values.
// As hqir has them: `full`, the function as it is, for main and for a call
// that measures; `fwd`, its quantum part, for a qfree or an mfree call, where
// the caller has made the classical part (`cls`, a classical call) already:
// what is classical goes from it unless what is quantum needs it, prints and
// aborts included; `rev`, the reverse of that. And the same three on
// classical values for the qubits (`asC`, for `call_as_classical` and the
// print function, and `asCFwd` and `asCRev` for the calls in those).
enum Variant{ full, fwd, rev, cls, asC, asCFwd, asCRev }
private immutable string[7] variantSuffix=["f","q","r","c","a","g","b"];
bool onBits(Variant v){ return v==Variant.asC||v==Variant.asCFwd||v==Variant.asCRev; }
bool onState(Variant v){ return v==Variant.full||v==Variant.fwd||v==Variant.rev; }
VMode modeOf(Variant v){ return onBits(v)?VMode.bits:onState(v)?VMode.state:VMode.cls; }
// The builtins of hqir's table that the runtime does itself.
immutable bool[string] runtimeBuiltins;
shared static this(){
	bool[string] r;
	foreach(n;["qbuiltin.abort","qbuiltin.error","qbuiltin.alloc_unit","qbuiltin.alloc_bitvec","qbuiltin.alloc_0","qbuiltin.alloc_1",
		"qbuiltin.measure_bitvec","qbuiltin.measure_qubit","qbuiltin.I","qbuiltin.X","qbuiltin.Y","qbuiltin.H","qbuiltin.rX","qbuiltin.rY",
		"qbuiltin.phase","qbuiltin.dup","qbuiltin.lifted_X","qbuiltin.lifted_xor","qbuiltin.lifted_xnor","qbuiltin.pack","qbuiltin.cat",
		"silq_builtin.print","silq_builtin.alloc_uint","silq_builtin.cindex_i","silq_builtin.cswap_i","silq_builtin.iaddc",
		"silq_builtin.iaddq","silq_builtin.iltc","silq_builtin.iltq","silq_builtin.ieqc","silq_builtin.ieqq",
		// (Silq's library has these, which hqir has not: see `hqFixed`.)
		"primitive.qfixed.sin","primitive.qfixed.cos","primitive.qfixed.asin","primitive.qfixed.acos","primitive.qfixed.inv"]) r[n]=true;
	runtimeBuiltins=cast(immutable)r;
}
bool isBuiltin(string name){ return (name in runtimeBuiltins)!is null; }
// Whether a statement runs without the quantum state.
bool classicalStmt(ref const Stmt s){
	final switch(s.kind){
		case Kind.abort, Kind.cond, Kind.literal, Kind.builtin: return true;
		case Kind.call: return s.mode==Mode.classical||s.mode==Mode.asClassical;
		case Kind.csplit, Kind.qsplit, Kind.cmerge, Kind.qmerge, Kind.forget, Kind.garbagePut, Kind.garbageGet: return false;
	}
}
final class Lowering{
	Program prog;
	Name[] values;          // the functions that values can be, by their numbers in the table of values
	bool[7] valueVariants;  // the ways in which the program calls values
	static struct Wanted{ Name name; Variant v; }
	Wanted[] wanted;        // the lowered functions, by number: which functions they are, in which way
	List!uint code;         // their words, one after the other
	string view; // how the result of the program is printed (see `hvPutView`), if known
	bool json;   // `--print-format=json-stream`: the result is a JSON event, as Silq writes it
	bool noBits; // the program runs on the state in any case (`--project-forget`; for tests: `SLQ2D_HQ_BITS=0`)
	this(Program prog){ this.prog=prog; foreach(n;prog.order) nameOf(n).f=prog.fns[n]; }
	// Whether a function of the program applies a gate that makes a superposition: then a function that runs on
	// classical values for its qubits can get to one (a QFT and its inverse inside, as in an adder), and the call
	// is lowered as the whole function as well, to be run on a state of its own there (see `VOp.callAsC`).
	// (Only what the program gets to counts: every file of `silq --compile` has all of the library that it imports.)
	bool superposes(){
		if(superposesKnown) return superposesMemo;
		superposesKnown=true;
		static bool gate(string n){ return n=="qbuiltin.H"||n=="qbuiltin.rX"||n=="qbuiltin.rY"||n=="primitive.H"||n=="primitive.rX"||n=="primitive.rY"; }
		Name[] todo;
		search++;
		void want(Name n){ if(n&&n.seen!=search){ n.seen=search; todo~=n; } }
		void lit(const Lit l){
			if(l.k==Lit.K.func) want(cast(Name)l.name);
			foreach(x;l.items) lit(x);
		}
		foreach(n;roots) want(n);
		while(todo.length){
			auto n=todo[$-1];
			todo=todo[0..$-1];
			todo.assumeSafeAppend();
			if(gate(n.s)) return superposesMemo=true;
			if(n.f) foreach(ref st;n.f.body){
				if(st.kind==Kind.call) want(st.to);
				else if(st.kind==Kind.literal) lit(st.lit);
				else if(st.kind==Kind.builtin&&st.to.numbers==-4) want(st.tag);
			}
		}
		return superposesMemo=false;
	}
	bool superposesKnown, superposesMemo;
	Name[] roots; // what the program begins with: the function that runs, and the one that prints
	uint search;  // (see `Name.seen`)
	// The strings, literals, numbers and tags that the words name by number.
	string[] strs; uint[string] strIds;
	uint str(string s){
		if(auto p=s in strIds) return *p;
		immutable r=cast(uint)strs.length;
		strs~=s;
		strIds[s]=r;
		return r;
	}
	uint str(Name n){ if(!n.text) n.text=str(n.s)+1; return n.text-1; }
	List!uint lits; uint litCount; uint[string] litIds;
	List!uint zs; uint zCount;
	uint[] tags;
	uint tag(Name n){
		if(!n.tag){ tags~=str(n); n.tag=cast(uint)tags.length; }
		return n.tag-1;
	}
	// The places in the Silq files that failures name (`slqPlaces` and `slqLines` of the runtime), by the
	// statements' locations: HQIR has the line, not the column, so the line is marked from its first character.
	string[] places, lines;
	static struct Site{ string file; uint line; }
	uint[Site] siteOf; uint[string] lineOf;
	string[][string] sourceLines;
	uint site(string file,uint line){
		import std.path : extension;
		import std.file : exists, readText;
		if(!file.length||!line||file.extension!=".slq") return 0;
		immutable key=Site(file,line);
		if(auto p=key in siteOf) return *p;
		if(file !in sourceLines){
			string[] text;
			try if(exists(file)) text=readText(file).splitter('\n').array;
			catch(Exception){}
			sourceLines[file]=text;
		}
		auto src=sourceLines[file];
		string t=line<=src.length?src[line-1]:"";
		// (Without the file, or if it is another one by now, the place is all there is to say.)
		if(!t.strip.length){
			places~=format("%s:%s\t%s\t",file,line,uint.max);
			return siteOf[key]=cast(uint)places.length;
		}
		size_t lead=0;
		while(lead<t.length&&(t[lead]==' '||t[lead]=='\t')) lead++;
		auto rest=t[lead..$].stripRight;
		import std.utf : count;
		string marks=t[0..lead]~(rest.length?"^"~"─".replicate(rest.count>1?rest.count-1:0):"");
		if(t !in lineOf){ lineOf[t]=cast(uint)lines.length; lines~=t; }
		places~=format("%s:%s:%s\t%s\t%s",file,line,lead+1,lineOf[t],marks);
		return siteOf[key]=cast(uint)places.length;
	}
	// What a failure in a statement says of where it is, by the runtime's `hqWhere`: the place of the statement in the Silq
	// file, and those of the calls that hqir has replaced by what they do, the innermost first; and for a place in Silq's
	// library, which has no such place, what the simulator says where that function fails. (By number: from where on in this
	// list, 0 for none.)
	List!uint wheres; uint[immutable(uint)[]] whereIds;
	// (Most functions say nothing of their own: then it is the same for all statements of one place, plus 1.)
	List!uint whereOf; uint[uint] whereIn; Fn whereFn; bool wherePlain;
	static string says(string fn){
		import std.string : indexOf;
		if(!fn.startsWith("silq_function.")&&!fn.startsWith("primitive.")&&!fn.startsWith("silq_builtin.")) return "";
		auto name=fn[fn.indexOf('.')+1..$];
		if(name.startsWith("__nsub_")) return "result of sub is negative";
		foreach(d;["__div_","__idiv_","__mod_","__fdiv_","__pow_","rational.qfromnd","rational.powi","rational.div","int.div","int.fdiv","int.mod"]) if(name.startsWith(d)) return "division by zero";
		if(name=="qindex"||name=="qswap") return "array index out of bounds";
		return "";
	}
	static bool handsOn(string fn){ return fn.startsWith("silq_indirect."); }
	uint where(Fn f,ref const Stmt s){
		if(f !is whereFn){
			whereFn=f;
			wherePlain=!says(f.name).length&&!handsOn(f.name);
			whereIn=null;
		}
		if(!wherePlain){
			if(auto w=s.at in whereIn) return *w;
			return whereIn[s.at]=wherePlace(f,prog.places[s.at]);
		}
		if(whereOf.length<=s.at) whereOf.extend(prog.places.length,0);
		if(!whereOf[s.at]) whereOf[s.at]=wherePlace(f,prog.places[s.at])+1;
		return whereOf[s.at]-1;
	}
	private uint wherePlace(Fn f,ref const Place place){
		uint[] w;
		bool any=false;
		string within(size_t k){ return k<place.calls.length?place.calls[k].fn:f.name; }
		void add(string file,int line,string fn){
			// (A function value is called by way of a function that hands on what it holds, `silq_indirect.f`: that is no call.)
			immutable at=line>0&&!handsOn(fn)?site(file,cast(uint)line):0;
			auto said=at?"":says(fn);
			w~=[str(said),at];
			any|=at||said.length;
		}
		add(place.file,place.line,within(0));
		// (A loop is a function in HQIR. That it is called is not told.)
		foreach(k,ref c;place.calls) if(!c.loop) add(c.file,c.line,within(k+1));
		if(!any) return 0;
		w=cast(uint)(w.length/2)~w;
		if(auto q=w in whereIds) return *q;
		immutable id=cast(uint)wheres.length+1;
		wheres.put(w);
		return whereIds[w.idup]=id;
	}
	noreturn fail(Fn f,ref const Stmt s,string msg){ throw new HqirError(prog.fileOf(f,s),prog.lineOf(s),msg~" (in "~f.name~")"); }
	uint valueOf(Name n){
		if(n.value) return n.value-1;
		values~=n;
		n.value=cast(uint)values.length;
		// (A function that a value can be may be called in each way in which the program calls values.)
		foreach(v;0..7) if(valueVariants[v]) need(n,cast(Variant)v);
		return cast(uint)n.value-1;
	}
	// That values are called so: each function that a value can be is needed so.
	void valuesCalled(Variant v){
		if(valueVariants[v]) return;
		valueVariants[v]=true;
		foreach(n;values) need(n,v);
	}
	uint need(Name n,Variant v){
		if(!n.made[v]){ wanted~=Wanted(n,v); n.made[v]=cast(uint)wanted.length; }
		return n.made[v]-1;
	}
	// A literal, as words (see `hqVmLit`), and its number.
	uint literal(Lit l){
		if(l.number) return l.number-1;
		auto key=l.toString();
		if(auto p=key in litIds){ l.number=*p+1; return *p; }
		immutable start=lits.length;
		scope(failure) lits.length=start; // (it names a function that is not defined)
		litWords(l,lits);
		immutable r=litCount++;
		litIds[key]=r;
		l.number=r+1;
		return r;
	}
	void litWords(Lit l,ref List!uint w){
		final switch(l.k){
			case Lit.K.null_: w.put(0); return;
			case Lit.K.bool_: w.put(1); w.put(l.b?1:0); return;
			case Lit.K.int_: zWords(l.i,w); return;
			case Lit.K.float_:{ immutable b=*cast(ulong*)&l.f; w.put(4); w.put(cast(uint)b); w.put(cast(uint)(b>>32)); return; }
			case Lit.K.box, Lit.K.func:
				w.put(l.k==Lit.K.box?5:6); w.put(l.k==Lit.K.box?tag(l.name):fnRef(l.name)); w.put(cast(uint)l.items.length);
				foreach(x;l.items) litWords(x,w);
				return;
			case Lit.K.qtype: w.put(7); qtWords(l.qt,w); return;
		}
	}
	void zWords(Num v,ref List!uint w){
		if(!v.large.length&&v.v>=-(1L<<62)&&v.v<1L<<62){ w.put(2); w.put(cast(uint)v.v); w.put(cast(uint)(cast(ulong)v.v>>32)); }
		else{ w.put(3); w.put(str(v.toString())); }
	}
	static void qtWords(QType t,ref List!uint w){
		final switch(t.k){
			case QType.K.unit: w.put(0); return;
			case QType.K.qubit: w.put(1); return;
			case QType.K.vector: w.put(2); w.put(t.length); qtWords(t.item,w); return;
			case QType.K.tuple: w.put(3); w.put(cast(uint)t.items.length); foreach(x;t.items) qtWords(x,w); return;
		}
	}
	// Numbers of a builtin's brackets: their place in the table of numbers.
	uint numbers(const(Num)[] k){
		immutable r=zCount;
		foreach(x;k){ zWords(x,zs); zCount++; }
		return r;
	}
	uint fnRef(Name n){
		if(!n||!n.f&&!n.builtin) throw new HqirError(null,0,"a value of the function "~(n?n.s:"")~", which is not defined");
		return valueOf(n);
	}
	// Whether running the classical part of a function, or the function on classical values for its
	// qubits, can abort or print: as that of a statement that aborts, prints, calls a function value
	// (which can be anything) or calls classically what can. (hqir has every classical call abort; this
	// is finer, so that what only computes what nothing needs is not made, as the classical parts of the
	// quantum arithmetic of Silq's library, whose results are quantum.)
	bool effectsKnown;
	static bool stmtEffect(ref const Stmt s){
		if(s.never) return false;
		if(s.kind==Kind.abort) return true;
		if(s.kind!=Kind.call) return false;
		if(s.mode!=Mode.classical&&s.mode!=Mode.asClassical&&s.mode!=Mode.measure) return false; // (the quantum part neither aborts nor prints)
		if(!s.to) return true;
		if(s.to.builtin) return s.to.s=="silq_builtin.print"||s.to.s=="qbuiltin.abort";
		return !s.to.f||s.to.aborts; // (a function that is not there fails where it is called)
	}
	// Whether a function can print, in any way in which it is called: a print in a classical call that its
	// quantum part needs prints as well. (A function value may print if any function prints.)
	bool anyPrints;
	bool stmtPrints(ref const Stmt s){
		if(s.never||s.kind!=Kind.call) return false;
		if(!s.to) return anyPrints;
		if(s.to.builtin) return s.to.s=="silq_builtin.print";
		return !s.to.f||s.to.prints;
	}
	void knowEffects(){
		if(effectsKnown) return;
		effectsKnown=true;
		// (The functions that values can be: those that a `func` names.)
		bool[Name] named;
		void lit(Lit l){
			if(l.k==Lit.K.func&&l.name) named[l.name]=true;
			foreach(x;l.items) lit(x);
		}
		auto fns=prog.order.map!(n=>nameOf(n)).array;
		foreach(n;fns) foreach(ref s;n.f.body){
			if(s.kind==Kind.builtin&&s.to.numbers==-4&&s.tag) named[s.tag]=true;
			if(s.kind==Kind.literal) lit(s.lit);
		}
		for(bool changed=true;changed;){
			changed=false;
			foreach(n;fns){
				if(!n.aborts) foreach(ref s;n.f.body) if(stmtEffect(s)){ n.aborts=true; changed=true; break; }
				if(!n.prints) foreach(ref s;n.f.body) if(stmtPrints(s)){ n.prints=true; changed=true; break; }
			}
			if(!anyPrints) foreach(n;named.byKey) if(n.f&&n.prints){ anyPrints=true; changed=true; break; }
		}
		import std.process : environment;
		if(environment.get("SLQ2D_HQ_EFFECTS","")=="1"){
			import std.stdio : stderr;
			stderr.writefln("functions %s, that can print %s, that can abort or print %s, function values can print: %s",fns.length,fns.count!(n=>n.prints),fns.count!(n=>n.aborts),anyPrints);
			foreach(n;named.byKey) if(n.f&&n.prints) stderr.writeln("  a value that prints: ",n.s);
			foreach(n;fns) if(n.prints) foreach(ref s;n.f.body) if(s.kind==Kind.call&&s.to&&!s.to.builtin&&!s.to.f){ stderr.writeln("  calls what is not there: ",n.s," -> ",s.fn); break; }
		}
	}
	// Lists that are used for one function after the other.
	List!Stmt made;        // the statements of the variant that is lowered (see `body`)
	List!bool keep; List!uint producer, work;
	enum uint none=uint.max;
	// What of the statements is needed: what is quantum, what has an effect, and what computes what these
	// read, or what the function gives back (`rets`, if it gives them back). Put into `made` (where they may be already).
	void needed(Fn f,Stmt[] stmts,const(Reg)[] rets,bool effects=true){
		knowEffects();
		keep.fill(stmts.length,false);
		producer.fill(f.ncregs,none);
		foreach(i,ref s;stmts) if(!s.never) foreach(r;s.cret) producer[r.id]=cast(uint)i;
		work.length=0;
		void need(uint i){ if(!keep[i]){ keep[i]=true; work.put(i); } }
		foreach(i,ref s;stmts) if(!s.never&&(!classicalStmt(s)||effects&&stmtEffect(s))) need(cast(uint)i);
		void use(Reg r){ if(!r.q&&producer[r.id]!=none) need(producer[r.id]); }
		foreach(r;rets) use(r);
		while(work.length){
			auto s=&stmts[work.pop()];
			foreach(r;s.cargs) use(r);
			foreach(x;s.cond) use(x.r);
		}
		size_t n=0;
		if(made.length&&stmts.ptr is made.room.ptr){ foreach(i,ref s;stmts) if(keep[i]){ if(n!=i) made[n]=s; n++; } made.length=n; }
		else{ made.length=0; foreach(i,ref s;stmts) if(keep[i]) made.put(s); }
	}
	// A classical call that gives nothing that is used, and the qfree or mfree call of the same function on
	// the same classical arguments that comes right after it (where only qubits of nothing are made between
	// them), as Silq writes every call of a function with a quantum part: they are one call of the whole
	// function, which makes the classical part as it goes, where the two would go through all that the
	// function computes twice. What fails, fails in it as well. Not where the function can print: its
	// quantum part can print once more, as in hqir, through the classical calls that it needs. (Nor a call
	// whose uncomputation is paired with it, see `pairs`.)
	bool noMerge; // (for tests: `SLQ2D_HQ_MERGE=0`)
	bool noMemo;  // (for tests: `SLQ2D_HQ_MEMO=0`)
	bool whyMerge; // (for tests: `SLQ2D_HQ_MERGE=why` says which classical calls stay apart, and why)
	void mergeCalls(bool onState){
		if(noMerge) return;
		knowEffects();
		// (The classical call is under classical facts; the quantum call can be under quantum ones as well,
		// which the whole call is then: on the state, what is classical in it runs where the classical facts
		// hold, as the classical call would, and what is quantum under the quantum facts; on classical values
		// for the qubits, and on the state where a qubit of them is an error, it is the classical part alone
		// that runs where they do not hold, see `VFl.whole`.)
		bool sameCond(ref const Stmt a,ref const Stmt b){
			size_t k=0;
			foreach(x;b.cond){
				if(x.r.q) continue;
				if(k>=a.cond.length||a.cond[k].r.q||x.r.id!=a.cond[k].r.id||x.v!=a.cond[k].v) return false;
				k++;
			}
			return k==a.cond.length;
		}
		static bool sameRegs(const(Reg)[] a,const(Reg)[] b){
			if(a.length!=b.length) return false;
			foreach(i,x;a) if(x.q!=b[i].q||x.id!=b[i].id) return false;
			return true;
		}
		static bool nothing(ref const Stmt s){ return s.kind==Kind.call&&s.mode==Mode.qfree&&!s.cret.length&&s.fn=="qbuiltin.alloc_unit"; }
		auto stmts=made[];
		keep.fill(stmts.length,true);
		foreach(i,ref s;stmts){
			// (What the classical call gives, the whole call gives as well: nothing between them uses it, as
			// only allocations of nothing are let be there. So a loop, whose classical part gives what it ends
			// with, is one call, and not its classical parts and then its quantum parts, each of all it calls.)
			if(s.never||s.kind!=Kind.call||s.mode!=Mode.classical) continue;
			if(s.to&&s.to.builtin) continue;
			void why(string w){ import std.stdio : stderr; if(whyMerge) stderr.writeln("not merged (",w,"): ",s.to?s.fn:"(value)"); }
			if(stmtPrints(s)){ why("prints"); continue; }
			size_t j=i+1;
			while(j<stmts.length&&nothing(stmts[j])) j++;
			if(j>=stmts.length){ why("last"); continue; }
			auto t=&stmts[j];
			if(t.never||t.kind!=Kind.call||t.mode!=Mode.qfree&&t.mode!=Mode.mfree){ if(whyMerge) why(format("next is %s",t.kind==Kind.call?text(t.mode)~" "~t.fn:text(t.kind))); continue; }
			if(t.to!is s.to||!sameRegs(t.cargs,s.cargs)||!sameCond(s,*t)||t.gin>=0){
				static string facts(ref const Stmt x){ return x.cond.map!(f=>format("%s%s=%s",f.r.q?"%":"$",f.r.id,f.v?1:0)).join(","); }
				if(whyMerge) why(t.to!is s.to?"another function":!sameRegs(t.cargs,s.cargs)?"other arguments":!sameCond(s,*t)?format("another condition, %s: [%s] [%s]",onState?"state":"bits",facts(s),facts(*t)):"garbage");
				continue;
			}
			// (A computation whose uncomputation is paired with it stays one: see `pairs`.)
			t.qfreeWhole=t.mode==Mode.qfree;
			t.whole=true;
			t.mode=Mode.measure;
			t.cret=s.cret;
			keep[i]=false;
		}
		size_t n=0;
		foreach(i,ref s;stmts) if(keep[i]){ if(n!=i) stmts[n]=s; n++; }
		made.length=n;
	}
	// The statements of a variant of a function, in `made`: as they are, the classical part, or reversed.
	void body(Fn f,Variant v){
		final switch(v){
			case Variant.full, Variant.asC: needed(f,f.body,f.cret); mergeCalls(v==Variant.full); return;
			case Variant.fwd, Variant.asCFwd:{ auto q=quantumPart(f); made.length=0; made.put(q); return; }
			case Variant.cls:
				made.length=0;
				foreach(ref s;f.body){
					// (As hqir's `make_classical`: what has classical results, and what can abort, which a classical
					// call can, also one without results, as one of a function that prints.)
					immutable aborts=s.kind==Kind.abort||s.kind==Kind.call&&(s.mode==Mode.classical||s.mode==Mode.asClassical||s.mode==Mode.measure);
					if(!s.cret.length&&!aborts) continue;
					immutable measures=s.kind==Kind.call&&s.mode==Mode.measure;
					if(!measures&&!classicalStmt(s)) fail(f,s,"a classical result of a statement that is not classical, in the classical part of a function");
					made.put(s);
					if(measures){
						// (Of a measurement, the classical part of what is called: no qubit is there to measure.)
						auto t=&made[made.length-1];
						t.mode=Mode.classical;
						t.qret=null; t.qcargs=null; t.qiargs=null;
					}
				}
				needed(f,made[],f.cret);
				return;
			case Variant.rev, Variant.asCRev:
				// (The reverse of the quantum part, whose calls that measure are a classical call and an mfree call.)
				auto fwd=quantumPart(f);
				made.length=0;
				foreach(ref s;fwd) if(classicalStmt(s)) made.put(s);
				foreach_reverse(ref s;fwd){
					if(classicalStmt(s)) continue;
					Stmt t=s;
					final switch(s.kind){
						case Kind.csplit: t.kind=Kind.cmerge; break;
						case Kind.cmerge: t.kind=Kind.csplit; break;
						case Kind.qsplit: t.kind=Kind.qmerge; break;
						case Kind.qmerge: t.kind=Kind.qsplit; break;
						case Kind.garbagePut: t.kind=Kind.garbageGet; break;
						case Kind.garbageGet: t.kind=Kind.garbagePut; break;
						case Kind.forget: fail(f,s,"cannot reverse a function that forgets");
						case Kind.call:
							final switch(s.mode){
								case Mode.measure: assert(0); // (see `quantumPart`)
								case Mode.qfree: t.mode=Mode.qfreeRev; break;
								case Mode.qfreeRev: t.mode=Mode.qfree; break;
								case Mode.mfree: t.mode=Mode.mfreeRev; break;
								case Mode.mfreeRev: t.mode=Mode.mfree; break;
								case Mode.circuit: t.mode=Mode.circuitRev; break;
								case Mode.circuitRev: t.mode=Mode.circuit; break;
								case Mode.none, Mode.classical, Mode.asClassical: assert(0);
							}
							// (A gate that is its own inverse is called as it is.)
							if((s.mode==Mode.qfree||s.mode==Mode.mfree)&&selfAdjoint(s.fn)) t.mode=s.mode;
							break;
						case Kind.abort, Kind.cond, Kind.literal, Kind.builtin: assert(0);
					}
					if(t.cret.length) fail(f,s,"cannot reverse a statement with classical results");
					swap(t.qret,t.qiargs);
					swap(t.gin,t.gout);
					made.put(t);
				}
				return;
		}
	}
	// The quantum part of a function, as hqir's `make_quantum` and `trivial_dce` make it: a call that measures
	// is a classical call (of its classical part) and an mfree call; what is quantum stays, and of what is
	// classical what that needs (an abort or a print goes: the classical part has made them).
	Stmt[] quantumPart(Fn f){
		if(f.quantumKnown) return f.quantum;
		f.quantumKnown=true;
		made.length=0;
		foreach(ref s;f.body){
			if(s.never) continue;
			if(s.kind==Kind.call&&s.mode==Mode.measure){
				if(s.cret.length){
					made.put(s);
					auto c=&made[made.length-1];
					c.mode=Mode.classical; c.qret=null; c.qcargs=null; c.qiargs=null; c.gin=-1; c.gout=-1;
				}
				made.put(s);
				auto q=&made[made.length-1];
				q.mode=Mode.mfree; q.cret=null;
				continue;
			}
			made.put(s);
		}
		needed(f,made[],null,false);
		return f.quantum=made[].dup;
	}
	// Lowers the program: `entry` is run, and `print` makes what it gives a value to print.
	const(ubyte)[] lower(string entry,string print){
		auto mf=entry in prog.fns;
		if(!mf) throw new HqirError(null,0,"no function "~entry~" to run");
		roots=[nameOf(entry)];
		if(print.length) roots~=nameOf(print);
		// (Where no gate makes a superposition, there is one basis state from the start to the end: the bits of the qubits.)
		immutable onBits=!noBits&&!superposes();
		immutable mainFn=need(roots[0],onBits?Variant.asC:Variant.full);
		auto pf=print in prog.fns;
		uint printFn=vmNone;
		// (One that takes what the function gives: else what it gives is printed as it is.)
		if(pf&&pf.cargs.length==mf.cret.length&&!pf.qcargs.length&&pf.qiargs.length==mf.qret.length)
			printFn=need(roots[1],mf.qret.length?Variant.asC:Variant.cls);
		// (Lowering a function can need more.)
		for(size_t n=0;n<wanted.length;n++){
			auto name=wanted[n].name;
			immutable v=wanted[n].v, start=code.length;
			if(name.f){
				// (A variant that cannot be made, the reverse of a function that measures,
				// fails where it is called: a value of the function may never be called so.)
				try function_(name.f,v);
				catch(HqirError e){ code.length=start; header(name.s,VKind.fails,modeOf(v),false,e.msg); }
			}else header(name.s,VKind.builtin,modeOf(v),v==Variant.rev||v==Variant.asCRev,name.s);
		}
		// The words: what runs, the numbers, the tags, the literals, the table of values and the functions;
		// before them the strings, which lowering the rest names.
		List!uint w;
		void list(const(uint)[] xs){ w.put(cast(uint)xs.length); w.put(xs); }
		immutable placesId=str(places.join("\n")), linesId=str(lines.join("\n")), viewId=str(view);
		foreach(n;values) str(n);
		w.put([vmMagic,3,cast(uint)strs.length]);
		foreach(s;strs){
			w.put(cast(uint)s.length);
			w.put(cast(const(uint)[])s[0..s.length&~3]);
			if(immutable rest=s.length&3){ ubyte[4] last; last[0..rest]=cast(const(ubyte)[])s[$-rest..$]; w.put(*cast(uint*)last.ptr); }
		}
		w.put([mainFn,printFn,(mf.qret.length?1:0)|(onBits?2:0),viewId,json?1:0,placesId,linesId]);
		list(wheres[]);
		w.put(zCount); list(zs[]);
		list(tags);
		w.put(litCount); list(lits[]);
		w.put(cast(uint)values.length);
		foreach(n;values){
			w.put(str(n));
			foreach(v;0..7) w.put(n.made[v]?n.made[v]-1:vmNone);
		}
		w.put(cast(uint)wanted.length);
		w.put(code[]);
		return cast(const(ubyte)[])w[];
	}
	// The words of a function that is no lowered statements: what it is, then no registers, arguments or statements (see `hqVmLoad`).
	void header(string name,VKind kind,VMode mode,bool rev,string msg){
		code.put([str(name),kind,mode,rev?1:0,str(msg), 0,0,0, 0,0,0,0,0, 0, 0,0, 0]);
	}
	// A call of a function of the program (or of a value) that is qfree, with
	// its uncomputation in the same function (`!garbage_out g` and `!garbage_in
	// g`): what it consumes is kept, as copies, and the uncomputation is not
	// made, but gives back the copies, and what it would consume goes. Rows are
	// basis states, and what a qfree function made of them is a function of what
	// is still there: it goes as nothing that tells rows apart. That is what
	// hqir's garbage variants of a function are for: without either, a function
	// that computes and uncomputes a call of itself takes time that doubles with
	// the depth of the recursion (as the comparisons of Silq's library do).
	bool noPairs; // (for tests: `SLQ2D_HQ_PAIRS=0`)
	void pairs(Stmt[] stmts){
		static bool qfreeCall(ref const Stmt s){ return s.kind==Kind.call&&(s.mode==Mode.qfree||s.mode==Mode.qfreeRev||s.qfreeWhole&&s.mode==Mode.measure); }
		foreach(ref s;stmts){ s.save=-1; s.restore=-1; }
		if(noPairs) return;
		size_t[int] computes;
		foreach(i,ref s;stmts) if(s.gout>=0&&!s.never) computes[s.gout]=i;
		if(!computes.length) return;
		foreach(i,ref s;stmts){
			if(s.gin<0||s.never) continue;
			auto c=s.gin in computes;
			if(!c||*c>=i) continue;
			auto t=&stmts[*c];
			if(!qfreeCall(*t)||!qfreeCall(s)||s.cret.length) continue;
			if(t.to&&t.to.builtin) continue; // (a builtin is quicker made again)
			if(t.to!is s.to||s.qret.length!=t.qiargs.length||s.qiargs.length!=t.qret.length) continue;
			// (Under the same classical condition.)
			static bool same(const(Fact)[] a,const(Fact)[] b){
				for(;;){
					while(a.length&&a[0].r.q) a=a[1..$];
					while(b.length&&b[0].r.q) b=b[1..$];
					if(!a.length||!b.length) return a.length==b.length;
					if(a[0].r.id!=b[0].r.id||a[0].v!=b[0].v) return false;
					a=a[1..$]; b=b[1..$];
				}
			}
			if(!same(t.cond,s.cond)) continue;
			t.save=s.gin; s.restore=s.gin;
		}
	}
	// Puts the words of a lowered function (see `hqVmLoad`) into `code`.
	void function_(Fn f,Variant v){
		body(f,v);
		{
			import std.process : environment;
			static string dumped; static bool dumpKnown;
			if(!dumpKnown){ dumpKnown=true; dumped=environment.get("SLQ2D_HQ_DUMPV",""); }
			if(dumped.length&&dumped==f.name~"|"~variantSuffix[v]){ auto g=new Fn; g.name=f.name~"|"~variantSuffix[v]; g.cargs=f.cargs; g.qcargs=f.qcargs; g.qiargs=f.qiargs; g.cret=f.cret; g.qret=f.qret; g.body=made[]; dumpFn(g); }
		}
		if(v!=Variant.cls) pairs(made[]);
		immutable mode=modeOf(v);
		uint[int] slots; // of what is kept for an uncomputation, by its garbage
		foreach(ref s;made[]) if(s.save>=0&&s.save !in slots) slots[s.save]=cast(uint)slots.length;
		immutable reversed=v==Variant.rev||v==Variant.asCRev;
		Reg[] qins=reversed?f.qret:f.qiargs, qouts=reversed?f.qiargs:f.qret;
		// (The classical part of a function that does not print and calls others is worth remembering: as
		// Silq's library computes the lengths of its results, it is called again and again on the same numbers.)
		uint flags=0;
		if(v==Variant.cls&&!noMemo){
			knowEffects();
			if(!nameOf(f.name).prints&&made[].any!(x=>x.kind==Kind.call)) flags|=2;
		}
		if(f.loop) flags|=4;
		if(mode!=VMode.cls) if(immutable n=native(f)) flags|=n<<8|(reversed?1:0);
		code.put([str(f.name),VKind.code,mode,flags,str(""),f.ncregs,mode==VMode.cls?0:f.nqregs,cast(uint)slots.length]);
		ids(f.cargs);
		if(mode!=VMode.cls){ ids(f.qcargs); ids(qins); ids(qouts); }
		else foreach(i;0..3) code.put(0);
		// (The reverse and the quantum part give back no classical results.)
		immutable retC=!reversed&&v!=Variant.fwd&&v!=Variant.asCFwd;
		ids(retC?f.cret:null);
		code.put(retC?1:0);
		size_t left=0;
		foreach(i,ref s;made[]) if(stays(mode,s)){ if(left!=i) made[left]=s; left++; }
		made.length=left;
		owned(f,made[],retC);
		list(ownArgs[]); list(ownRets[]);
		immutable start=code.length;
		code.put(0);
		foreach(k,ref s;made[]) statement(f,v,s,slots,cast(uint)k);
		code[start]=cast(uint)(code.length-start-1);
	}
	void ids(const(Reg)[] rs){
		code.grow(code.length+1+rs.length);
		auto to=code.room[code.length..code.length+1+rs.length];
		to[0]=cast(uint)rs.length;
		foreach(i,r;rs) to[1+i]=r.id;
		code.length+=to.length;
	}
	void list(const(uint)[] xs){ code.put(cast(uint)xs.length); code.put(xs); }
	// ---- Arrays that nothing else has ----
	// `t[i] = x` is a `box_replace` in HQIR, which gives another array: a copy, for each round of a loop. If only one register has
	// the array, and it is not asked for as it was any more, the machine changes it where it is. When a statement asks for
	// a register for the last time, and can take what that has, is found out here; whether nothing else has it, when the program runs (see
	// `HV.own`). `given`, `gives`: for the classical arguments and results of a statement, by where these begin in `owns` (`none`: nothing),
	// and `ownArgs`, `ownRets` for those of the function, a number for the register, or `noOwn`.
	enum uint noOwn=255;
	bool noOwned; // (for tests: `SLQ2D_HQ_OWNED=0`)
	List!uint owns, given, gives, ownArgs, ownRets;
	static struct Use{ uint at, arg; }
	List!Use uses; List!uint usesAt; // the uses of a register: from `usesAt[r]` to `usesAt[r+1]`
	List!ubyte boxes, returned; List!Lit literalOf; List!uint ownOf;
	void owned(Fn f,Stmt[] stmts,bool retC){
		given.fill(stmts.length,none); gives.fill(stmts.length,none);
		owns.length=0; ownArgs.length=0; ownRets.length=0;
		// The arguments that a statement hands on, or changes, as they are.
		static bool isBox(ref const Stmt s,string name){ return s.kind==Kind.builtin&&s.to.s==name; }
		bool takes(ref const Stmt s,size_t j){
			if(s.kind==Kind.cond) return j==1||j==2;
			if(s.kind==Kind.builtin) switch(s.to.s){
				case "box": return true;
				case "box_replace": return j==1||j==3;
				case "box_index", "box_slice": return j==1;
				case "box_cat": return j%2==1;
				default: return false;
			}
			return s.kind==Kind.call&&s.to&&!s.to.builtin&&s.mode!=Mode.asClassical&&s.save<0&&s.restore<0;
		}
		static bool looks(ref const Stmt s,size_t j){ return j==1&&isBox(s,"box_index"); }
		// (Not both of them run.)
		static bool apart(ref const Stmt a,ref const Stmt b){
			foreach(ref x;a.cond) if(!x.r.q) foreach(ref y;b.cond) if(!y.r.q&&x.r.id==y.r.id&&x.v!=y.v) return true;
			return false;
		}
		static bool makesBoxes(ref const Stmt s){ return s.kind==Kind.cond||s.kind==Kind.call||s.kind==Kind.builtin&&s.to.s.startsWith("box"); }
		bool any=false;
		foreach(ref s;stmts) if(s.kind==Kind.call||isBox(s,"box_replace")){ any=true; break; }
		if(noOwned||!any) return;
		boxes.fill(f.ncregs,cast(ubyte)0); returned.fill(f.ncregs,cast(ubyte)0); literalOf.fill(f.ncregs,cast(Lit)null);
		usesAt.fill(f.ncregs+2,0);
		foreach(x;f.cargs) boxes[x.id]=1;
		foreach(k,ref s;stmts){
			if(s.kind==Kind.literal&&!s.cond.length&&s.cret.length&&s.lit.k==Lit.K.int_) literalOf[s.cret[0].id]=s.lit;
			foreach(x;s.cargs) usesAt[x.id+2]++;
			if(makesBoxes(s)) foreach(x;s.cret) boxes[x.id]=1;
		}
		foreach(i;2..usesAt.length) usesAt[i]+=usesAt[i-1];
		uses.fill(usesAt[usesAt.length-1],Use());
		foreach(k,ref s;stmts) foreach(j,x;s.cargs) uses[usesAt[x.id+1]++]=Use(cast(uint)k,cast(uint)j);
		Use[] usesOf(uint r){ return uses.room[usesAt[r]..usesAt[r+1]]; }
		if(retC) foreach(x;f.cret) if(returned[x.id]<2) returned[x.id]++;
		// Whether two registers are the same number (1), or two (-1).
		int same(uint a,uint b){ if(a==b) return 1; auto x=literalOf[a], y=literalOf[b]; return x&&y?x.i==y.i?1:-1:0; }
		uint owners=0;
		ownOf.fill(f.ncregs,noOwn);
		uint idOf(uint reg){
			if(ownOf[reg]==noOwn&&owners<64) ownOf[reg]=owners++;
			return ownOf[reg];
		}
		bool last(size_t k,size_t j){
			auto s=&stmts[k];
			immutable reg=s.cargs[j].id;
			if(returned[reg]) return false;
			auto all=usesOf(reg);
			immutable index=looks(*s,j);
			if(index&&all.length>64) return false;
			foreach(ref u;all){
				if(u.at==k){ if(u.arg!=j) return false; continue; }
				auto t=&stmts[u.at];
				if(apart(*s,*t)) continue;
				if(u.at<k){ if(!looks(*t,u.arg)) return false; continue; }
				// (Of an array of arrays, one of these is taken out, and after that the others are asked for, or another one is put there.)
				if(!index) return false;
				if(looks(*t,u.arg)){ if(t.cargs.length!=3||same(t.cargs[2].id,s.cargs[2].id)!=-1) return false; continue; }
				if(!isBox(*t,"box_replace")||u.arg!=1||t.cargs.length!=4||same(t.cargs[2].id,s.cargs[2].id)!=1) return false;
				foreach(ref w;all) if(w.at>u.at||w.at==u.at&&w.arg!=u.arg) return false;
			}
			return true;
		}
		foreach(k,ref s;stmts){
			if(s.cargs.length!=3&&isBox(s,"box_index")) continue;
			foreach(j,x;s.cargs) if(boxes[x.id]&&takes(s,j)&&last(k,j)){
				immutable n=idOf(x.id);
				if(n==noOwn) continue;
				if(given[k]==none){ given[k]=cast(uint)owns.length; foreach(i;0..s.cargs.length) owns.put(noOwn); }
				owns[given[k]+j]=n;
			}
		}
		if(retC) foreach(j,x;f.cret){
			uint n=noOwn;
			if(boxes[x.id]&&returned[x.id]==1&&usesOf(x.id).all!(u=>looks(stmts[u.at],u.arg))) n=idOf(x.id);
			ownRets.put(n);
		}
		foreach(x;f.cargs) ownArgs.put(ownOf[x.id]);
		if(owners) foreach(k,ref s;stmts) if(makesBoxes(s)&&s.cret.any!(x=>ownOf[x.id]!=noOwn)){
			gives[k]=cast(uint)owns.length;
			foreach(x;s.cret) owns.put(ownOf[x.id]);
		}
	}
	// Whether a function is one of Silq's library that the machine does itself: by its name and what it takes and gives.
	bool noNative; // (for tests: `SLQ2D_HQ_NATIVE=0`)
	uint native(Fn f){
		bool has(size_t c,size_t qc,size_t qi,size_t q,size_t cr=0){ return !noNative&&f.cargs.length==c&&f.qcargs.length==qc&&f.qiargs.length==qi&&f.qret.length==q&&f.cret.length==cr; }
		switch(f.name){
			case "silq_builtin.qindex": return has(3,2,0,1)?HqNative.qindex:0;
			case "silq_builtin.qswap": return has(3,1,2,2)?HqNative.qswap:0;
			case "silq_builtin.promote_vec_i": return has(5,0,0,1)?HqNative.promote:0;
			case "silq_builtin.cslice_i": return has(4,1,0,1)?HqNative.slice:0;
			case "silq_builtin.repeat": return has(2,1,0,1)?HqNative.repeat:0;
			case "silq_builtin.measure_uint": return has(1,0,1,0,1)?HqNative.measure:0;
			default: return 0;
		}
	}
	// Whether a function has nothing to do with qubits: neither it nor what it calls. Its classical part is all of it then.
	bool noShort; // (for tests: `SLQ2D_HQ_SHORT=0`)
	bool onlyClassical(Name name){
		if(noShort) return false;
		if(name.classical) return name.classical==1;
		if(!name.f) return false;
		// (Those that call themselves: until something else is found.)
		search++;
		Name[] seen=[name];
		name.seen=search;
		for(size_t i=0;i<seen.length;i++){
			auto h=seen[i].f;
			bool no=!h||h.qcargs.length||h.qiargs.length||h.qret.length;
			if(!no) foreach(ref s;h.body) if(!s.never){
				if(s.kind==Kind.literal||s.kind==Kind.cond||s.kind==Kind.builtin||s.kind==Kind.abort) continue;
				if(s.kind!=Kind.call||!s.to||s.to.builtin||s.to.classical==2||s.cond.any!(x=>x.r.q)){ no=true; break; }
				if(!s.to.classical&&s.to.seen!=search){ s.to.seen=search; seen~=s.to; }
			}
			if(no){ name.classical=2; return false; }
		}
		foreach(n;seen) n.classical=1;
		return true;
	}
	// Whether there is something left of a statement, as it is then.
	bool stays(VMode mode,ref Stmt s){
		if(s.never) return false;
		if(mode!=VMode.cls&&s.kind==Kind.call&&s.mode!=Mode.classical&&s.mode!=Mode.asClassical&&s.save<0&&s.restore<0&&s.to&&!s.to.builtin&&onlyClassical(s.to)){
			// (The classical part does it all, wherever the classical part of the condition holds. Of its quantum part nothing is left.)
			if(s.mode!=Mode.measure) return false;
			s.mode=Mode.classical;
			s.whole=false;
			if(s.cond.any!(x=>x.r.q)) s.cond=s.cond.filter!(x=>!x.r.q).array;
		}
		return true;
	}
	// One statement: its kind and flags, its length, its conditions, its registers, then what its kind needs.
	List!uint more;
	void statement(Fn f,Variant v,ref Stmt s,uint[int] slots,uint k){
		immutable mode=modeOf(v);
		// (What is classical, an abort included, runs where the classical part of the condition holds: as in hqir,
		// the quantum part says nothing to it. And on what is only classical, there is no quantum part.)
		immutable classicalOp=s.kind==Kind.abort||s.kind==Kind.literal||s.kind==Kind.cond||s.kind==Kind.builtin;
		VOp op;
		uint aux=0;
		more.length=0;
		final switch(s.kind){
			case Kind.literal: op=VOp.lit; arity(f,s,0,1); more.put(literal(s.lit)); break;
			case Kind.cond: op=VOp.cond; arity(f,s,3,1); break;
			case Kind.abort: op=VOp.abort; more.put(str(s.why)); break;
			case Kind.builtin: op=VOp.cb; if(!s.cret.length) fail(f,s,"missing classical result"); builtin(f,s,aux); break;
			case Kind.csplit:
				if(mode==VMode.cls) return;
				op=VOp.csplit; has(f,s,1,1,0,2,0); break;
			case Kind.cmerge:
				if(mode==VMode.cls) return;
				op=VOp.cmerge; has(f,s,1,2,0,1,0); break;
			case Kind.qsplit: op=VOp.qsplit; has(f,s,0,1,0,2,0); break;
			case Kind.qmerge: op=VOp.qmerge; has(f,s,0,2,1,1,0); break;
			case Kind.forget:
				if(mode==VMode.cls) return;
				op=VOp.forget; has(f,s,0,1,0,0,0); break;
			case Kind.garbagePut, Kind.garbageGet: fail(f,s,"unsupported garbage_put or garbage_get");
			case Kind.call: call(f,v,s,slots,op,aux); break;
		}
		immutable start=code.length;
		code.put(0); code.put(0); code.put(where(f,s));
		void facts(bool q){
			immutable at=code.length;
			code.put(0);
			foreach(x;s.cond) if(x.r.q==q){ code.put(x.r.id<<1|(x.v?1:0)); code[at]++; }
		}
		facts(false);
		if(classicalOp||mode==VMode.cls) code.put(0); else facts(true);
		uint fl=0;
		if(mode!=VMode.cls&&s.gin>=0) fl|=VFl.gin;
		if(wholeApart(s,mode)) fl|=VFl.whole;
		// A qubit of the condition, or a value that the statement only reads, that is an error: as in hqir, what it
		// would take goes as an error, and what it would make is one. (A split by a classical value takes what it is.)
		if(mode==VMode.state&&s.kind!=Kind.csplit&&!classicalOp&&(s.cond.any!(x=>x.r.q)||s.qcargs.length)) fl|=VFl.errPath;
		immutable owner=given[k]!=none||gives[k]!=none;
		if(owner) fl|=VFl.owns;
		ids(s.cargs);
		if(mode==VMode.cls){ code.put(0); code.put(0); ids(s.cret); code.put(0); }
		else{ ids(s.qcargs); ids(s.qiargs); ids(s.cret); ids(s.qret); }
		if(owner){
			list(given[k]==none?null:owns[][given[k]..given[k]+s.cargs.length]);
			list(gives[k]==none?null:owns[][gives[k]..gives[k]+s.cret.length]);
		}
		code.put(more[]);
		code[start]=op|fl<<8|aux<<16;
		code[start+1]=cast(uint)(code.length-start);
	}
	// Whether a whole call can be one whose quantum part does not run: under a fact of a qubit, or, on the state,
	// with a quantum argument that it reads, which can be an error (see `VFl.errPath`). Its classical part runs
	// then, as the classical call would have, whatever the qubits are.
	static bool wholeApart(ref const Stmt s,VMode mode){
		return s.kind==Kind.call&&s.whole&&mode!=VMode.cls&&(s.cond.any!(x=>x.r.q)||mode==VMode.state&&s.qcargs.length);
	}
	void arity(Fn f,ref Stmt s,size_t c,size_t r){
		if(s.cargs.length<c) fail(f,s,"missing classical argument");
		if(s.cret.length<r) fail(f,s,"missing classical result");
	}
	void has(Fn f,ref Stmt s,size_t c,size_t qi,size_t qc,size_t qr,size_t cr){
		if(s.cargs.length<c) fail(f,s,"missing classical argument");
		if(s.qiargs.length<qi) fail(f,s,"missing quantum argument");
		if(s.qcargs.length<qc) fail(f,s,"missing const quantum argument");
		if(s.qret.length<qr) fail(f,s,"missing quantum result");
		if(s.cret.length<cr) fail(f,s,"missing classical result");
	}
	void builtin(Fn f,ref Stmt s,ref uint aux){
		void arity(size_t n){ if(s.cargs.length!=n) fail(f,s,format("%s takes %s arguments",s.fn,n)); }
		auto name=s.to.s;
		if(name.startsWith("float_")){
			auto op=name["float_".length..$];
			if(auto i=vmFloat2.countUntil(op)+1){ arity(2); aux=CB.float2; more.put(cast(uint)(i-1)); return; }
			if(auto i=vmFloat1.countUntil(op)+1){ arity(1); aux=CB.float1; more.put(cast(uint)(i-1)); return; }
		}
		void box(CB op){ aux=op; more.put(tag(s.tag)); }
		switch(name){
			case "bool_xor": aux=CB.boolXor; return;
			case "int_linear":
				if(s.ints.length!=s.cargs.length+1) fail(f,s,"int_linear has a coefficient for each argument");
				aux=CB.intLinear; more.put(numbers(s.ints));
				return;
			case "int_mul": aux=CB.intMul; return;
			case "int_div": arity(2); aux=CB.intDiv; return;
			case "int_mod": arity(2); aux=CB.intMod; return;
			case "int_pow": arity(2); aux=CB.intPow; return;
			case "int_gcd": arity(2); aux=CB.intGcd; return;
			case "int_cmp_eq": arity(2); aux=CB.intEq; return;
			case "int_cmp_lt": arity(2); aux=CB.intLt; return;
			case "int_bit_xor", "int_bit_or", "int_bit_and":{
				aux=name=="int_bit_xor"?CB.intXor:name=="int_bit_or"?CB.intOr:CB.intAnd;
				immutable Num[1] bias=s.ints.length?s.ints[0]:Num(name=="int_bit_and"?-1:0);
				more.put(numbers(bias[]));
				return;
			}
			case "float_hypot3": arity(3); aux=CB.floatHypot3; return;
			case "float_floor_int": arity(1); aux=CB.floatFloorInt; return;
			case "float_ceil_int": arity(1); aux=CB.floatCeilInt; return;
			case "float_nearest_int_even": arity(1); aux=CB.floatNearestEven; return;
			case "float_from_int": arity(1); aux=CB.floatFromInt; return;
			case "float_cmp_eq": arity(2); aux=CB.floatEq; return;
			case "float_cmp_lt": arity(2); aux=CB.floatLt; return;
			case "box": box(CB.box); return;
			case "box_repeat": arity(2); box(CB.boxRepeat); return;
			case "box_cat": box(CB.boxCat); return;
			case "box_index": arity(3); box(CB.boxIndex); return;
			case "box_replace": arity(4); box(CB.boxReplace); return;
			case "box_slice": arity(4); box(CB.boxSlice); return;
			case "box_reverse": arity(2); box(CB.boxReverse); return;
			case "func": aux=CB.func; more.put(s.tag?fnRef(s.tag):vmNone); return;
			case "qt_size": arity(1); aux=CB.qtSize; return;
			case "qt_dummy": arity(1); aux=CB.qtDummy; return;
			case "qt_tuple": aux=CB.qtTuple; return;
			case "qt_vector": arity(2); aux=CB.qtVector; return;
			case "qt_array": arity(2); aux=CB.qtArray; return;
			default: fail(f,s,"unknown builtin "~name);
		}
	}
	void call(Fn f,Variant v,ref Stmt s,uint[int] slots,ref VOp op,ref uint aux){
		immutable mode=modeOf(v), bits=mode==VMode.bits;
		immutable save=s.save>=0?slots[s.save]+1:0, restore=s.restore>=0&&s.restore in slots?slots[s.restore]+1:0;
		if(s.restore>=0&&!restore) fail(f,s,"an uncomputation without its computation");
		immutable indirect=!s.to, builtin=!indirect&&s.to.builtin;
		if(indirect&&!s.cargs.length) fail(f,s,"missing classical argument");
		if(!indirect&&!s.to.f&&!builtin) fail(f,s,"call of an undefined function "~s.fn);
		// What it calls: a value (the ways in which values are called are the ways in which their functions are
		// needed), a builtin, or a function of the program in the way given.
		void target(Variant w){
			if(indirect){ aux=VTarget.indirect; more.put(0); valuesCalled(w); }
			else if(builtin){ aux=VTarget.builtin; more.put(str(s.to)); }
			else{ aux=VTarget.fn; more.put(need(s.to,w)); }
		}
		void how(uint a,uint b){ more.put(a); more.put(b); more.put(save); more.put(restore); }
		final switch(s.mode){
			case Mode.none: assert(0);
			case Mode.circuit, Mode.circuitRev:
				// (The whole function: it is told what to do, and that is not under the conditions of the call, see `hqCircuit`.)
				if(mode==VMode.cls) assert(0);
				if(s.cret.length) fail(f,s,"circuit_call with classical results");
				if(s.qcargs.length) fail(f,s,"circuit_call with a const quantum argument");
				if(builtin) fail(f,s,"circuit_call of a builtin");
				op=VOp.callQ; target(bits?Variant.asC:Variant.full);
				how(s.mode==Mode.circuitRev?4:3,0);
				return;
			case Mode.classical:
				op=VOp.callCls; target(Variant.cls);
				how(0,0);
				return;
			case Mode.asClassical:
				if(!bits&&(s.qcargs.length||s.qiargs.length||s.qret.length)) fail(f,s,"call_as_classical with quantum arguments outside of a function on classical values");
				op=VOp.callAsC; target(Variant.asC);
				how(0,0);
				// (The whole function, for where the classical values for its qubits do not do: see `superposes`. Of a
				// value, each function that it can be is needed as a whole.)
				if(!builtin&&!s.qcargs.length&&!s.qiargs.length&&!s.qret.length&&superposes()){
					if(indirect){ valuesCalled(Variant.full); more.put(1); }
					else more.put(need(s.to,Variant.full)+1);
				}
				return;
			case Mode.measure, Mode.qfree, Mode.mfree, Mode.qfreeRev, Mode.mfreeRev:
				immutable rev=s.mode==Mode.qfreeRev||s.mode==Mode.mfreeRev;
				if(mode==VMode.cls) assert(0); // (in the classical part only what has classical results is left: see `body`)
				op=VOp.callQ;
				target(bits?(rev?Variant.asCRev:s.mode==Mode.measure?Variant.asC:Variant.asCFwd):(rev?Variant.rev:s.mode==Mode.measure?Variant.full:Variant.fwd));
				how(rev?2:s.mode==Mode.measure?0:1,rev?1:0); // (for a value: the full function, its quantum part, or the reverse)
				// (A whole call under facts of qubits: where they do not hold, on classical values for the qubits,
				// or where one is an error, on the state, the classical part runs, as the classical call did.)
				if(wholeApart(s,mode)){
					more.put(indirect?0:need(s.to,Variant.cls));
					if(indirect) valuesCalled(Variant.cls);
				}
				return;
		}
	}
}

// A print function for what the function that runs gives, where the program does not have one (`hqir --dump`
// leaves out what is not called, as `silq_main_print`): from HQIR that Silq's writer made for it (`text`).
// The functions that that defines are put in a namespace of their own (`prefix`), but for the builtins of the
// runtime, and added to the program, if the print function and what it calls and has as values then are all
// there: not those of the program, which hqir may have changed (as the arguments that a function does not use).
// Returns its name, or null.
string addPrint(Program prog,string text,string prefix){
	auto first=new Program;
	read(first,text,"(print function)");
	string[string] rename;
	foreach(name;first.order) if(!isBuiltin(name)) rename[name]=prefix~name;
	if("silq_main_print" !in rename) return null;
	auto fresh=new Program;
	read(fresh,text,"(print function)",rename);
	// (What it reaches.)
	bool[string] seen;
	string[] todo;
	void want(const Name n){ if(n&&n.s !in seen){ seen[n.s]=true; todo~=n.s; } }
	void lit(const Lit l){
		if(l.k==Lit.K.func) want(l.name);
		foreach(x;l.items) lit(x);
	}
	want(nameOf(rename["silq_main_print"]));
	while(todo.length){
		auto n=todo[$-1];
		todo=todo[0..$-1];
		auto f=n in fresh.fns;
		if(!f){ if(isBuiltin(n)) continue; return null; }
		foreach(ref st;f.body){
			if(st.kind==Kind.call) want(st.to);
			else if(st.kind==Kind.literal) lit(st.lit);
			else if(st.kind==Kind.builtin&&st.to.numbers==-4) want(st.tag);
		}
	}
	foreach(name;fresh.order) if(name in seen&&name in prog.fns) return null; // (not a name of the program's, as it is in the namespace)
	immutable before=cast(uint)prog.places.length-1;
	prog.places~=fresh.places[1..$];
	foreach(name;fresh.order) if(name in seen){
		auto f=fresh.fns[name];
		foreach(ref st;f.body) if(st.at) st.at+=before;
		prog.fns[name]=f;
		prog.order~=name;
	}
	return rename["silq_main_print"];
}
Program readFiles(string[] files){
	auto prog=new Program;
	foreach(f;files) read(prog,textOf(f),f);
	return prog;
}
// The text of a file, which has to be UTF-8.
string textOf(string file){
	static import std.file;
	auto s=cast(string)std.file.read(file);
	checkText(s);
	return s;
}
void checkText(string s){
	import std.utf : decode;
	// (Most of it is ASCII.)
	for(size_t i=0;i<s.length;){
		if(i+8<=s.length&&!(*cast(const(ulong)*)(s.ptr+i)&0x8080808080808080)) i+=8;
		else if(s[i]<0x80) i++;
		else decode(s,i);
	}
}
// The name of the function to run in a program of HQIR: as Silq names it (`main`), or as HQIR does (`silq_function.main`).
string entryName(Program prog,string entry){
	if(entry !in prog.fns&&"silq_function."~entry in prog.fns) return "silq_function."~entry;
	return entry;
}
void dumpFn(Fn f){
	import std.stdio : stderr;
	string r(Reg x){ return format("%s%s",x.q?"%":"$",x.id); }
	string rs(Reg[] xs){ return xs.map!(x=>r(x)).join(", "); }
	stderr.writefln("def %s(%s%s%s) <- %s",f.name,rs(f.cargs),f.cargs.length&&f.qcargs.length?", ":"",rs(f.qcargs),rs(f.qiargs));
	foreach(ref s;f.body){
		string cond=s.cond.length?format("if[%-(%s, %)] ",s.cond.map!(c=>format("%s=%s",r(c.r),c.v?1:0))):s.never?"if[0] ":"";
		string rets=(s.cret~s.qret).length?rs(s.cret~s.qret)~" := ":"";
		string what;
		final switch(s.kind){
			case Kind.abort: what="abort"; break;
			case Kind.cond: what="cond"; break;
			case Kind.literal: what="literal["~s.lit.toString()~"]"; break;
			case Kind.builtin: what=s.fn; break;
			case Kind.call: what=format("%s[%s]",s.mode,s.fn); break;
			case Kind.csplit: what="csplit"; break;
			case Kind.qsplit: what="qsplit"; break;
			case Kind.cmerge: what="cmerge"; break;
			case Kind.qmerge: what="qmerge"; break;
			case Kind.forget: what="autoforget"; break;
			case Kind.garbagePut: what="garbage_put"; break;
			case Kind.garbageGet: what="garbage_get"; break;
		}
		string args=rs(s.cargs~s.qcargs);
		string g=(s.gout>=0?format(" !garbage_out %s",s.gout):"")~(s.gin>=0?format(" !garbage_in %s",s.gin):"");
		stderr.writefln("\t%s%s%s(%s)%s%s",cond,rets,what,args,s.qiargs.length?" <- "~rs(s.qiargs):"",g);
	}
	stderr.writefln("\treturn %s",rs(f.cret~f.qret));
}
// The words of a program of HQIR, for the runtime's machine (see `hqVmLoad`):
// `entry` is run, and `print` makes what it gives a value to print; that is
// printed as `view` says, which is how Silq prints a value of the type of the
// result (see `hvPutView`), or as the value alone says, if there is none.
const(ubyte)[] lowerProgram(Program prog,string entry,string print,string view=null,bool json=false){
	entry=entryName(prog,entry);
	auto quiet=NoCollections(true);
	// (As hqir does with what it reads: forgets become uncomputations, where they can.)
	import std.process : environment;
	if(environment.get("SLQ2D_HQ_FORGETS","")!="0") foreach(name;prog.order) if(auto fn=name in prog.fns){ string why; materializeForgets(*fn,why); }
	foreach(name;prog.order) if(auto fn=name in prog.fns) garbageStays(*fn);
	// (For tests: `SLQ2D_HQ_DUMP=f` writes function f after that, as text like HQIR, to standard error.)
	if(auto only=environment.get("SLQ2D_HQ_DUMP",null)) foreach(name;prog.order) if(auto fn=name in prog.fns) if(name==only) dumpFn(*fn);
	auto t=new Lowering(prog);
	t.noPairs=environment.get("SLQ2D_HQ_PAIRS","")=="0";
	t.noMerge=environment.get("SLQ2D_HQ_MERGE","")=="0";
	t.whyMerge=environment.get("SLQ2D_HQ_MERGE","")=="why";
	t.noMemo=environment.get("SLQ2D_HQ_MEMO","")=="0";
	t.noBits=environment.get("SLQ2D_HQ_BITS","")=="0";
	t.noNative=environment.get("SLQ2D_HQ_NATIVE","")=="0";
	t.noOwned=environment.get("SLQ2D_HQ_OWNED","")=="0";
	t.noShort=environment.get("SLQ2D_HQ_SHORT","")=="0";
	t.view=view; t.json=json;
	return t.lower(entry,print);
}
// The main module of the program that runs the words of a program of HQIR
// (`words`: the name of their file, for `import`; null: slq2d hands them over, see `slqWords`): it runs `main` and prints
// what it gives as `silq --run` does. (With `--print-format=json-stream`, the
// writing of JSON comes before it.)
string vmProgram(string words,bool json){
	// (Not `hqWords`, which the runtime has: `--emit-d` writes both into one module.)
	return (words.length?format("immutable ubyte[] hqProgramWords=cast(immutable(ubyte)[])import(%(%s%));\n",[words]):"")~format("enum hqJson=%s;\n",json)~vmEntry
		~format("int main(string[] args){ hqVmLoad(%s); %sreturn slqMain(args,[&slqEntry0]); }\n",words.length?"hqProgramWords":"slqWords()",json?"slqJsonStream=true; ":"");
}
private immutable string vmEntry=q"EOD
void slqEntry0(){
	qReset();
	qAsideOn=qLateOn=false; // (the machine reads the words of its rows itself)
	hpBegin();
	HV[] cr; HQ[] qr;
	if(hqVMainBits) hpRunBits(hqVMain,cr,qr); else hpRun(hqVMain,null,cr,qr);
	hqShowAll(cr,qr,null);
}
EOD"~vmShow;
// For a circuit that a program of HQIR became (`--match-silq` and `--match-hqir` of a program of OpenQASM): what comes after it,
// where it would be printed. (`words`: both, see `matchedWords`.)
string vmMatched(string words,bool json){
	return format("enum hqJson=%s;\n",json)~vmShow
		~"void qaShow_(const(QaShown)[] shown){ HV[] cr; HQ[] qr; auto places=hqFollow(cr,qr); hqShowAll(cr,qr,places); }\n"
		~format("int main(string[] args){ hqLoadBoth(%s); %sreturn slqMain(args,[&slqEntry0]); }\n",words.length?format("cast(immutable(ubyte)[])import(%(%s%))",[words]):"slqWords()",json?"slqJsonStream=true; ":"");
}
// The words of a circuit and those of the program that it was made from, in one: how long the first ones are, and how many bits
// tell no outcome of the program, before both.
const(ubyte)[] matchedWords(const(ubyte)[] circuit,const(uint)[] untold,const(ubyte)[] program){
	auto a=appender!(ubyte[])();
	uint[] lengths=[cast(uint)circuit.length,cast(uint)untold.length];
	a.put(cast(ubyte[])lengths);
	a.put(cast(const(ubyte)[])untold);
	a.put(circuit);
	while(a[].length&15) a.put(cast(ubyte)0);
	a.put(program);
	return a[];
}
private immutable string vmShow=q"EOD
// Prints what `main` gives. (`places`: where the qubits of its quantum results are in the rows, one after the other, if they are
// not where these say.)
void hqShowAll(HV[] cr,HQ[] qr,const(uint)[] places){
	immutable view=hqVView, print=hqVPrint;
	size_t qubits=0;
	foreach(ref q;qr) qubits+=q.err?1:q.t.n;
	if(hqVMainQ&&qubits==0){
		// (A quantum result without qubits is a classical value, which Silq prints as one: an empty
		// array of qubits, say.)
		HV v;
		HB[] args;
		foreach(q;qr) args~=hbOfBools(q.t,null);
		if(print!=vmNone){ HV[] pc; HB[] pq; hqVmBits(print,cr,[],args,pc,pq); v=pc.length?pc[$-1]:HV.init; }
		else v=hvJoined(cr,args);
		static if(hqJson) slqJsonState(1,(size_t i){ hvJson(v); },(size_t a,size_t b)=>false);
		else hvPutView(v,view);
		slqPut("\n");
	}else if(hqVMainQ){
		// Each row: the print function on the bits that it has of the results.
		// (Of a result, the bits that are the same in all rows, and the others: where they are in the rows, and in it.)
		static struct Bit{ uint at; size_t to; }
		auto same=new ulong[][qr.length]; auto other=new Bit[][qr.length];
		size_t from=0;
		foreach(j,ref q;qr){
			if(q.err) slqFail("the result is an error");
			if(places !is null){
				same[j]=hbRoom(q.t.n);
				foreach(k;0..q.t.n) other[j]~=Bit(places[from+k],k);
				from+=q.t.n;
				continue;
			}
			if(q.form==HQForm.known) continue;
			same[j]=hbRoom(q.t.n);
			foreach(k,id;hqSee(q)){
				if(!hpIsAlways(id)) other[j]~=Bit(hpAt(id),k);
				else if(id==hpYes) same[j][k>>6]|=1UL<<(k&63);
			}
		}
		qaSettle();
		qReal();
		auto vals=new HV[qN];
		auto words=new Read[qaWords.length];
		foreach(l;other) foreach(x;l) qaReal(x.at>>6);
		foreach(l;other) foreach(x;l) words[x.at>>6]=qRead(qaWords[x.at>>6]); // (the rows stay where they are now)
		foreach(i;0..qN){
			auto args=new HB[qr.length];
			foreach(j,ref q;qr){
				if(q.form==HQForm.known&&places is null){ args[j]=q.bits; hbShare(args[j]); continue; }
				auto w=same[j].dup;
				foreach(x;other[j]) if((cast(ulong)words[x.at>>6][i]^qaNot[x.at>>6])>>(x.at&63)&1) w[x.to>>6]|=1UL<<(x.to&63);
				args[j]=hbOfWords(q.t,w);
			}
			if(print!=vmNone){
				HV[] pc; HB[] pq;
				hqVmBits(print,cr,[],args,pc,pq);
				vals[i]=pc.length?pc[$-1]:HV.init;
			}else vals[i]=hvJoined(cr,args);
		}
		static if(hqJson) slqJsonState(qN,(size_t i){ hvJson(vals[i]); },(size_t a,size_t b)=>hvCmp(vals[a],vals[b])<0);
		else qPrintState((size_t i){ hvPutView(vals[i],view); },(size_t a,size_t b)=>hvCmp(vals[a],vals[b])<0);
		slqPut("\n");
	}else{
		HV v;
		if(print!=vmNone){ HV[] pc; hqVmCls(print,cr,pc); v=pc.length?pc[$-1]:HV.init; }
		else v=cr.length==1?cr[0]:hvBox(hqTuple,cr);
		static if(hqJson) slqJsonState(1,(size_t i){ hvJson(v); },(size_t a,size_t b)=>false);
		else hvPutView(v,view);
		slqPut("\n");
	}
}

EOD";
// The file of Silq that a function of HQIR was compiled from, as its statements say (`!loc`), if they say one.
string sourceOf(Program prog,string entry){
	auto f=entryName(prog,entry) in prog.fns;
	if(!f) return null;
	static bool silq(string file){ return file.endsWith(".slq")||file.endsWith(".slq)"); }
	string most(R)(R fns){
		auto uses=new size_t[](prog.places.length);
		foreach(g;fns) foreach(ref s;g.body) uses[s.at]++;
		size_t[string] count;
		foreach(i,n;uses) if(i&&n&&silq(prog.places[i].file)) count[prog.places[i].file]+=n;
		string best;
		foreach(k,n;count) if(!best.length||n>count[best]||n==count[best]&&k<best) best=k;
		return best;
	}
	auto r=most([*f]);
	// (Else that of all functions: the function can have no statement with a place.)
	return r.length?r:most(prog.fns.byValue);
}

// The part of the runtime of generated programs (module slqrt) that programs
// of HQIR stand on: it is compiled with the rest of the runtime, whose state,
// columns and gates it uses.
immutable string hqirRuntime=vmShared~q"EOD
// ---- HQIR programs ----
// What the HQIR frontend translates to stands on these: a classical value of
// any of the kinds that HQIR has, the type of a quantum value, a quantum value
// as the columns of its qubits (or as their bits, where a function runs on
// classical values for them), and the qubits that a statement is controlled by.

// A quantum type: what the qubits of a quantum value make up, normalized as
// hqir does it (what holds no qubits is the unit, a tuple of one type a vector).
final class HT{
	enum K: ubyte{ unit, qubit, vector, tuple }
	K k;
	uint length; // of a vector
	HT item;     // of a vector
	HT[] items;  // of a tuple
	uint n;      // qubits
	size_t hash; // (the same for the same type)
	HT[] each;   // of a vector: the type of each item, once asked for (see `itemTypes`)
	HT[] made;   // vectors of it, by their length (one for each last digit in base 16)
	private this(K k){ this.k=k; }
	__gshared HT unit, qubit;
	shared static this(){ unit=new HT(K.unit); qubit=new HT(K.qubit); qubit.n=1; unit.hash=0x9E3779B97F4A7C15UL; qubit.hash=0xC2B2AE3D27D4EB4FUL; }
	static size_t mixed(size_t h,size_t x){ h=(h^x)*0x9E3779B97F4A7C15UL; return h^h>>32; }
	static HT vector(size_t len,HT v){
		if(len==0||v.k==K.unit) return unit;
		if(len>uint.max) slqFail("vector length out of range");
		if(!v.made.length) v.made=new HT[16];
		auto had=v.made[len&15];
		if(had !is null&&had.length==len) return had;
		auto r=new HT(K.vector); r.length=cast(uint)len; r.item=v; r.n=cast(uint)(len*v.n); r.hash=mixed(v.hash,len);
		return v.made[len&15]=r;
	}
	// (With the last ones that it made, by a hash of the items: a program has the same few types again and again.)
	static HT tuple(scope HT[] items){
		if(!items.length) return unit;
		static struct Made{ HT[] items; HT t; }
		__gshared Made[256] made;
		size_t h=items.length;
		foreach(x;items) h=(h^cast(size_t)cast(void*)x)*0x9E3779B97F4A7C15UL;
		auto m=&made[h>>56];
		if(m.items.length==items.length){
			bool found=true;
			foreach(j,x;items) if(x !is m.items[j]){ found=false; break; }
			if(found) return m.t;
		}
		m.items=items.dup;
		bool same=true;
		foreach(x;items) if(!x.eq(items[0])){ same=false; break; }
		if(same) return m.t=items[0].k==K.unit?unit:vector(items.length,items[0]);
		auto r=new HT(K.tuple); r.items=m.items;
		foreach(x;items){ r.n+=x.n; r.hash=mixed(r.hash,x.hash); }
		return m.t=r;
	}
	bool eq(HT b){
		if(this is b) return true;
		if(k!=b.k||hash!=b.hash) return false;
		final switch(k){
			case K.unit, K.qubit: return true;
			case K.vector: return length==b.length&&item.eq(b.item);
			case K.tuple:
				if(items.length!=b.items.length) return false;
				foreach(i,x;items) if(!x.eq(b.items[i])) return false;
				return true;
		}
	}
	// How many items it has (none for a qubit).
	long len(){ final switch(k){ case K.qubit: return -1; case K.unit: return 0; case K.vector: return length; case K.tuple: return items.length; } }
	// The types of its `count` items (a unit has as many units as are asked for).
	HT[] itemTypes(size_t count){
		final switch(k){
			case K.qubit: slqFail("index out of bounds");
			case K.unit: auto r=new HT[count]; r[]=unit; return r;
			case K.vector:
				if(count!=length) slqFail("index out of bounds");
				// (Kept, as that of a tuple is: no one writes into it.)
				if(each.length!=count){ each=new HT[count]; each[]=item; }
				return each;
			case K.tuple:
				if(count!=items.length) slqFail("index out of bounds");
				return items;
		}
	}
	override string toString(){
		import std.format : format;
		final switch(k){
			case K.unit: return "qt_unit";
			case K.qubit: return "qt_qubit";
			case K.vector: return format("qt_vector[%s](%s)",length,item);
			case K.tuple: return format("qt_tuple(%-(%s,%))",items);
		}
	}
}
// The tags of boxes, by number.
__gshared string[] hqTagNames;
__gshared uint[string] hqTagIds;
uint hqTag(string s){
	if(auto p=s in hqTagIds) return *p;
	immutable r=cast(uint)hqTagNames.length;
	hqTagNames~=s;
	hqTagIds[s]=r;
	return r;
}
__gshared uint hqTuple, hqArray, hqRational, hqComplex, hqUnion, hqBitvec, hqQtypes, hqRtti, hqQfunc;
shared static this(){
	hqTuple=hqTag("silq.tuple"); hqArray=hqTag("silq.array"); hqRational=hqTag("silq.rational"); hqComplex=hqTag("silq.complex");
	hqUnion=hqTag("silq.union"); hqBitvec=hqTag("builtin.bitvec"); hqQtypes=hqTag("builtin.qtypes"); hqRtti=hqTag("silq.rtti"); hqQfunc=hqTag("silq.qfunc");
}
// A classical value.
enum HK: ubyte{ null_, bool_, int_, float_, box, func, qtype }
struct HV{
	HK k;
	bool b;
	bool told;   // depends on what a circuit measured (see `hqFollow`)
	bool own;    // of a component of a box, a box itself: nothing but this place has its items, if nothing but one place has those of the box (see `hqVmOwned`)
	uint tag;    // of a box; of a function value, its function
	union{       // (what the kind says)
		HV[] items; // of a box; what a function value has been given
		Z i;
		double f;
		HT qt;
	}
}
pragma(inline,true) HV hvBool(bool b){ HV v; v.k=HK.bool_; v.b=b; return v; }
pragma(inline,true) HV hvInt(Z i){ HV v; v.k=HK.int_; v.i=i; return v; }
pragma(inline,true) HV hvInt(long i){ return hvInt(Z(i)); }
pragma(inline,true) HV hvFloat(double f){ HV v; v.k=HK.float_; v.f=f; return v; }
HV hvBox(uint tag,HV[] items){ HV v; v.k=HK.box; v.tag=tag; v.items=items; return v; }
HV hvFunc(uint fn,HV[] args){ HV v; v.k=HK.func; v.tag=fn; v.items=args; return v; }
HV hvQt(HT t){ HV v; v.k=HK.qtype; v.qt=t; return v; }
// Whether something in a value depends on an outcome; and the same value, all of which does.
bool hvTold(ref const HV v){
	if(v.told) return true;
	if(v.k==HK.box||v.k==HK.func) foreach(ref x;v.items) if(hvTold(x)) return true;
	return false;
}
HV hvTell(HV v){
	v.told=true;
	if((v.k==HK.box||v.k==HK.func)&&v.items.length){
		v.items=v.items.dup;
		foreach(ref x;v.items) x=hvTell(x);
	}
	return v;
}
string hvKind(HV v){
	final switch(v.k){
		case HK.null_: return "builtin.null";
		case HK.bool_: return "builtin.bool";
		case HK.int_: return "builtin.int";
		case HK.float_: return "builtin.float";
		case HK.box: return hqTagNames[v.tag];
		case HK.func: return "builtin.func";
		case HK.qtype: return "builtin.qt";
	}
}
noreturn hqWrong(string what,HV v){ slqFail("Expected "~what~", got "~hvKind(v)); }
pragma(inline,true) bool hvB(HV v){ if(v.k!=HK.bool_) hqWrong("bool",v); return v.b; }
pragma(inline,true) Z hvZ(HV v){ if(v.k!=HK.int_) hqWrong("int",v); return v.i; }
pragma(inline,true) double hvF(HV v){ if(v.k!=HK.float_) hqWrong("float",v); return v.f; }
HT hvT(HV v){ if(v.k!=HK.qtype) hqWrong("qtype",v); return v.qt; }
size_t hvN(HV v,string what){
	auto z=hvZ(v);
	// (A size is small: one that a word does not hold could not be one.)
	if(!z.small||z.val<0) slqFail(what);
	return cast(size_t)z.val;
}
// Any number of times the same: nulls, or bits that are 0. (The items of a box are never changed in place, so all of these
// can be the same ones.)
HV[] hvMany(HK k)(size_t count){
	__gshared HV[] all;
	if(all.length<count){
		auto r=new HV[count<32?64:2*count];
		static if(k==HK.bool_) r[]=hvBool(false);
		all=r;
	}
	return all[0..count];
}
// The `count` items of a box of a tag; a null is a box of nulls of any length and tag.
HV[] hvItems(HV v,uint tag,size_t count){
	if(v.k==HK.null_) return hvMany!(HK.null_)(count);
	if(v.k!=HK.box||v.tag!=tag){
		import std.format : format;
		slqFail(v.k==HK.box?format("mismatching tag; got %s, expected %s",hqTagNames[v.tag],hqTagNames[tag]):"Expected box["~hqTagNames[tag]~"], got "~hvKind(v));
	}
	if(v.items.length!=count){
		import std.format : format;
		slqFail(format("mismatching length; got %s, expected %s",v.items.length,count));
	}
	return v.items;
}
bool hvEq(HV a,HV b){
	if(a.k!=b.k) return false;
	final switch(a.k){
		case HK.null_: return true;
		case HK.bool_: return a.b==b.b;
		case HK.int_: return a.i==b.i;
		case HK.float_: return a.f==b.f;
		case HK.box, HK.func:
			if(a.tag!=b.tag||a.items.length!=b.items.length) return false;
			foreach(j,x;a.items) if(!hvEq(x,b.items[j])) return false;
			return true;
		case HK.qtype: return a.qt.eq(b.qt);
	}
}

// ---- Classical builtins ----
Z hqFloorDiv(Z a,Z b){
	import std.bigint : BigInt;
	if(b==Z(0)) slqFail("division by zero");
	if(a.small&&b.small){ long x=a.val, y=b.val, q=x/y; if(x%y!=0&&((x<0)!=(y<0))) q--; return Z(q); }
	BigInt x=a.big, y=b.big, q=x/y, r=x%y;
	if(r!=0&&((r<0)!=(y<0))) q-=1;
	return Z(q);
}
Z hqFloorMod(Z a,Z b){
	import std.bigint : BigInt;
	if(b==Z(0)) slqFail("division by zero");
	if(a.small&&b.small){ long x=a.val, y=b.val, r=x%y; if(r!=0&&((r<0)!=(y<0))) r+=y; return Z(r); }
	BigInt x=a.big, y=b.big, r=x%y;
	if(r!=0&&((r<0)!=(y<0))) r+=y;
	return Z(r);
}
Z hqPow(Z a,Z n){
	if(n<Z(0)) slqFail("negative exponent");
	if(n>Z(uint.max)) slqFail("exponent too large");
	// (As often as programs of HQIR compute 2^n, for the width n of an integer: by squaring, in words until it does not fit.)
	if(a.small) return a.pow(n);
	import std.bigint : BigInt;
	BigInt r=1, x=a.big;
	ulong e=cast(ulong)n.toLong();
	while(e){ if(e&1) r*=x; e>>=1; if(e) x*=x; }
	return Z(r);
}
Z hqGcd(Z a,Z b){
	if(a.small&&b.small&&a.val!=long.min&&b.val!=long.min){
		long x=a.val<0?-a.val:a.val, y=b.val<0?-b.val:b.val;
		while(y){ immutable r=x%y; x=y; y=r; }
		return Z(x);
	}
	import std.bigint : BigInt;
	BigInt x=a.big, y=b.big;
	if(x<0) x=-x;
	if(y<0) y=-y;
	while(y!=0){ auto r=x%y; x=y; y=r; }
	return Z(x);
}
// (As the runtime of Silq programs has them: Phobos's are wrong for some negative numbers, see `slqBits`.)
Z hqBits(string op)(Z a,Z b){
	static if(op=="^") return slqXor(a,b);
	else static if(op=="&") return slqAnd(a,b);
	else return slqOr(a,b);
}
HV hqLinear(const(Z)[] k,HV[] args){
	Z r=k[0];
	foreach(j,a;args) r=r+k[j+1]*hvZ(a);
	return hvInt(r);
}
double hqFloat1(string f)(HV a){
	static import std.math;
	immutable x=hvF(a);
	static if(f=="neg") return -x;
	else static if(f=="sqrt") return std.math.sqrt(x);
	else static if(f=="cbrt") return std.math.cbrt(x);
	else static if(f=="exp") return std.math.exp(x);
	else static if(f=="exp2") return std.math.exp2(x);
	else static if(f=="expm1") return std.math.expm1(x);
	else static if(f=="log") return std.math.log(x);
	else static if(f=="log1p") return std.math.log1p(x);
	else static if(f=="log10") return std.math.log10(x);
	else static if(f=="log2") return std.math.log2(x);
	else static if(f=="sin") return std.math.sin(x);
	else static if(f=="cos") return std.math.cos(x);
	else static if(f=="tan") return std.math.tan(x);
	else static if(f=="asin") return std.math.asin(x);
	else static if(f=="acos") return std.math.acos(x);
	else static if(f=="atan") return std.math.atan(x);
	else static if(f=="cosh") return std.math.cosh(x);
	else static if(f=="sinh") return std.math.sinh(x);
	else static if(f=="tanh") return std.math.tanh(x);
	else static if(f=="acosh") return std.math.acosh(x);
	else static if(f=="asinh") return std.math.asinh(x);
	else static if(f=="atanh") return std.math.atanh(x);
	else static if(f=="erf"){ import core.stdc.math : erf; return erf(x); }
	else static if(f=="erfc"){ import core.stdc.math : erfc; return erfc(x); }
	else static if(f=="tgamma"){ import core.stdc.math : tgamma; return tgamma(x); }
	else static if(f=="lgamma"){ import core.stdc.math : lgamma; return lgamma(x); }
	else static assert(0,f);
}
double hqFloat2(string f)(HV a,HV b){
	static import std.math;
	immutable x=hvF(a), y=hvF(b);
	static if(f=="add") return x+y;
	else static if(f=="sub") return x-y;
	else static if(f=="mul") return x*y;
	else static if(f=="div") return x/y;
	else static if(f=="pow") return std.math.pow(x,y);
	else static if(f=="hypot2") return std.math.hypot(x,y);
	else static if(f=="atan2") return std.math.atan2(x,y);
	else static assert(0,f);
}
Z hqFloatToInt(double x){
	import std.math : isFinite;
	if(!isFinite(x)) slqFail("cannot convert a float that is not finite to an integer");
	if(x>-9.2e18&&x<9.2e18) return Z(cast(long)x);
	// (Larger ones exactly: a double is a multiple of a power of two.)
	import std.math : frexp, ldexp;
	int e;
	immutable m=frexp(x,e); // x = m·2^e, 0.5 ≤ |m| < 1
	import std.bigint : BigInt;
	BigInt r=cast(long)ldexp(m,53);
	e-=53;
	if(e>0) r<<=e; else r>>=-e;
	return Z(r);
}
HV hqFloorInt(HV a){ import std.math : floor; return hvInt(hqFloatToInt(floor(hvF(a)))); }
HV hqCeilInt(HV a){ import std.math : ceil; return hvInt(hqFloatToInt(ceil(hvF(a)))); }
HV hqNearestEven(HV a){ import std.math : rint; return hvInt(hqFloatToInt(rint(hvF(a)))); }
HV hqFromInt(HV a){
	auto z=hvZ(a);
	if(z.small) return hvFloat(cast(double)z.val);
	// (Rounded to nearest, ties to even, as Python's float() of an int.)
	import std.bigint : BigInt;
	auto b=z.big;
	immutable neg=b<0;
	if(neg) b=-b;
	int shift=0;
	while(b>=(BigInt(1)<<63)){ b>>=1; shift++; }
	import std.math : ldexp;
	auto r=ldexp(cast(double)b.toLong(),shift); // (close enough: the low bits lost are beyond a double)
	return hvFloat(neg?-r:r);
}
HV hqRepeat(uint tag,HV n,HV v){
	immutable len=hvN(n,"negative repeat count");
	if(len>(1<<30)) slqFail("overflow error");
	auto r=new HV[len];
	r[]=v;
	return hvBox(tag,r);
}
HV hqCat(uint tag,HV[] args){
	// (`~=` goes on behind the items of the first one where nothing else has done that yet: an array that grows by one
	// item at a time is not copied each time.)
	HV[] r;
	for(size_t j=0;j+1<args.length;j+=2){
		auto x=hvItems(args[j+1],tag,hvN(args[j],"box_cat: negative length"));
		if(!r.length) r=x; else if(x.length) r~=x;
	}
	return hvBox(tag,r);
}
HV hqIndex(uint tag,HV n,HV b,HV ix){
	immutable len=hvN(n,"box length negative");
	auto i=hvZ(ix);
	auto items=b.k==HK.null_?null:hvItems(b,tag,len);
	if(i<Z(0)||i>=Z(cast(long)len)) slqFail("box index out of bounds");
	if(!items.length) return HV.init;
	// (Two have it now, or it goes.)
	auto r=&items[cast(size_t)i.toLong()];
	auto x=*r;
	if(x.own) x.own=r.own=false;
	return x;
}
// (`own`: nothing asks for the box as it was, and nothing else has it.)
HV hqReplace(uint tag,HV n,HV b,HV ix,HV v,bool own=false){
	immutable len=hvN(n,"box length negative");
	auto items=hvItems(b,tag,len);
	auto i=hvZ(ix);
	if(i<Z(0)||i>=Z(cast(long)len)) slqFail("box index out of bounds");
	if(!own){ items=items.dup; foreach(ref x;items) x.own=false; }
	items[cast(size_t)i.toLong()]=v;
	return hvBox(tag,items);
}
HV hqSlice(uint tag,HV n,HV b,HV i0,HV i1){
	immutable len=hvN(n,"box length negative");
	auto items=hvItems(b,tag,len);
	auto s=hvZ(i0), e=hvZ(i1);
	if(s<Z(0)||s>e||e>Z(cast(long)len)) slqFail("box index out of bounds");
	return hvBox(tag,items[cast(size_t)s.toLong()..cast(size_t)e.toLong()]);
}
HV hqReverse(uint tag,HV n,HV b){
	auto items=hvItems(b,tag,hvN(n,"box length negative")).dup;
	import std.algorithm : reverse;
	reverse(items);
	return hvBox(tag,items);
}
HV hqPartial(int fn,HV[] args){
	if(fn>=0) return hvFunc(fn,args);
	if(!args.length||args[0].k!=HK.func) slqFail("func: expected function value as first arg");
	return hvFunc(args[0].tag,args[0].items~args[1..$]);
}
HV hqQtSize(HV t){ return hvInt(hvT(t).n); }
HV hqQtDummy(HV t){ return hvBox(hqBitvec,hvMany!(HK.bool_)(hvT(t).n)); }
HV hqQtTuple(HV[] ts){ auto r=new HT[ts.length]; foreach(j,t;ts) r[j]=hvT(t); return hvQt(HT.tuple(r)); }
HV hqQtVector(HV n,HV t){ return hvQt(HT.vector(hvN(n,"negative vector length"),hvT(t))); }
HV hqQtArray(HV n,HV b){
	auto items=hvItems(b,hqQtypes,hvN(n,"negative array length"));
	auto r=new HT[items.length];
	foreach(j,t;items) r[j]=hvT(t);
	return hvQt(HT.tuple(r));
}
noreturn hqAbort(string why,uint at){
	if(hqVmProfiling){ import core.stdc.stdio : fprintf, stderr; fprintf(stderr,"an abort, in:\n"); hqVmDump(); }
	slqFail(why.length?why:"Aborted",at);
}

// ---- Quantum values ----
// A qubit is a bit of the words that the rows have for the qubits of a program of OpenQASM (`qaWords`, see there), at a place
// that nothing else has as long as a quantum value has it. What is done to it goes into the list of that machine. Nearly
// all statements of a program of HQIR compute a qubit from others or compute it back: they are a step or two each, what is
// computed and computed back before the list is done is not done at all, and the list is one pass over the rows. It has
// steps for words of qubits as well, sums and comparisons (`QaWide`), and one that says that no row is where some
// conditions hold (`qaNone`): where a qubit goes that has to be 0.
// Arrays of qubits, cut from blocks of 2 KB: a program makes one or two in most statements. (The GC keeps a block for as long
// as something has a part of it.) What is in one is for whoever asks for it to set.
uint[] hpArray(size_t n){
	import core.memory : GC;
	__gshared uint* at, end;
	if(n>end-at){
		if(n>128) return new uint[n];
		at=cast(uint*)GC.malloc(2048,GC.BlkAttr.NO_SCAN); end=at+512;
	}
	auto r=at[0..n];
	at+=n;
	return r;
}
uint[] hpKept(const(uint)[] x){ auto r=hpArray(x.length); r[]=x[]; return r; }
uint[] hpOne(uint x){ auto r=hpArray(1); r[0]=x; return r; }
// The quantum results of a builtin: whoever calls one puts them where they belong at once.
HQ[] hqGives(size_t n){
	__gshared HQ[] room;
	if(room.length<n) room=new HQ[n<16?16:2*n];
	return room[0..n];
}
HQ[] hqGives(HQ x){ auto r=hqGives(1); r[0]=x; return r; }
// The qubits of a quantum value, in the order of its type. Most of what a program computes with is the same in all rows that
// it is in, as what came from classical values is, or has parts that are. Such a value has no qubits: it is `known`, as bits
// (see `HB`). Else it is a list of qubits (`flat`): each a place, a copy (see `HpCopy`), or one of two places that are 0 and 1
// in all rows (see `hpAlways`). A large one of which parts are known, or that was put together, is the values that it is made
// of, one after the other (`tree`): so an array is not copied for each component. (An error, where a statement failed
// under a quantum condition, has no qubits at all.)
enum HQForm: ubyte{ flat, known, tree }
struct HQ{
	HT t;
	union{
		uint[] q;
		struct{ ulong w; HbNode x; }
		HqParts node;
	}
	bool err;
	HQForm form;
	bool lent; // some of its qubits can be copies
	this(HT t,uint[] q,bool err,bool lent=false){ this.t=t; this.q=q; this.err=err; this.lent=lent; }
	this(HB b){ t=b.t; w=b.w; x=b.x; form=HQForm.known; }
	HB bits()const{ HB b; b.t=cast(HT)t; b.w=w; b.x=cast(HbNode)x; return b; }
}
final class HqParts{
	uint refs=1;   // how many values have it: the halves of one that a qubit splits (nothing in it is a copy then)
	HQ[] parts;    // not one of them without qubits
	size_t[] ends; // where each ends
}
// How many quantum values have a place. The halves of a value that a qubit splits have the same places, until they are one
// again: what is there is the first half's in the rows where that qubit is 0, and the second half's in the others. A value
// that is only made, or only there, under a condition is 0 in the other rows. So where a value goes, its places are 0 in the
// rows that it was in, and a place that no value has any more is 0 in all rows. It is free then: now, or when the list is done.
__gshared uint[] hpHeld;
// Most qubits that a program makes are copies of others (`dup`), of all that a function takes, which are asked for and go
// again, and nothing changes them or the original meanwhile. Such a copy has no place: it is one of these, and what is asked
// of it is asked of the original's place. It gets a place when it changes, or before the original does.
enum uint hpCopy=1u<<30; // in a qubit: it is a copy, and the rest its number
struct HpCopy{
	uint of;              // the place: that of the original, or its own
	bool own, never;      // (never: the rows that it is in are none)
	uint held;            // how many quantum values have it
	uint next, prev;      // the copies of the same place, by their numbers plus 1
	const(uint)[] where;  // the rows that it is in: qubits, as in the condition of a statement
}
__gshared HpCopy[] hpCopies; __gshared uint hpCopied, hpSpare; // (so many are in use or were; and one that is not, plus 1)
__gshared uint[] hpFirst; // of the places: one that is a copy of it, plus 1
pragma(inline,true) uint hpAt(uint id){ return id&hpCopy?hpCopies[id^hpCopy].of:id; }
pragma(inline,true) bool hpLent(uint id){ return (id&hpCopy)&&!hpCopies[id^hpCopy].own; }
pragma(inline,true) ref uint hpHolds(uint id){ return *(id&hpCopy?&hpCopies[id^hpCopy].held:&hpHeld[id]); }
// Two places that are the same in all rows, 0 and 1, in a word that has nothing else, and that no value has for itself: what a
// qubit is that is known, in a list with others that are not.
__gshared uint hpNo=uint.max, hpYes=uint.max;
uint hpAlways(bool v){
	if(hpNo==uint.max){
		immutable w=qaWords.length;
		hpGrow();
		hpFree[w]=0;
		hpNo=cast(uint)(64*w+63); hpYes=hpNo-1;
		qaNot[w]|=1UL<<62;
		hpHeld[hpNo]=hpHeld[hpYes]=1u<<30;
	}
	return v?hpYes:hpNo;
}
pragma(inline,true) bool hpIsAlways(uint id){ return id==hpNo||id==hpYes; }
// A copy of a qubit, in the rows where a condition holds.
uint hpCopyOf(uint id,const(uint)[] where,bool never){
	uint k=hpSpare;
	if(k){ k--; hpSpare=hpCopies[k].next; }
	else{ if(hpCopied==hpCopies.length) hpCopies.length=hpCopied?2*hpCopied:256; k=hpCopied++; }
	auto c=&hpCopies[k];
	c.own=false; c.never=never; c.held=1; c.where=where;
	hpLink(k,hpAt(id));
	return k|hpCopy;
}
void hpLink(uint k,uint at){
	auto c=&hpCopies[k];
	immutable n=hpFirst[at];
	c.of=at; c.prev=0; c.next=n;
	if(n) hpCopies[n-1].prev=k+1;
	hpFirst[at]=k+1;
}
void hpUnlink(uint k){
	auto c=&hpCopies[k];
	if(c.prev) hpCopies[c.prev-1].next=c.next; else hpFirst[c.of]=c.next;
	if(c.next) hpCopies[c.next-1].prev=c.prev;
}
// No value has it any more (or its place is something else's now).
void hpCopyGoes(uint k){
	auto c=&hpCopies[k];
	if(!c.own) hpUnlink(k);
	c.where=null; c.next=hpSpare;
	hpSpare=k+1;
}
// A value has it no more, and what it is does not matter: it has no place.
void hpReturn(uint id){ if(!--hpCopies[id^hpCopy].held) hpCopyGoes(id^hpCopy); }
// A copy gets a place of its own.
void hpSettle(uint k){
	immutable at=hpNew();
	auto c=&hpCopies[k];
	immutable from=c.of;
	hpUnlink(k);
	c.of=at; c.own=true;
	if(c.never) return;
	uint[24] room=void;
	immutable uint[1] one=[from];
	if(auto x=hcAll(c.where,one[],room[])) hpX(at,x);
}
// What is at a place is about to change, or to go: its copies get another. (One for those that are in some of the rows of another.
// What a copy has that is in no row at all does not matter: it goes with any of them, and none goes with it.)
void hpKeep(uint at){
	while(hpFirst[at]){
		uint k=uint.max;
		for(uint j=hpFirst[at];j;j=hpCopies[j-1].next) if(!hpCopies[j-1].never&&(k==uint.max||hpCopies[j-1].where.length<hpCopies[k].where.length)) k=j-1;
		if(k==uint.max) k=hpFirst[at]-1;
		hpSettle(k);
		immutable to=hpCopies[k].of;
		auto where=hpCopies[k].where;
		next: for(uint j=hpFirst[at];j;){
			immutable i=j-1;
			j=hpCopies[i].next;
			if(!hpCopies[i].never) foreach(u;where){ bool has=false; foreach(v;hpCopies[i].where) if(v==u) has=true; if(!has) continue next; }
			hpUnlink(i);
			hpLink(i,to);
		}
	}
}
// The place of a qubit that is about to change: one that nothing else is told by.
uint hpOwn(uint id){
	if(hpLent(id)) hpSettle(id^hpCopy);
	immutable at=hpAt(id);
	if(hpFirst[at]) hpKeep(at);
	return at;
}
// The last value that has a qubit has it no more: its place, for `hpAway`.
uint hpEnds(uint id){
	immutable at=hpAt(id);
	if(hpFirst[at]) hpKeep(at);
	if(id&hpCopy) hpCopyGoes(id^hpCopy);
	hpHeld[at]=0;
	return at;
}
__gshared ulong[] hpFree, hpLeft; // the places that are free, and those that will be, by words
__gshared size_t hpLow;           // no word before this one has any that is free
void hpBegin(){
	qaQubits=0; qaWords=null; qaNot=null;
	hpHeld=null; hpFree=null; hpLeft=null; hpLow=0; hpNo=hpYes=uint.max;
	hpCopies=null; hpFirst=null; hpCopied=hpSpare=0;
	qaWaitNothing();
	qaBases=false; // (what a register is is read from the rows here in many places)
	qaLazy=false;
	qaDone=&hpDone;
	if(hqVWheres.length) qaWhereNow=&hqNode;
}
// Another word, 0 in all rows. It has no column until something in it is not the same in all rows any more: many
// qubits are gone again before the list with what makes them is done.
void hpGrow(){
	qaGrow(qNew());
	hpHeld.length=hpFirst.length=qaHas.length;
	if(hqVWheres.length) qaEndWhere.length=qaHas.length;
	hpFree~=ulong.max; hpLeft~=0;
}
// The list is done: those that are 0 now are free. A word that has nothing else needs no column.
void hpDone(){
	if(hqNodes.length>1){ hqNodes.length=1; hqNodes.assumeSafeAppend(); hqNodeTime++; } // (no check asks for them any more)
	foreach(w,ref left;hpLeft){
		if(left){ hpFree[w]|=left; qaFixed[w]|=left; left=0; if(w<hpLow) hpLow=w; }
		auto c=qaWords[w];
		if(hpFree[w]==ulong.max&&c.isLive&&!qOwed&&!qDense){ // (not one that gates still wait for)
			immutable loose=qLoose;
			qaFill[w]=qaFirst(w);
			qRelease(c);
			qLoose=loose; // (the same in all rows, it told none apart)
		}
	}
	if(qChecking) hpCheck();
}
// (With SLQ_CHECK=1: whether the places that are free are 0 in all rows.)
void hpCheck(){
	foreach(w,free;hpFree) if(free){
		if(!qaWords[w].isLive){ if((qaFill[w]^qaNot[w])&free) slqFail("slq2d: a free qubit that is not 0; this is a bug in slq2d"); continue; }
		if(qDense){ // (only amplitudes: the first row, and what differs in others)
			import core.bitop : bsr;
			ulong varies=qaFirst(w)^qaNot[w];
			foreach(b;0..bsr(qN)) if(qFullCol[b] is qaWords[w]) varies|=qFullFlip[b];
			if(varies&free) slqFail("slq2d: a free qubit that is not 0; this is a bug in slq2d");
			continue;
		}
		auto c=qRead(qaWords[w]);
		foreach(i;0..qN) if((cast(ulong)c[i]^qaNot[w])&free) slqFail("slq2d: a free qubit that is not 0; this is a bug in slq2d");
	}
}
// The place of a qubit that is 0. (The highest bit of a word first: the rows are in the order of the words, and the qubits
// that come first are more often those that gates like `H` act on. Of the words the first: few are in use for long.)
uint hpNew(){
	import core.bitop : bsr;
	while(hpLow<hpFree.length&&!hpFree[hpLow]) hpLow++;
	if(hpLow==hpFree.length) hpGrow();
	immutable w=hpLow, b=bsr(hpFree[w]), at=cast(uint)(64*w+b);
	hpFree[w]^=1UL<<b;
	hpHeld[at]=1;
	return at;
}
// No value has it any more, and it is 0 in all rows when the list is done.
void hpAway(uint at){
	if(auto has=qaHas[at]){
		// (What is left there only gives factors.)
		immutable m=qaPend[at], f=qaOther(at)?Amp(m[6],m[7]):Amp(m[0],m[1]);
		qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f);
		qaHas[at]=0;
	}
	immutable w=at>>6;
	if(!hpZero(at)){ hpLeft[w]|=1UL<<(at&63); return; }
	hpFree[w]|=1UL<<(at&63);
	if(w<hpLow) hpLow=w;
}
// A place that no value has any more becomes 0, whatever it is: the other qubits say it as well. Says whether that is not
// known here.
bool hpClear(uint at){
	if(qaHas[at]) qaPendOut(at);
	immutable w=at>>6, one=1UL<<(at&63);
	bool v;
	if(!qaKnows(at,v)&&qaFixed[w]&one&&!(qaReads[w]&one)){
		// (What the list does to it is for nothing.)
		for(uint k=qaLast[at];k;){
			immutable before=qaBefore(k-1,at);
			auto wide=qaQueue[k-1].wide;
			if(wide is null||wide.changed.length==1) qaGoes(k-1);
			k=before;
		}
	}
	immutable known=qaKnows(at,v);
	if(!known){ qaLose[w]|=one; qaEnds=qaLoses=true; }
	else if(v) qaNot[w]^=one;
	hpAway(at);
	if(!known&&qaDirect) qaQueueOut();
	return !known;
}
bool hpZero(uint at){ bool v; return qaKnows(at,v)&&!v; }
HT hqRoom(size_t n){ return HT.vector(n,HT.qubit); } // (the type of so many qubits)
// Whether the qubit of a value is the same wherever the value is, and what.
bool hqSure(ref const HQ q,out bool v){
	if(q.form==HQForm.known){ v=q.w!=0; return true; }
	if(hpIsAlways(q.q[0])){ v=q.q[0]==hpYes; return true; }
	return false;
}
uint hqOne(ref const HQ q){
	if(q.t.n!=1) slqFail("Expected a qubit");
	return q.form==HQForm.known?hpAlways(q.w!=0):q.q[0];
}
// A list of qubits as a value: known, if all are.
HQ hqList(HT t,uint[] q,bool lent){
	foreach(id;q) if(!hpIsAlways(id)) return HQ(t,q,false,lent);
	if(q.length<=64){ ulong w=0; foreach(j,id;q) if(id==hpYes) w|=1UL<<j; return HQ(hbSmall(t,w)); }
	auto w=hbRoom(q.length);
	foreach(j,id;q) if(id==hpYes) w[j>>6]|=1UL<<(j&63);
	return HQ(hbOfWords(t,w));
}
size_t hqPartOf(const HqParts N,size_t at){
	size_t lo=0, hi=N.ends.length-1;
	while(lo<hi){ immutable m=(lo+hi)/2; if(N.ends[m]>at) hi=m; else lo=m+1; }
	return lo;
}
// The qubits of a value, from one on, as they are. (They stay the value's.)
void hqSeeInto(ref const HQ v,size_t at,uint[] r){
	final switch(v.form){
		case HQForm.flat: r[]=v.q[at..at+r.length]; return;
		case HQForm.known:{
			auto b=v.bits;
			immutable no=hpAlways(false), yes=hpAlways(true);
			for(size_t j=0;j<r.length;j+=64){
				immutable k=r.length-j<64?r.length-j:64;
				ulong w=hbAt(b,at+j,k);
				foreach(ref id;r[j..j+k]){ id=w&1?yes:no; w>>=1; }
			}
			return;
		}
		case HQForm.tree:
			size_t got=0;
			if(r.length) for(size_t p=hqPartOf(v.node,at);got<r.length;p++){
				immutable from=at+got-(p?v.node.ends[p-1]:0), left=v.node.ends[p]-at-got, k=left<r.length-got?left:r.length-got;
				hqSeeInto(v.node.parts[p],from,r[got..got+k]);
				got+=k;
			}
			return;
	}
}
const(uint)[] hqSee(ref const HQ v){
	if(v.form==HQForm.flat) return v.q;
	auto r=hpArray(v.t.n);
	hqSeeInto(v,0,r);
	return r;
}
// One more value has the qubits of this one: the other half of it.
void hqHold(ref HQ v){
	final switch(v.form){
		case HQForm.flat: foreach(id;v.q) hpHolds(id)++; return;
		case HQForm.known: if(v.x !is null) v.x.refs++; return;
		case HQForm.tree: v.node.refs++; return;
	}
}
// The parts of a value that goes. (An array that nothing else has, if nothing else has the value.)
HQ[] hqOpen(ref HQ v){
	auto N=v.node;
	if(N.refs==1) return N.parts;
	N.refs--;
	auto r=N.parts.dup;
	foreach(ref p;r) hqHold(p);
	return r;
}
// The qubits of a value that goes: they are the list's now.
void hqTakeInto(ref HQ v,uint[] r){
	if(v.form!=HQForm.tree){ hqSeeInto(v,0,r); if(v.form==HQForm.known&&v.x !is null) hbLeave(v.x); return; }
	size_t at=0;
	foreach(ref p;hqOpen(v)){ hqTakeInto(p,r[at..at+p.t.n]); at+=p.t.n; }
}
uint[] hqTake(ref HQ v){
	if(v.form==HQForm.flat) return v.q;
	auto r=hpArray(v.t.n);
	hqTakeInto(v,r);
	return r;
}
// The same, for what changes them: one that is known gets a place, which is what it is where the condition holds.
uint[] hqReal(ref HQ v,HC h){
	auto q=hqTake(v);
	bool any=false;
	foreach(id;q) any|=hpIsAlways(id);
	if(!any) return q;
	auto r=hpKept(q);
	foreach(ref id;r) if(hpIsAlways(id)){ immutable one=id==hpYes; id=hpNew(); if(one) hpXWhere(id,h); }
	return r;
}
// Values one after the other. Up to 512 qubits are one list, and so many bits one part of what has others; a node has up to 128
// parts, or parts that are nodes.
enum size_t hqSmall=512, hqMost=128;
private bool hqJoins(ref HQ a,ref HQ b){
	immutable n=a.t.n, m=b.t.n;
	if(n+m>hqSmall||a.form==HQForm.tree||b.form==HQForm.tree) return false;
	if(a.form==HQForm.known&&b.form==HQForm.known){ a=HQ(hbJoin(hqRoom(n+m),a.bits,b.bits)); return true; }
	immutable lent=a.lent||b.lent;
	auto q=hpArray(n+m);
	hqTakeInto(a,q[0..n]); hqTakeInto(b,q[n..$]);
	a=HQ(hqRoom(n+m),q,false,lent);
	return true;
}
// (The array of parts is the node's own.)
void hqTidy(HqParts N){
	auto ps=N.parts;
	size_t k=0;
	foreach(j;1..ps.length) if(!hqJoins(ps[k],ps[j])) ps[++k]=ps[j];
	ps=ps[0..k+1];
	while(ps.length>hqMost){
		auto up=new HQ[(ps.length+63)/64];
		foreach(j,ref u;up) u=hqNode(null,ps[64*j..64*j+64<ps.length?64*j+64:ps.length].dup);
		ps=up;
	}
	N.parts=ps;
	N.ends=new size_t[ps.length];
	size_t at=0;
	foreach(j,ref p;ps) N.ends[j]=at+=p.t.n;
}
HQ hqNode(HT t,HQ[] parts){
	bool known=true;
	foreach(ref p;parts) known&=p.form==HQForm.known;
	if(parts.length>1&&!known){
		auto N=new HqParts;
		N.parts=parts;
		hqTidy(N);
		if(N.parts.length>1){
			HQ r;
			r.t=t is null?hqRoom(N.ends[$-1]):t; r.node=N; r.form=HQForm.tree;
			foreach(ref p;N.parts) r.lent|=p.lent;
			return r;
		}
		parts=N.parts;
	}
	size_t n=0;
	foreach(ref p;parts) n+=p.t.n;
	if(t is null) t=hqRoom(n);
	if(parts.length==1){ auto r=parts[0]; r.t=t; return r; }
	auto items=new HB[parts.length];
	foreach(j,ref p;parts) items[j]=p.bits;
	return HQ(hbPack(t,items));
}
HQ hqOf(HT t,scope HQ[] parts){
	if(!t.n) return HQ(hbSmall(t,0));
	size_t some=0, last=0;
	bool known=true, lent=false;
	foreach(j,ref p;parts) if(p.t.n){ some++; last=j; known&=p.form==HQForm.known; lent|=p.lent; }
	if(some==1){ auto r=parts[last]; r.t=t; return r; }
	if(known&&t.n<=64){
		ulong w=0; size_t at=0;
		foreach(ref p;parts) if(p.t.n){ w|=p.w<<at; at+=p.t.n; }
		return HQ(hbSmall(t,w));
	}
	if(!known&&t.n<=hqSmall){
		auto q=hpArray(t.n);
		size_t at=0;
		foreach(ref p;parts) if(p.t.n){ hqTakeInto(p,q[at..at+p.t.n]); at+=p.t.n; }
		return HQ(t,q,false,lent);
	}
	auto ps=new HQ[some];
	size_t k=0;
	foreach(ref p;parts) if(p.t.n) ps[k++]=p;
	return hqNode(t,ps);
}
HQ hqJoin(HT t,HQ a,HQ b){
	immutable n=a.t.n, m=b.t.n;
	if(!m){ a.t=t; return a; }
	if(!n){ b.t=t; return b; }
	if(a.form==HQForm.known&&b.form==HQForm.known) return HQ(hbJoin(t,a.bits,b.bits));
	if(n+m>hqSmall){
		// (What grows at one end does so in place.)
		if(a.form==HQForm.tree&&a.node.refs==1){
			auto N=a.node;
			a.t=t; a.lent|=b.lent;
			if(hqJoins(N.parts[$-1],b)) N.ends[$-1]=n+m;
			else{ N.parts~=b; if(N.parts.length>hqMost) hqTidy(N); else N.ends~=n+m; }
			return a;
		}
		if(b.form==HQForm.tree&&b.node.refs==1){
			auto N=b.node;
			b.t=t; b.lent|=a.lent;
			N.parts=a~N.parts;
			hqTidy(N);
			return b;
		}
	}
	HQ[2] two=[a,b];
	return hqOf(t,two[]);
}
void hqCut(HQ v,HT ta,HT tb,ref HQ a,ref HQ b){
	immutable n=ta.n, m=tb.n;
	if(!m){ a=v; a.t=ta; b=HQ(hbSmall(tb,0)); return; }
	if(!n){ b=v; b.t=tb; a=HQ(hbSmall(ta,0)); return; }
	final switch(v.form){
		case HQForm.flat: a=hqList(ta,v.q[0..n],v.lent); b=hqList(tb,v.q[n..$],v.lent); return;
		case HQForm.known:{ HB x, y; hbCut(v.bits,ta,tb,x,y); a=HQ(x); b=HQ(y); return; }
		case HQForm.tree:
			immutable p=hqPartOf(v.node,n), from=p?v.node.ends[p-1]:0, to=v.node.ends[p];
			auto ps=hqOpen(v);
			if(from==n){ a=hqOf(ta,ps[0..p]); b=hqOf(tb,ps[p..$]); return; }
			HQ x, y;
			hqCut(ps[p],hqRoom(n-from),hqRoom(to-n),x,y);
			auto left=ps[0..p]~x, right=y~ps[p+1..$];
			a=hqOf(ta,left); b=hqOf(tb,right);
			return;
	}
}
// The items of a value, by their types.
void hqApart(HQ v,scope HT[] types,HQ[] r){
	if(v.form==HQForm.flat){ size_t at=0; foreach(j,t;types){ r[j]=hqList(t,v.q[at..at+t.n],v.lent); at+=t.n; } return; }
	if(v.form==HQForm.known){
		if(types.length==1){ r[0]=v; r[0].t=types[0]; return; }
		auto b=v.bits;
		size_t at=0;
		foreach(j,t;types){ r[j]=HQ(hbPart(b,at,t)); at+=t.n; }
		hbDrop(b);
		return;
	}
	auto ps=hqOpen(v);
	size_t k=0;
	HQ next=ps[0];
	foreach(j,t;types){
		HQ[] got;
		size_t left=t.n;
		while(left){
			immutable n=next.t.n;
			if(n<=left){ got~=next; left-=n; next=++k<ps.length?ps[k]:HQ.init; continue; }
			HQ x, rest;
			hqCut(next,hqRoom(left),hqRoom(n-left),x,rest);
			got~=x; next=rest; left=0;
		}
		r[j]=hqOf(t,got);
	}
}
// A large one that is known, in parts, so that one of them can be something else.
HQ hqPieces(HQ v){
	immutable n=v.t.n;
	size_t k=hqSmall;
	while(64*k<n) k*=64;
	auto N=new HqParts;
	N.parts=new HQ[(n+k-1)/k]; N.ends=new size_t[N.parts.length];
	auto b=v.bits;
	foreach(j,ref p;N.parts){ immutable m=n-j*k<k?n-j*k:k; p=HQ(hbPart(b,j*k,hqRoom(m))); N.ends[j]=j*k+m; }
	hbDrop(b);
	HQ r;
	r.t=v.t; r.node=N; r.form=HQForm.tree;
	return r;
}
// Another component in place of the one that is there, which is what this gives.
HQ hqSwapAt(ref HQ v,size_t at,HQ item){
	immutable n=item.t.n, all=v.t.n;
	auto ti=item.t, tv=v.t;
	if(!n) return HQ(hbSmall(ti,0));
	if(n==all){ auto old=v; old.t=ti; v=item; v.t=tv; return old; }
	if(v.form==HQForm.known){
		if(item.form==HQForm.known){ auto b=v.bits; auto old=hbSwap(b,at,item.bits); v=HQ(b); return HQ(old); }
		v=all>hqSmall?hqPieces(v):HQ(tv,hqTake(v),false);
	}
	if(v.form==HQForm.flat){
		auto old=hqList(ti,v.q[at..at+n],v.lent);
		immutable lent=v.lent||item.lent, known=item.form==HQForm.known;
		auto q=hpKept(v.q);
		hqTakeInto(item,q[at..at+n]);
		v=known?hqList(tv,q,lent):HQ(tv,q,false,lent);
		return old;
	}
	auto N=v.node;
	if(N.refs>1){ auto own=new HqParts; own.ends=N.ends.dup; own.parts=hqOpen(v); v.node=N=own; }
	v.lent|=item.lent;
	immutable known=item.form==HQForm.known;
	immutable p=hqPartOf(N,at), from=p?N.ends[p-1]:0;
	HQ old;
	if(at+n<=N.ends[p]) old=hqSwapAt(N.parts[p],at-from,item);
	else{
		// (It lies in several parts.)
		size_t e=p;
		while(N.ends[e]<at+n) e++;
		immutable to=N.ends[e];
		HQ a, r, c;
		hqCut(hqOf(hqRoom(to-from),N.parts[p..e+1]),hqRoom(at-from),hqRoom(to-at),a,r);
		hqCut(r,ti,hqRoom(to-at-n),old,c);
		auto ps=N.parts[0..p].dup;
		if(a.t.n) ps~=a;
		ps~=item;
		if(c.t.n) ps~=c;
		ps~=N.parts[e+1..$];
		N.parts=ps;
		hqTidy(N);
	}
	if(known){
		bool every=true;
		foreach(ref x;N.parts) every&=x.form==HQForm.known;
		if(every) v=hqNode(tv,N.parts);
	}
	return old;
}
// What a value has from a qubit on, as a value of a type of its own: a copy, in the rows where a condition holds.
HQ hqCopy(ref const HQ v,size_t at,HT t,HC h){
	immutable n=t.n;
	if(!n) return HQ(hbSmall(t,0));
	final switch(v.form){
		case HQForm.known: auto b=v.bits; return HQ(hbPart(b,at,t));
		case HQForm.flat: return hqList(t,hqCopies(v.q[at..at+n],h),true);
		case HQForm.tree:
			HQ[] got;
			size_t k=0;
			for(size_t p=hqPartOf(v.node,at);k<n;p++){
				immutable from=at+k-(p?v.node.ends[p-1]:0), left=v.node.ends[p]-at-k, m=left<n-k?left:n-k;
				got~=hqCopy(v.node.parts[p],from,hqRoom(m),h);
				k+=m;
			}
			return hqOf(t,got);
	}
}
// A value that goes, and is what another has from a qubit on.
void hqUncopy(const HQ src,size_t at,HQ q,HC h){
	immutable n=q.t.n;
	if(!n) return;
	if(q.form==HQForm.tree){ foreach(ref p;hqOpen(q)){ immutable m=p.t.n; hqUncopy(src,at,p,h); at+=m; } return; }
	if(src.form==HQForm.tree){
		size_t k=0;
		HQ rest=q;
		for(size_t p=hqPartOf(src.node,at);k<n;p++){
			immutable from=at+k-(p?src.node.ends[p-1]:0), left=src.node.ends[p]-at-k, m=left<n-k?left:n-k;
			HQ x, y;
			hqCut(rest,hqRoom(m),hqRoom(n-k-m),x,y);
			hqUncopy(src.node.parts[p],from,x,h);
			rest=y; k+=m;
		}
		return;
	}
	if(q.form==HQForm.known){
		auto b=q.bits;
		if(src.form==HQForm.known){
			auto all=src.bits, want=hbPart(all,at,q.t);
			if(!hbSame(b,want)) hqNever(h);
			hbDrop(want);
		}else hqUndup(src.q[at..at+n],hqSee(q),h);
		hbDrop(b);
		return;
	}
	if(src.form==HQForm.flat){ hqUndup(src.q[at..at+n],q.q,h); return; }
	auto s=hpArray(n);
	hqSeeInto(src,at,s);
	hqUndup(s,q.q,h);
}
// A value goes, whatever it is, where a condition holds. Says whether that is something that the rows do not say in another way.
bool hqDropAll(HQ q,HC h){
	if(q.err) return false;
	if(q.form==HQForm.known){ if(q.x !is null) hbLeave(q.x); return false; }
	bool lost=false;
	if(q.form==HQForm.tree){ foreach(ref p;hqOpen(q)) lost|=hqDropAll(p,h); return lost; }
	foreach(id;q.q){
		if(hpIsAlways(id)) continue;
		if(hpLent(id)){ hpReturn(id); continue; }
		if(hpHolds(id)==1){ lost|=hpClear(hpEnds(id)); continue; }
		hpHolds(id)--;
		immutable at=hpOwn(id);
		if(qaHas[at]) qaPendOut(at);
		uint[24] room=void;
		immutable uint[1] self=[at];
		if(auto c=hcAnd(h,self[],room[])){ qaPut(at,1,0,c); qaLoses=lost=true; }
	}
	return lost;
}
// The qubits that a statement is controlled by, with the highest bit set where it has to be 0.
final class HC{
	uint[] c;
	const(uint)[] kept; // the same, for the copies that are made there (see `hcKept`)
	bool never;  // two of them contradict each other
	bool err;    // a qubit of the condition is an error: the statement makes errors, and checks nothing
	bool spare;  // one of those that are kept for the next (see `hcFor`)
	uint[] cs;   // what `c` is in, then
}
// The condition of a statement, with what the qubits of its own have to be (see `hqVmStmt`): one that went before
// is used again, as the statements under quantum conditions of a program of HQIR make one each.
__gshared HC[] hcSpare;
__gshared size_t hcSpares;
void hcAdd(HC r,ref size_t k,uint u){
	foreach(x;r.cs[0..k]) if((x&~qaZero)==(u&~qaZero)){ if(x!=u) r.never=true; return; }
	r.cs[k++]=u;
}
HC hcFor(HC base,const(uint)[] qc,HQ[] qv){
	HC r;
	if(hcSpares){ r=hcSpare[--hcSpares]; hcSpare[hcSpares]=null; }
	else{ r=new HC; r.spare=true; }
	r.err=base?base.err:false; r.never=base?base.never:false; r.kept=null;
	immutable nb=base?base.c.length:0, most=nb+qc.length;
	if(r.cs.length<most) r.cs=new uint[most<16?16:2*most];
	if(base) r.cs[0..nb]=base.c[];
	size_t k=nb;
	foreach(x;qc){
		auto q=&qv[x>>1];
		// (As `hcWith` has it, one by one: a qubit that is an error is left out, and makes the whole one.)
		if(q.err){ r.err=true; continue; }
		if(q.t.n!=1) slqFail("Failed to evaluate condition quantum part: register not a qubit");
		bool v;
		if(hqSure(*q,v)){ if(v!=((x&1)!=0)) r.never=true; continue; }
		hcAdd(r,k,x&1?q.q[0]:q.q[0]|qaZero);
	}
	r.c=r.cs[0..k];
	return r;
}
// The condition of what never happens.
HC hcNone(){
	__gshared HC none;
	if(none is null){ none=new HC; none.never=true; }
	return none;
}
HC hcWith(HC base,uint at,bool v){
	auto r=new HC;
	r.cs=new uint[(base?base.c.length:0)+1];
	size_t k=0;
	if(base){ k=base.c.length; r.cs[0..k]=base.c[]; r.err=base.err; r.never=base.never; }
	hcAdd(r,k,v?at:at|qaZero);
	r.c=r.cs[0..k];
	return r;
}
void hcDone(HC h){
	if(h&&h.spare){
		h.c=null;
		if(hcSpares==hcSpare.length) hcSpare.length=hcSpare.length<16?16:2*hcSpare.length;
		hcSpare[hcSpares++]=h;
	}
}
bool hcNever(HC h){ return h !is null&&h.never; }
const(uint)[] hcKept(HC h){
	if(h is null||!h.c.length) return null;
	if(!h.kept.length) h.kept=hpKept(h.c);
	return h.kept;
}
// Conditions, and some more, as places, each once. (Null: they contradict each other, and never hold.)
const(uint)[] hcAnd(HC h,const(uint)[] more,uint[] room){
	if(hcNever(h)) return null;
	return hcAll(h is null?null:h.c,more,room);
}
const(uint)[] hcAll(const(uint)[] c,const(uint)[] more,uint[] room){
	if(room.length<c.length+more.length) room=new uint[c.length+more.length];
	size_t k=0;
	bool never=false;
	void add(uint u){
		immutable x=hpAt(u&~qaZero)|(u&qaZero);
		immutable at=x&~qaZero;
		if(hpIsAlways(at)){ if((at==hpYes)==((x&qaZero)!=0)) never=true; return; } // (it holds, or never does)
		foreach(y;room[0..k]) if((x^y)<<1==0){ if(x!=y) never=true; return; }
		room[k++]=x;
	}
	foreach(u;c) add(u);
	foreach(u;more) add(u);
	return never?null:room[0..k];
}
// `X` at a place where conditions, on places, hold.
void hpX(uint at,const(uint)[] c){
	static immutable QaM x=qaX;
	if(qaStateless) return;
	if(!qaHas[at]&&!qaDirect){
		uint[24] room=void;
		auto rest=c.length<=24?room[0..c.length]:new uint[c.length];
		size_t n=0;
		bool v, plain=true;
		foreach(u;c){
			if(qaKnows(u&~qaZero,v)){ if(v==((u&qaZero)!=0)) return; continue; }
			if(qaHas[u&~qaZero]==2) plain=false;
			rest[n++]=u;
		}
		if(!n){ qaNot[at>>6]^=1UL<<(at&63); return; }
		if(plain&&!(qaFullNow()&&qaInFull(at))){ qaPut(at,1,0,rest[0..n]); return; }
		qaUnder(x,at,rest[0..n]);
		return;
	}
	qaDo(at,x,c);
}
void hpXWhere(uint at,HC h,const(uint)[] more...){
	uint[24] room=void;
	auto c=hcAnd(h,more,room[]);
	if(c !is null) hpX(at,c);
}
// ---- Bad forgets ----
// As hqir checks them: where a qubit that goes is not 0 (or a condition that may not hold, holds), the probability of those
// rows adds to the error of the run, and more than 1e-8 of it in all is a bad forget; less is what the arithmetic leaves, and
// those rows go. The half of a garbage pair that uncomputes checks nothing (`hqChecking`), but its rows go all the same. (All
// this is a step of the list, see `qaNone`. So a bad forget can be found later than it happens. Before something else is told,
// as what a program prints, or another failure, the list is done: see `hpSure`.)
__gshared bool hqChecking=true;
void hpSure(){ if(qaChecks||qaEnds) qaQueueOut(); }
// One value has a qubit no more. Where the condition holds, it has to be 0.
void hpGo(uint id,HC h){
	if(qaStateless){
		if(hpLent(id)) hpReturn(id); else if(hpHolds(id)>1) hpHolds(id)--; else hpAway(hpEnds(id));
		return;
	}
	if(hpHolds(id)>1||hpLent(id)){
		uint[24] room=void;
		immutable uint[1] self=[id];
		if(auto c=hcAnd(h,self[],room[])) qaNone(c,hqChecking);
		if(hpLent(id)) hpReturn(id); else hpHolds(id)--;
		return;
	}
	immutable at=hpEnds(id);
	if(hcNever(h)){ hpClear(at); return; }
	if(qaHas[at]==2) qaPendOut(at);
	immutable known=hpZero(at);
	if(!known){ (hqChecking?qaMust:qaMay)[at>>6]|=1UL<<(at&63); qaEnds=true; if(hqChecking&&qaEndWhere.length) qaEndWhere[at]=hqNode(); }
	hpAway(at);
	if(!known&&qaDirect) qaQueueOut();
}
void hqGo(HQ q,HC h){
	if(q.err||h&&h.err){ hqDropAll(q,h); return; }
	if(q.form==HQForm.known){
		// (All of it has to be 0.)
		bool zero=!q.w;
		if(q.x !is null){ auto b=q.bits; for(size_t at=0;zero&&at<b.t.n;at+=64) zero=!hbAt(b,at,b.t.n-at<64?b.t.n-at:64); hbLeave(q.x); }
		if(!zero) hqNever(h);
		return;
	}
	if(q.form==HQForm.tree){ foreach_reverse(ref p;hqOpen(q)) hqGo(p,h); return; }
	foreach_reverse(id;q.q){
		if(hpIsAlways(id)){ if(id==hpYes) hqNever(h); }
		else hpGo(id,h);
	}
}
HQ hqUnit(){ return HQ(hbSmall(HT.unit,0)); }
// One that is a copy of others (`dup` turned around): what it is, is what they are.
void hqUndup(const(uint)[] src,const(uint)[] q,HC h){
	if(src.length!=q.length) slqFail("mismatching quantum type");
	foreach_reverse(j,s;src){
		immutable id=q[j];
		if(hpIsAlways(id)){
			// (Known: the other has to be the same.)
			uint[24] room=void;
			immutable uint[1] other=[id==hpYes?s|qaZero:s];
			if(s!=id) if(auto c=hcAnd(h,other[],room[])) hqNone(c);
			continue;
		}
		if(hpAt(id)==hpAt(s)){
			// (It is a copy of the other, or the other way round: then that one has the place now.)
			if(hpLent(id)){ hpReturn(id); continue; }
			if(hpLent(s)&&hpHolds(id)==1){
				auto c=&hpCopies[s^hpCopy];
				hpUnlink(s^hpCopy);
				c.own=true; c.where=null;
				if(id&hpCopy) hpCopyGoes(id^hpCopy);
				continue;
			}
		}
		if(hpLent(id)){
			// (They have to be the same.)
			uint[24] room=void;
			foreach(k;0..2){
				immutable uint[2] differ=[k?id|qaZero:id,k?s:s|qaZero];
				if(auto c=hcAnd(h,differ[],room[])) hqNone(c);
			}
			hpReturn(id);
			continue;
		}
		hpXWhere(hpOwn(id),h,s);
		hpGo(id,h);
	}
}
// No row is where conditions hold, which can be none.
void hqNone(const(uint)[] c){
	if(!c.length){ hpSure(); if(hqChecking) slqFail("bad forget"); return; }
	qaNone(c,hqChecking);
}
// `X` where an operation of two others gives 1.
void hpOf(string op)(uint at,uint a,uint b,HC h){
	static if(op=="!p") hpXWhere(at,h,a|qaZero);
	else{
		static assert(op=="p!=q"||op=="p==q");
		if(a!=b){ hpXWhere(at,h,a); hpXWhere(at,h,b); }
		static if(op=="p==q") hpXWhere(at,h);
	}
}
// The qubit of an operation of two others, turned around.
void hqUnlift(string op)(HQ a,HQ b,HQ q,HC h){
	if(a.err||b.err||q.err||h&&h.err){ hqDropAll(q,h); return; }
	if(q.t.n!=1) slqFail("mismatching quantum type");
	auto to=hqReal(q,h);
	hpOf!op(hpOwn(to[0]),hqOne(a),hqOne(b),h);
	hpGo(to[0],h);
}
HQ hqGate(HQ q,const double[8] m,HC h){
	if(q.err) return q;
	if(q.t.n!=1) slqFail("Expected a qubit");
	if(hcNever(h)) return q;
	immutable QaM g=m;
	auto r=HQ(q.t,hqReal(q,h),false,q.lent);
	immutable at=hpOwn(r.q[0]);
	uint[24] room=void;
	auto c=hcAnd(h,null,room[]);
	if(c is null) return r;
	if(m==qX) hpX(at,c); else qaDo(at,g,c);
	return r;
}
void hqPhase(double a,HC h){
	uint[24] room=void;
	auto c=hcAnd(h,null,room[]);
	if(c is null) return;
	immutable f=qaCis(a);
	if(!c.length){ qScale[0]=qTimes(qScale[0],Amp(f.re,f.im)); qScale[1]=qTimes(qScale[1],Amp(f.re,f.im)); return; }
	// (On one of the qubits, under the others.)
	immutable u=c[$-1];
	immutable QaM m=u&qaZero?[f.re,f.im, 0,0, 0,0, 1,0]:[1,0, 0,0, 0,0, f.re,f.im];
	qaDo(u&~qaZero,m,c[0..$-1]);
}
void hpMeasure(HQ given,scope void delegate(size_t,bool) to){
	if(hqFollowing&&qaStateless){
		// (What a circuit measured, see `hqFollow`.)
		hqTold=false;
		auto bits=given.form==HQForm.known?hbBools(given.bits):null;
		auto q=bits is null?hqTake(given):null;
		foreach(k;0..given.t.n){
			if(bits !is null||hpIsAlways(q[k])){ to(k,hqKnownOne(bits !is null?bits[k]:q[k]==hpYes)); continue; }
			hqTold=true;
			to(k,hqOutcome());
			immutable id=q[k];
			if(hpLent(id)) hpReturn(id); else if(hpHolds(id)>1) hpHolds(id)--; else hpAway(hpEnds(id));
		}
		if(given.form==HQForm.known&&given.x !is null) hbLeave(given.x);
		return;
	}
	if(given.form==HQForm.known){ foreach(k,b;hbBools(given.bits)) to(k,b); if(given.x !is null) hbLeave(given.x); return; }
	auto q=hqTake(given);
	hpSure();
	// (Each place once.)
	uint[] places;
	auto which=new size_t[q.length];
	foreach(k,id;q){
		if(hpIsAlways(id)) continue;
		immutable at=hpAt(id);
		size_t j=0;
		if(hpFirst[at]) while(j<places.length&&places[j]!=at) j++; else j=places.length;
		if(j==places.length){ places~=at; qaReal(at>>6); }
		which[k]=j;
	}
	auto r=new bool[places.length];
	if(hqFollowing){ hqTold=false; foreach(k;0..places.length) qaMeasureNow(places[k..k+1],(size_t,bool v){ r[k]=v; }); }
	else qaMeasureNow(places,(size_t k,bool v){ r[k]=v; });
	foreach(k,id;q){
		if(hpIsAlways(id)){ to(k,id==hpYes); continue; }
		immutable one=r[which[k]];
		if(hpLent(id)) hpReturn(id);
		else if(hpHolds(id)>1) hpHolds(id)--;
		else{
			immutable at=hpEnds(id);
			if(one) qaNot[at>>6]^=1UL<<(at&63);
			hpAway(at);
		}
		to(k,one);
	}
}
HV hqMeasureQubit(HQ q){
	if(q.t.n!=1) slqFail("Expected a qubit");
	HV r;
	hpMeasure(q,(size_t k,bool v){ r=hvBool(v); r.told=hqTold; });
	return r;
}
HV hqMeasureBits(HQ q){
	auto r=new HV[q.t.n];
	hpMeasure(q,(size_t k,bool v){ r[k]=hvBool(v); r[k].told=hqTold; hqTold=false; });
	return hvBox(hqBitvec,r);
}
// New qubits that are what others are, where the condition holds.
uint[] hqCopies(const(uint)[] src,HC h){
	auto r=hpArray(src.length);
	auto where=hcKept(h);
	foreach(j,s;src) r[j]=hpIsAlways(s)?s:hpCopyOf(s,where,hcNever(h));
	return r;
}
HQ hqDup(HQ src,HC h){
	if(src.err) return HQ(src.t,null,true);
	return hqCopy(src,0,src.t,h);
}
// A qubit of an operation of two others, where the condition holds, and 0 elsewhere.
HQ hqLifted(string op)(HQ a,HQ b,HC h){
	if(a.err||b.err) return HQ(HT.qubit,null,true);
	immutable at=hpNew();
	hpOf!op(at,hqOne(a),hqOne(b),h);
	return HQ(HT.qubit,hpOne(at),false);
}
HQ hqPack(HV[] types,HQ[] items){
	if(types.length!=items.length) slqFail("pack: wrong number of items");
	HT[16] room=void;
	auto ts=types.length<=16?room[0..types.length]:new HT[types.length];
	bool err=false;
	foreach(j,t;types){ ts[j]=hvT(t); if(!items[j].err&&!items[j].t.eq(ts[j])) slqFail("mismatching quantum type"); err|=items[j].err; }
	auto t=HT.tuple(ts);
	return err?HQ(t,null,true):hqOf(t,items);
}
HQ[] hqUnpack(HV[] types,HQ v){
	HT[16] room=void;
	auto ts=types.length<=16?room[0..types.length]:new HT[types.length];
	foreach(j,t;types) ts[j]=hvT(t);
	if(!v.err&&!HT.tuple(ts).eq(v.t)) slqFail("mismatching quantum type");
	auto r=hqGives(ts.length);
	if(v.err) foreach(j,t;ts) r[j]=HQ(t,null,true);
	else hqApart(v,ts,r);
	return r;
}
// The type of the items of two types, one after the other.
HT hqCatType(HT a,size_t n,HT b,size_t m){
	if(!m&&b.k==HT.K.unit&&a.k==HT.K.vector&&n==a.length) return a;
	if(!n&&a.k==HT.K.unit&&b.k==HT.K.vector&&m==b.length) return b;
	if(a.k==HT.K.vector&&b.k==HT.K.vector&&n==a.length&&m==b.length&&a.item.eq(b.item)) return HT.vector(n+m,a.item);
	return HT.tuple(a.itemTypes(n)~b.itemTypes(m));
}
HQ hqCatQ(HV n0,HV t0,HV n1,HV t1,HQ a,HQ b){
	auto t=hqCatType(hvT(t0),hvN(n0,"negative length"),hvT(t1),hvN(n1,"negative length"));
	if(!a.err&&!a.t.eq(hvT(t0))||!b.err&&!b.t.eq(hvT(t1))) slqFail("mismatching quantum type");
	if(a.err||b.err) return HQ(t,null,true);
	return hqJoin(t,a,b);
}
HQ[] hqUncat(HV n0,HV t0,HV n1,HV t1,HQ v){
	auto ta=hvT(t0), tb=hvT(t1);
	auto t=hqCatType(ta,hvN(n0,"negative length"),tb,hvN(n1,"negative length"));
	auto r=hqGives(2);
	if(v.err){ r[0]=HQ(ta,null,true); r[1]=HQ(tb,null,true); return r; }
	if(!t.eq(v.t)) slqFail("mismatching quantum type");
	HQ a, b;
	hqCut(v,ta,tb,a,b);
	r[0]=a; r[1]=b;
	return r;
}
HB hbOfBitvec(HT t,HV v){
	immutable n=t.n;
	if(!n&&v.k==HK.null_) return hbSmall(t,0);
	auto items=hvItems(v,hqBitvec,n);
	auto w=hbRoom(n);
	if(items.ptr !is hvMany!(HK.bool_)(n).ptr) foreach(j,x;items) if(hvB(x)) w[j>>6]|=1UL<<(j&63);
	return hbOfWords(t,w);
}
bool[] hqBitsOf(HV v,size_t n){
	auto items=v.k==HK.null_&&n==0?null:hvItems(v,hqBitvec,n);
	auto r=new bool[n];
	foreach(j,x;items) r[j]=hvB(x);
	return r;
}
HT hqUintType(size_t n){ return HT.vector(n,HT.qubit); }
// The number that words are, the lowest first.
Z hqWordsZ(const(ulong)[] w){
	import std.bigint : BigInt;
	import std.range : retro;
	return Z(BigInt(false,w.retro));
}
// The low bits of a number, as two's complement has them. (Not by shifts of
// a BigInt, whose `>>` rounds a negative number towards 0.)
bool[] hqUintBits(size_t n,Z v){
	auto r=new bool[n];
	if(v.small){
		immutable x=v.val;
		foreach(j;0..n) r[j]=j<63?((x>>j)&1)!=0:x<0;
		return r;
	}
	auto w=hqUintWords(n,v);
	foreach(j;0..n) r[j]=(w[j>>6]>>(j&63)&1)!=0;
	return r;
}
ulong[] hqUintWords(size_t n,Z v){
	auto r=new ulong[(n+63)>>6];
	if(v.small){ r[]=v.val<0?ulong.max:0; if(n) r[0]=cast(ulong)v.val; }
	else{
		auto b=v.big;
		foreach(k;0..r.length<b.ulongLength?r.length:b.ulongLength) r[k]=b.getDigit!ulong(k);
		if(b<0){ bool over=true; foreach(ref x;r){ x=~x+over; over&=x==0; } }
	}
	if(n&63) r[$-1]&=(1UL<<(n&63))-1;
	return r;
}
// ---- Words of qubits ----
// A sum of two words of qubits, or of one and a constant, or how two compare, for each row, as a step of the list.
// Where the bits of a word are in the rows: some that follow one another there, up or down.
struct HpRun{ uint w, shift, len, to; bool down; }
HpRun[] hpRuns(const(uint)[] places){
	HpRun[64] r=void; // (at most as many as there are places)
	size_t m=0, j=0;
	while(j<places.length){
		if(places[j]==uint.max){ j++; continue; } // (a bit that is known)
		immutable w=places[j]>>6;
		size_t k=j+1;
		bool down=false;
		if(k<places.length&&places[k]>>6==w&&(places[k]==places[j]+1||places[k]+1==places[j])){
			down=places[k]+1==places[j];
			while(k<places.length&&places[k]>>6==w&&(down?places[k]+1==places[k-1]:places[k]==places[k-1]+1)) k++;
		}
		r[m++]=HpRun(w,(down?places[k-1]:places[j])&63,cast(uint)(k-j),cast(uint)j,down);
		j=k;
	}
	return r[0..m].dup;
}
pragma(inline,true) ulong hpMask(uint len){ return len>=64?ulong.max:(1UL<<len)-1; }
void hpGather(const(HpRun)[] runs,ulong other,ref const QaRoom words,ulong* x,size_t n){
	import core.bitop : bitswap;
	foreach(i;0..n) x[i]=other;
	foreach(ref r;runs){
		auto t=words[r.w];
		immutable shift=r.shift, to=r.to;
		immutable mask=hpMask(r.len);
		if(r.down){ immutable back=64-r.len; foreach(i;0..n) x[i]^=(bitswap((t[i]>>shift)&mask)>>back)<<to; }
		else foreach(i;0..n) x[i]^=((t[i]>>shift)&mask)<<to;
	}
}
// The bits that are 1 in `d` change.
void hpScatter(const(HpRun)[] runs,const(ulong)* d,ref const QaRoom words,size_t n){
	import core.bitop : bitswap;
	foreach(ref r;runs){
		auto t=words[r.w];
		immutable shift=r.shift, to=r.to;
		immutable mask=hpMask(r.len);
		if(r.down){ immutable back=64-r.len; foreach(i;0..n) t[i]^=(bitswap((d[i]>>to)&mask)>>back)<<shift; }
		else foreach(i;0..n) t[i]^=((d[i]>>to)&mask)<<shift;
	}
}
// What an operand is, bit by bit, under the conditions of a step (see `qaMeans`): the places, and what they are the other way
// round of, 64 bits each. One that the step changes (`own`) is what it is.
uint[] hpMeans(const(uint)[] places,ref const QaWait x,bool own,ref ulong[] other){
	auto r=hpArray(places.length);
	other=new ulong[hqWords(places.length)];
	foreach(j,at;places){
		auto m=own?QaMeans(at,qaOther(at)):qaMeans(at,x);
		r[j]=m.at;
		if(m.other) other[j>>6]|=1UL<<(j&63);
	}
	return r;
}
QaCond[] hpBits(const(uint)[] places,const(uint)[] more=null){
	QaCond[32] room=void;
	QaCond[] r=room[];
	size_t n=0;
	foreach(l;0..2) next: foreach(at;l?more:places){
		if(at==uint.max) continue;
		foreach(ref x;r[0..n]) if(x.w==at>>6){ x.mask|=1UL<<(at&63); continue next; }
		if(n==r.length) r=r~new QaCond[n];
		r[n++]=QaCond(at>>6,1UL<<(at&63),0);
	}
	return r[0..n].dup;
}
enum HpOp: ubyte{ add, sub, lt, eq }
final class HpArith: QaWide{
	HpOp op;
	size_t n;
	const(uint)[] a, b; // (no `b`: a constant)
	uint to;            // the qubit of a comparison, which it changes where it holds
	HpRun[][] ra, rb;   // for each 64 bits
	ulong[] oa, ob;
	this(HpOp op,const(uint)[] a,const(uint)[] b,ulong[] k,uint to,ref const QaWait x){
		this.op=op; n=a.length; this.to=to;
		this.a=hpMeans(a,x,op<=HpOp.sub,oa);
		writes=op<=HpOp.sub?hpBits(this.a):hpBits((&to)[0..1]);
		if(b.length){
			auto what=hpMeans(b,x,false,ob);
			// (A copy of a bit that this changes is not that bit: they are apart from here on.)
			if(op<=HpOp.sub) foreach(j,ref at;what) if(at!=uint.max) foreach(ref w;writes) if(w.w==at>>6&&(w.mask>>(at&63)&1)){
				at=b[j];
				immutable one=1UL<<(j&63);
				if(qaOther(at)) ob[j>>6]|=one; else ob[j>>6]&=~one;
				break;
			}
			this.b=what;
		}else ob=k;
		immutable limbs=hqWords(n);
		auto runs=new HpRun[][2*limbs];
		ra=runs[0..limbs]; rb=runs[limbs..$];
		foreach(l;0..limbs){
			immutable lo=64*l, hi=n<lo+64?n:lo+64;
			ra[l]=hpRuns(this.a[lo..hi]);
			if(b.length) rb[l]=hpRuns(this.b[lo..hi]);
		}
		reads=hpBits(this.a,this.b);
	}
	override const(uint)[] changed()const{ return op<=HpOp.sub?a:(&to)[0..1]; }
	// (A sum that was, and the difference that takes it back; a comparison twice.)
	override bool inverse(const QaWide other)const{
		auto o=cast(const HpArith)other;
		return o !is null&&(op<=HpOp.sub?o.op==(op==HpOp.add?HpOp.sub:HpOp.add):o.op==op&&o.to==to)&&o.a==a&&o.oa==oa;
	}
	override bool undoes(const QaWide other)const{
		auto o=cast(const HpArith)other;
		return o !is null&&inverse(o)&&o.b==b&&o.ob==ob;
	}
	override bool flips()const{ return op>HpOp.sub; }
	override ulong told(const(ulong)[] numbers)const{
		ulong h=op<=HpOp.sub?1:op;
		void word(const(uint)[] a,const(ulong)[] other){
			foreach(j;0..n){
				immutable at=j<a.length?a[j]:uint.max;
				h=qaMix(h+((at==uint.max?0:numbers[at])^((other[j>>6]>>(j&63)&1)?qaTrue:0)));
			}
		}
		if(op>HpOp.sub) word(a,oa);
		word(b,ob);
		return h;
	}
	override void rows(ref const QaRoom words,size_t m,const(ulong)* on){
		align(64) ulong[qMost] x=void, y=void, c=void;
		immutable last=hpMask(cast(uint)((n-1)%64+1)), one=1UL<<(to&63);
		// (`c`: what goes over into the next 64 bits; of a comparison, what holds so far.)
		if(ra.length>1||op>=HpOp.lt) c[0..m]=op==HpOp.eq;
		foreach(l;0..ra.length){
			immutable all=l+1==ra.length?last:ulong.max;
			hpGather(ra[l],oa[l],words,x.ptr,m);
			hpGather(rb[l],ob[l],words,y.ptr,m);
			final switch(op){
				case HpOp.add:
					if(ra.length==1){ foreach(i;0..m) x[i]=(((x[i]+y[i])&all)^x[i])&on[i]; }
					else foreach(i;0..m){ immutable s=x[i]+y[i], t=s+c[i]; c[i]=(s<x[i])|(t<s); x[i]=((t&all)^x[i])&on[i]; }
					hpScatter(ra[l],x.ptr,words,m);
					break;
				case HpOp.sub:
					if(ra.length==1){ foreach(i;0..m) x[i]=(((x[i]-y[i])&all)^x[i])&on[i]; }
					else foreach(i;0..m){ immutable s=x[i]-y[i], t=s-c[i]; c[i]=(x[i]<y[i])|(s<c[i]); x[i]=((t&all)^x[i])&on[i]; }
					hpScatter(ra[l],x.ptr,words,m);
					break;
				case HpOp.lt: foreach(i;0..m){ immutable s=x[i]-y[i]; c[i]=(x[i]<y[i])|(s<c[i]); } break;
				case HpOp.eq: foreach(i;0..m) c[i]&=x[i]==y[i]; break;
			}
		}
		if(op>=HpOp.lt){ auto t=words[to>>6]; foreach(i;0..m) t[i]^=(c[i]?one:0)&on[i]; }
	}
	uint[] pa, pb; uint pt; // (the planes of the bits, twice their number, plus 1 where they are the other way round; 0 and 1: 0 and 1)
	override void turned(const(uint)[] place){
		uint[] planes(const(uint)[] a,const(ulong)[] other){
			auto r=hpArray(n);
			foreach(j,ref x;r){
				immutable no=cast(uint)(other[j>>6]>>(j&63)&1), at=j<a.length?a[j]:uint.max;
				x=(at==uint.max?0:2*(place[at>>6]*64+(at&63))+2)|no;
			}
			return r;
		}
		pa=planes(a,oa); pb=planes(b,ob);
		pt=place[to>>6]*64+(to&63);
	}
	void done(P)(P* p,P on){
		immutable P[2] turn=[P(0UL),P(ulong.max)];
		pragma(inline,true) P bit(uint u){ return u<2?turn[u]:p[(u>>1)-1]^turn[u&1]; }
		if(op==HpOp.eq){
			P e=on;
			foreach(j;0..n) e=e&~(bit(pa[j])^bit(pb[j]));
			p[pt]=p[pt]^e;
			return;
		}
		// (What goes over from bit to bit.)
		P c=P(0UL);
		foreach(j;0..n){
			immutable P x=bit(pa[j]), y=bit(pb[j]), d=x^y;
			immutable P over=op==HpOp.add?(x&y)|(d&c):(~x&y)|(~d&c);
			if(op<=HpOp.sub){ auto to=&p[(pa[j]>>1)-1]; *to=*to^((y^c)&on); }
			c=over;
		}
		if(op==HpOp.lt) p[pt]=p[pt]^(c&on);
	}
	override void planes(QaPlane* p,QaPlane on){ done(p,on); }
	override void planes(ulong* p,ulong on){ done(p,on); }
}
// Any function of the bits of some qubits, that changes others where it gives 1: row by row.
final class HpAny: QaWide{
	string what; // which, as text: the same function on the same qubits again takes it back
	const(uint)[] from, to;
	bool[] of, ot;
	void delegate(scope const(bool)[] bits,scope bool[] flips) f;
	this(string what,const(uint)[] from,const(uint)[] to,void delegate(scope const(bool)[],scope bool[]) f){
		this.what=what; this.from=from.dup; this.to=to.dup; this.f=f;
		foreach(at;from) of~=qaOther(at);
		foreach(at;to) ot~=qaOther(at);
		reads=hpBits(from); writes=hpBits(to);
	}
	override const(uint)[] changed()const{ return to; }
	override bool flips()const{ return true; }
	override ulong told(const(ulong)[] numbers)const{
		ulong h=hashOf(what);
		foreach(j,at;from) h=qaMix(h+(numbers[at]^(of[j]?qaTrue:0)));
		return h;
	}
	// (Only if what it changes is not what it asks for.)
	override bool undoes(const QaWide other)const{
		auto o=cast(const HpAny)other;
		if(o is null||o.what!=what||o.from!=from||o.to!=to||o.of!=of) return false;
		foreach(ref w;writes) foreach(ref r;reads) if(r.w==w.w&&(r.mask&w.mask)) return false;
		return true;
	}
	override void rows(ref const QaRoom words,size_t m,const(ulong)* on){
		auto bits=new bool[from.length], flips=new bool[to.length];
		foreach(i;0..m){
			if(!on[i]) continue;
			foreach(j,at;from) bits[j]=((words[at>>6][i]>>(at&63)&1)!=0)!=of[j];
			flips[]=false;
			f(bits,flips);
			foreach(j,at;to) if(flips[j]) words[at>>6][i]^=1UL<<(at&63);
		}
	}
	uint[] pf, pt;
	override void turned(const(uint)[] place){
		pf=new uint[from.length]; foreach(j,at;from) pf[j]=place[at>>6]*64+(at&63);
		pt=new uint[to.length]; foreach(j,at;to) pt[j]=place[at>>6]*64+(at&63);
	}
	void done(P)(P* p,P on){
		enum size_t groups=P.sizeof/8;
		auto bits=new bool[from.length], flips=new bool[to.length];
		auto w=cast(ulong*)p, o=cast(const(ulong)*)&on;
		foreach(g;0..groups) for(ulong left=o[g];left;left&=left-1){
			import core.bitop : bsf;
			immutable i=bsf(left);
			foreach(j,k;pf) bits[j]=((w[k*groups+g]>>i&1)!=0)!=of[j];
			flips[]=false;
			f(bits,flips);
			foreach(j,k;pt) if(flips[j]) w[k*groups+g]^=1UL<<i;
		}
	}
	override void planes(QaPlane* p,QaPlane on){ done(p,on); }
	override void planes(ulong* p,ulong on){ done(p,on); }
}
// A look into an array at an index that is not the same in all rows: each row looks for itself, and what it finds changes the
// qubits `to`. The bits of the components are in a table, or somewhere in the rows.
class HpLook: QaWide{
	const(uint)[] from, to; // the places of the index, the lowest bit first, and of what changes (`uint.max`: nothing there)
	ulong turned_;          // what the index is, where the rows have 0
	const(ulong)[] which;   // the components that are here, in order (none: all of them, from 0 on),
	const(ulong)[] table;   // `limbs` words of bits for each,
	const(uint)[] cells;    // and, if any of them are in the rows, where: a place for each bit, or `uint.max`
	size_t limbs;
	ulong number;           // of what is in the table, and which it is
	HpRun[] rf;
	HpRun[][] rt, rc;       // for each 64 bits; and for each 64 of each component
	uint[] many;            // the places that change
	this(const(uint)[] from,ulong turned_,const(uint)[] to,const(ulong)[] which,const(ulong)[] table,const(uint)[] cells){
		this.from=from; this.turned_=turned_; this.to=to; this.which=which; this.table=table; this.cells=cells;
		limbs=hqWords(to.length);
		rf=hpRuns(from);
		HpRun[][] cut(const(uint)[] places){
			auto r=new HpRun[][limbs*(places.length/to.length)];
			foreach(l,ref x;r){
				immutable e=l/limbs*to.length, lo=e+l%limbs*64, hi=lo+64<e+to.length?lo+64:e+to.length;
				x=hpRuns(places[lo..hi]);
			}
			return r;
		}
		rt=cut(to);
		if(cells.length) rc=cut(cells);
		number=hashOf(table,hashOf(which));
		reads=hpBits(from,cells); writes=hpBits(to);
		foreach(at;to) if(at!=uint.max) many~=at;
	}
	override const(uint)[] changed()const{ return many; }
	override bool flips()const{ return true; }
	override ulong told(const(ulong)[] numbers)const{
		ulong h=number;
		foreach(j,at;from) h=qaMix(h+(at==uint.max?0:numbers[at])+j);
		foreach(at;cells) h=qaMix(h+(at==uint.max?0:numbers[at]));
		return qaMix(h^turned_);
	}
	bool alike(const HpLook o)const{ return o.number==number&&o.turned_==turned_&&o.from==from&&o.to==to&&o.cells==cells&&o.which==which&&o.table==table; }
	// (Only if what it changes is not what it asks for.)
	override bool undoes(const QaWide other)const{
		auto o=cast(const HpLook)other;
		if(o is null||cast(const HpTrade)other||!alike(o)) return false;
		foreach(ref w;writes) foreach(ref r;reads) if(r.w==w.w&&(r.mask&w.mask)) return false;
		return true;
	}
	pragma(inline,true) final size_t find(ulong x)const{
		if(!which.length) return cast(size_t)x;
		size_t lo=0, n=which.length;
		while(n>1){ immutable h=n/2; if(which[lo+h]<=x) lo+=h; n-=h; }
		return lo;
	}
	// The component of each row, by its number here. (0 for a row that is not `on`.)
	final void finds(ref const QaRoom words,size_t m,const(ulong)* on,ulong* x){
		hpGather(rf,turned_,words,x,m);
		if(which.length) foreach(i;0..m) x[i]=on[i]?find(x[i]):0;
		else foreach(i;0..m) x[i]&=on[i];
	}
	// 64 bits of it.
	final void bits(ref const QaRoom words,size_t m,const(ulong)* on,const(ulong)* x,size_t l,ulong* y){
		import core.bitop : bitswap;
		foreach(i;0..m) y[i]=table[cast(size_t)x[i]*limbs+l]&on[i];
		if(cells.length) foreach(i;0..m) if(on[i]) foreach(ref r;rc[cast(size_t)x[i]*limbs+l]){
			immutable v=(words[r.w][i]>>r.shift)&hpMask(r.len);
			y[i]^=(r.down?bitswap(v)>>(64-r.len):v)<<r.to;
		}
	}
	override void rows(ref const QaRoom words,size_t m,const(ulong)* on){
		align(64) ulong[qMost] x=void, y=void;
		finds(words,m,on,x.ptr);
		foreach(l;0..limbs) if(rt[l].length){ bits(words,m,on,x.ptr,l,y.ptr); hpScatter(rt[l],y.ptr,words,m); }
	}
	uint[] pf, pt, pc; // the planes of the qubits
	override void turned(const(uint)[] place){
		uint[] planes(const(uint)[] a){ auto r=hpArray(a.length); foreach(j,at;a) r[j]=at==uint.max?uint.max:place[at>>6]*64+(at&63); return r; }
		pf=planes(from); pt=planes(to); pc=planes(cells);
	}
	// (64 rows at a time: which component each has, from the planes of the index.)
	final void finds(size_t groups,size_t g,const(ulong)* w,ulong on,ref ulong[64] x)const{
		import core.bitop : bsf;
		x[]=turned_;
		foreach(j,k;pf) if(k!=uint.max){ immutable b=w[k*groups+g]; foreach(i,ref y;x) y^=(b>>i&1)<<j; }
		for(ulong left=on;left;left&=left-1){ immutable i=bsf(left); x[i]=find(x[i]); }
	}
	final bool has(size_t groups,size_t g,const(ulong)* w,size_t e,size_t j,size_t i)const{
		immutable k=pc.length?pc[e*pt.length+j]:uint.max, b=table[e*limbs+(j>>6)]>>(j&63)&1;
		return (b^(k==uint.max?0:w[k*groups+g]>>i&1))!=0;
	}
	void done(size_t groups,ulong* w,const(ulong)* o){
		import core.bitop : bsf;
		ulong[64] x=void;
		foreach(g;0..groups) if(o[g]){
			finds(groups,g,w,o[g],x);
			foreach(j,k;pt) if(k!=uint.max){
				ulong r=0;
				for(ulong left=o[g];left;left&=left-1){ immutable i=bsf(left); r|=cast(ulong)has(groups,g,w,cast(size_t)x[i],j,i)<<i; }
				w[k*groups+g]^=r;
			}
		}
	}
	override void planes(QaPlane* p,QaPlane on){ done(8,cast(ulong*)p,cast(const(ulong)*)&on); }
	override void planes(ulong* p,ulong on){ done(1,p,&on); }
}
// Another value and the component of the array at such an index change places. (All of the components are in the rows, but for bits
// that are the same in all of them and in the other value.)
final class HpTrade: HpLook{
	this(const(uint)[] from,ulong turned_,const(uint)[] other,const(ulong)[] which,const(ulong)[] table,const(uint)[] cells){
		super(from,turned_,other,which,table,cells);
		foreach(at;cells) if(at!=uint.max) many~=at;
		writes=hpBits(other,cells);
		reads=hpBits(from.dup~other,cells);
	}
	override bool flips()const{ return false; }
	override ulong told(const(ulong)[] numbers)const{
		ulong h=number;
		foreach(j,at;from) h=qaMix(h+(at==uint.max?0:numbers[at])+j);
		return qaMix(h^turned_^qaTrue);
	}
	override bool inverse(const QaWide other)const{ auto o=cast(const HpTrade)other; return o !is null&&alike(o); }
	override bool undoes(const QaWide other)const{ return inverse(other); }
	override void rows(ref const QaRoom words,size_t m,const(ulong)* on){
		import core.bitop : bitswap;
		align(64) ulong[qMost] x=void, y=void, z=void;
		finds(words,m,on,x.ptr);
		foreach(l;0..limbs) if(rt[l].length){
			// (What differs changes on both sides.)
			bits(words,m,on,x.ptr,l,y.ptr);
			hpGather(rt[l],0,words,z.ptr,m);
			ulong all=0;
			foreach(ref r;rt[l]) all|=hpMask(r.len)<<r.to;
			foreach(i;0..m) y[i]=(y[i]^z[i])&all&on[i];
			hpScatter(rt[l],y.ptr,words,m);
			foreach(i;0..m) if(y[i]) foreach(ref r;rc[cast(size_t)x[i]*limbs+l]){
				immutable d=(y[i]>>r.to)&hpMask(r.len);
				words[r.w][i]^=(r.down?bitswap(d)>>(64-r.len):d)<<r.shift;
			}
		}
	}
	override void done(size_t groups,ulong* w,const(ulong)* o){
		import core.bitop : bsf;
		ulong[64] x=void;
		foreach(g;0..groups) if(o[g]){
			finds(groups,g,w,o[g],x);
			foreach(j,k;pt) if(k!=uint.max) for(ulong left=o[g];left;left&=left-1){
				immutable i=bsf(left), e=cast(size_t)x[i];
				if(has(groups,g,w,e,j,i)!=((w[k*groups+g]>>i&1)!=0)){ w[k*groups+g]^=1UL<<i; w[pc[e*pt.length+j]*groups+g]^=1UL<<i; }
			}
		}
	}
}
// Numbers of more bits than a word has, as words, the least significant first.
pragma(inline,true) size_t hqWords(size_t n){ return (n+63)/64; }
void hqWAdd(ulong[] x,const(ulong)[] y,size_t n,bool sub){
	// (x - y is x + ~y + 1; what is beyond n bits goes.)
	ulong carry=sub;
	foreach(k;0..x.length){
		immutable yk=sub?~y[k]:y[k];
		immutable s1=x[k]+yk, s2=s1+carry;
		carry=(s1<x[k])|(s2<s1);
		x[k]=s2;
	}
	if(n%64) x[$-1]&=(1UL<<(n%64))-1;
}
int hqWCmp(const(ulong)[] x,const(ulong)[] y){
	foreach_reverse(k;0..x.length) if(x[k]!=y[k]) return x[k]<y[k]?-1:1;
	return 0;
}
ulong[] hqWOf(const(bool)[] bits){
	auto r=new ulong[hqWords(bits.length)];
	foreach(j,b;bits) if(b) r[j>>6]|=1UL<<(j&63);
	return r;
}
pragma(inline,true) bool hqWBit(const(ulong)[] x,size_t j){ return ((x[j>>6]>>(j&63))&1)!=0; }
// What a word of qubits is, if that is the same in all rows.
bool hpKnown(const(uint)[] places,bool[] v){
	foreach(j,at;places) if(!qaKnows(at,v[j])) return false;
	return true;
}
// `op` on words of qubits, where the condition holds: a sum in the first, or `X` on the qubit `to`.
void hpDo(HpOp op,const(uint)[] a_,const(uint)[] b_,bool[] k,uint to,HC h){
	if(hcNever(h)) return;
	immutable n=a_.length;
	auto a=hpArray(n), b=hpArray(b_.length); // (as places)
	if(op<=HpOp.sub) foreach(j,id;a_) hpOwn(id);
	foreach(j,id;a_) a[j]=hpAt(id);
	foreach(j,id;b_) b[j]=hpAt(id);
	bool[256] known=void;
	auto va=n<=128?known[0..n]:new bool[n], vb=!b.length?k:n<=128?known[128..128+n]:new bool[n];
	immutable ka=hpKnown(a,va), kb=!b.length||hpKnown(b,vb);
	if(ka&&kb){
		// (Known: `X` on what changes.)
		auto x=hqWOf(va), y=hqWOf(vb);
		if(op<=HpOp.sub){ hqWAdd(x,y,n,op==HpOp.sub); foreach(j,at;a) if(hqWBit(x,j)!=va[j]) hpXWhere(at,h); }
		else{ immutable d=hqWCmp(x,y); if(op==HpOp.lt?d<0:d==0) hpXWhere(to,h); }
		return;
	}
	if(kb) b=null;
	// (What waits for a qubit comes first, if it is more than a factor or the qubit is changed.)
	foreach(at;a) if(qaHas[at]==2||op<=HpOp.sub&&qaHas[at]) qaPendOut(at);
	foreach(at;b) if(qaHas[at]==2) qaPendOut(at);
	if(op>HpOp.sub&&qaHas[to]==2) qaPendOut(to);
	if(op>HpOp.sub&&qaHas[to]) qaPendOut(to);
	uint[24] room=void;
	auto c=hcAnd(h,null,room[]);
	if(c is null) return;
	auto w=b.length?null:hqWOf(vb);
	qaPutWide(c,(ref const QaWait x)=>cast(QaWide)new HpArith(op,a,b,w,to,x));
}
HQ hqAddConst(size_t n,Z v,HQ a,HC h,bool sub){
	if(a.err) return a;
	if(n!=a.t.n) slqFail("mismatching quantum type");
	if(!n) return a;
	auto r=HQ(a.t,hqReal(a,h),false,a.lent);
	hpDo(sub?HpOp.sub:HpOp.add,r.q,null,hqUintBits(n,v),0,h);
	return r;
}
HQ hqAddQ(size_t n,HQ b,HQ a,HC h,bool sub){
	if(a.err||b.err) return a;
	if(n!=a.t.n||n!=b.t.n) slqFail("mismatching quantum type");
	if(!n) return a;
	auto r=HQ(a.t,hqReal(a,h),false,a.lent);
	hpDo(sub?HpOp.sub:HpOp.add,r.q,hqSee(b),null,0,h);
	return r;
}
// A qubit that says how two words of qubits compare (`lt`: whether the first is less), where the condition holds.
HQ hqCompare(bool lt,size_t n,HQ a,const(uint)[] b,bool[] k,HC h){
	if(a.err) return HQ(HT.qubit,null,true);
	if(a.t.n<n) slqFail("mismatching quantum type");
	immutable at=hpNew();
	if(n) hpDo(lt?HpOp.lt:HpOp.eq,hqSee(a)[0..n],b.length?b[0..n]:null,k,at,h);
	else if(!lt) hpXWhere(at,h);
	return HQ(HT.qubit,hpOne(at),false);
}
// The qubit of a comparison, turned around: it is what the comparison says.
void hqUncompare(bool lt,size_t n,HQ a,const(uint)[] b,bool bErr,bool[] k,HQ q,HC h){
	if(a.err||bErr||q.err||h&&h.err){ hqDropAll(q,h); return; }
	if(a.t.n!=n||b.length&&b.length!=n||q.t.n!=1) slqFail("mismatching quantum type");
	auto r=hqReal(q,h);
	immutable to=hpOwn(r[0]);
	if(n) hpDo(lt?HpOp.lt:HpOp.eq,hqSee(a),b,k,to,h);
	else if(!lt) hpXWhere(to,h);
	hpGo(r[0],h);
}
// What an error asks for: that no row is where the condition holds.
void hqNever(HC h){
	if(h&&(h.err||h.never)) return;
	uint[24] room=void;
	auto c=hcAnd(h,null,room[]);
	if(c is null) return;
	if(!c.length){ hpSure(); if(hqChecking) slqFail("bad forget"); return; }
	qaNone(c,hqChecking);
}
// What a half of a value has at one qubit moves to a place that is 0 in the rows of that half: where a qubit is what `side`
// says, and the condition holds.
void hpMove(uint id,uint to,uint side,HC h){
	if(hpLent(id)){ hpXWhere(to,h,side,id); hpReturn(id); return; }
	if(hpHolds(id)>1){
		immutable from=hpOwn(id);
		hpXWhere(to,h,side,from); hpXWhere(from,h,side,to);
		hpHolds(id)--;
		return;
	}
	// (It is 0 in the other rows.)
	immutable from=hpEnds(id);
	if(!hpZero(from)){ hpXWhere(to,null,from); hpXWhere(from,null,side,to); }
	hpAway(from);
}
// The halves of a value, told apart by a qubit. Both have its places. Of a copy without one, each half has a copy of its own:
// so it is known in which rows each of them still is.
void hqSplit(HQ qc,HQ x,HC h,ref HQ a,ref HQ b){
	if(!qc.err&&qc.t.n!=1) slqFail("Expected a qubit");
	if(!x.lent||x.form==HQForm.known){ if(!x.err) hqHold(x); a=x; b=x; return; }
	HC h0=h, h1=h;
	bool v;
	if(!qc.err){
		if(hqSure(qc,v)){ if(v) h0=hcNone(); else h1=hcNone(); }
		else{ h0=hcWith(h,qc.q[0],false); h1=hcWith(h,qc.q[0],true); }
	}
	hqHalves(x,h0,h1,qc.err,a,b);
}
private void hqHalves(HQ x,HC h0,HC h1,bool err,ref HQ a,ref HQ b){
	if(x.form==HQForm.tree){
		auto ps=hqOpen(x);
		auto pa=new HQ[ps.length], pb=new HQ[ps.length];
		foreach(j,ref p;ps) hqHalves(p,h0,h1,err,pa[j],pb[j]);
		HQ of(HQ[] parts){
			auto N=new HqParts;
			N.parts=parts; N.ends=x.node.ends.dup;
			HQ r; r.t=x.t; r.node=N; r.form=HQForm.tree; r.lent=true;
			return r;
		}
		a=of(pa); b=of(pb);
		return;
	}
	if(!x.lent||x.form==HQForm.known){ hqHold(x); a=x; b=x; return; }
	auto w0=hcKept(h0), w1=hcKept(h1);
	a=HQ(x.t,hpKept(x.q),false,true); b=HQ(x.t,hpKept(x.q),false,true);
	foreach(j,id;x.q){
		if(!hpLent(id)){ hpHolds(id)++; continue; }
		a.q[j]=hpCopyOf(id,w0,err||hcNever(h0));
		b.q[j]=hpCopyOf(id,w1,err||hcNever(h1));
		hpReturn(id);
	}
}
// Two halves of a value, told apart by a qubit, as one again: where the
// qubit is 0, the first, where it is 1, the second.
HQ hqMerge(HQ qc,HQ a,HQ b,HC h){
	if(qc.err||h&&h.err){ hqDropAll(a,h); hqDropAll(b,h); return HQ(a.t,null,true); }
	if(qc.t.n!=1) slqFail("Expected a qubit");
	if(a.err&&b.err) return HQ(a.t,null,true);
	bool v;
	immutable sure=hqSure(qc,v);
	if(a.err||b.err){
		// The half that failed is where no row may be: the first where qc is 0, the second where it is 1.
		if(!sure) hqNever(hcWith(h,qc.q[0],b.err)); else if(v==b.err) hqNever(h);
		return a.err?b:a;
	}
	if(!a.t.eq(b.t)) slqFail("merge type mismatch: lhs "~a.t.toString()~" != rhs "~b.t.toString());
	if(sure){ hqGo(v?a:b,hcNone()); return v?b:a; }
	uint not=uint.max;
	return hqMergeParts(qc.q[0],a,b,h,not);
}
// (`not`: a place that is what the qubit is not, once there is one.)
private HQ hqMergeParts(uint qc,HQ a,HQ b,HC h,ref uint not){
	if(a.form==HQForm.tree&&b.form==HQForm.tree&&a.node is b.node){ a.node.refs--; return a; }
	if(a.form==HQForm.known&&b.form==HQForm.known){
		auto x=a.bits, y=b.bits;
		if(hbSame(x,y)){ hbDrop(y); return a; }
	}
	immutable n=a.t.n;
	if(a.form!=HQForm.tree&&b.form!=HQForm.tree&&n<=hqSmall){
		bool lent=a.lent||b.lent;
		auto r=hqMergeLists(qc,hqTake(a),hqTake(b),h,not,lent);
		return HQ(a.t,r,false,lent);
	}
	// Part by part.
	if(a.form==HQForm.known) a=hqPieces(a);
	if(b.form==HQForm.known) b=hqPieces(b);
	auto pa=a.form==HQForm.tree?hqOpen(a):[a], pb=b.form==HQForm.tree?hqOpen(b):[b];
	HQ[] got;
	size_t i=0, j=0;
	HQ x=pa[0], y=pb[0];
	for(;;){
		immutable nx=x.t.n, ny=y.t.n;
		if(nx==ny){
			got~=hqMergeParts(qc,x,y,h,not);
			if(++i>=pa.length) break;
			x=pa[i]; y=pb[++j];
		}else if(nx<ny){
			HQ y0, y1;
			hqCut(y,hqRoom(nx),hqRoom(ny-nx),y0,y1);
			got~=hqMergeParts(qc,x,y0,h,not);
			x=pa[++i]; y=y1;
		}else{
			HQ x0, x1;
			hqCut(x,hqRoom(ny),hqRoom(nx-ny),x0,x1);
			got~=hqMergeParts(qc,x0,y,h,not);
			x=x1; y=pb[++j];
		}
	}
	return hqOf(a.t,got);
}
private uint[] hqMergeLists(uint qc,uint[] a,uint[] b,HC h,ref uint not,ref bool lent){
	// A qubit that both halves have is the whole one's, and so is a copy of the same one. Where they have two, one of them moves
	// to the place of the other, if nothing else is there in other rows, or both to a new one.
	auto r=hpArray(a.length);
	foreach(j,x;a){
		immutable y=b[j];
		if(x==y){ r[j]=y; if(!hpIsAlways(x)) hpHolds(x)--; continue; }
		immutable fx=hpIsAlways(x), fy=hpIsAlways(y);
		if(fx&&fy){
			// (0 in one half and 1 in the other: what the qubit is, or what it is not.)
			lent=true;
			if(fy&&y==hpYes) r[j]=hpCopyOf(qc,hcKept(h),hcNever(h));
			else if(not!=uint.max) r[j]=hpCopyOf(not,hcKept(h),hcNever(h));
			else{ r[j]=not=hpNew(); hpXWhere(not,h,qc|qaZero); }
			continue;
		}
		if(fx||fy){
			immutable z=fx?y:x, one=(fx?x:y)==hpYes, there=fx?qc:qc|qaZero, here=there^qaZero;
			uint at=z;
			if(hpLent(z)||hpHolds(z)>1){ at=hpNew(); hpMove(z,at,there,h); }
			r[j]=at;
			if(one) hpXWhere(hpOwn(at),h,here);
			continue;
		}
		immutable lx=hpLent(x), ly=hpLent(y), ox=hpHolds(x)==1, oy=hpHolds(y)==1;
		if(lx&&ly&&ox&&hpAt(x)==hpAt(y)){ r[j]=x; auto c=&hpCopies[x^hpCopy]; c.where=hcKept(h); c.never=hcNever(h); hpReturn(y); }
		else if(!ly&&oy&&(lx||!ox||hpZero(hpAt(x)))){ r[j]=y; hpMove(x,hpOwn(y),qc|qaZero,h); }
		else if(!lx&&ox){ r[j]=x; hpMove(y,hpOwn(x),qc,h); }
		else{
			immutable at=hpNew();
			r[j]=at;
			hpMove(x,at,qc|qaZero,h); hpMove(y,at,qc,h);
		}
	}
	return r;
}
// A value goes without a word of what it was: no two rows may be the same then.
void hqForget(HQ q,HC h){
	if(q.form==HQForm.known){ if(q.x !is null) hbLeave(q.x); return; }
	foreach(at;0..qaQubits) if(qaHas[at]==2) qaPendOut(at);
	if(!hqDropAll(q,h)||q.err) return;
	qaQueueOut();
	qCheckDistinct();
}


// ---- Quantum values as bits ----
// Where a function runs on classical values for its qubits: for `call_as_classical`, as the print function does on each basis
// state of what `main` gives, and as a whole program does in which no gate makes a superposition. Up to 64 bits are a word.
// More are in an object that says how many values have it: a copy is the same object, and what changes a value that has one for
// itself changes it there. So an array is not copied for each component that is read or written, or put behind the others. A
// large one of which there has to be another with other components (each turn of a loop in a `lifted` function has one) is
// cut into pieces, and the two have those in common that are the same.
struct HB{
	HT t;
	ulong w;  // up to 64 bits, the first one lowest
	HbNode x; // more
}
final class HbNode{
	uint refs=1;
	size_t n, from; // how many bits, and which one of those in `bits` is the first (there is room around what has grown)
	ulong[] bits;
	HB[] parts;     // or values one after the other, as the arrays of a tuple,
	size_t[] ends;  // and where each ends
}
pragma(inline,true) ulong hbLow(size_t n){ return n>=64?ulong.max:(1UL<<n)-1; }
pragma(inline,true) ulong hbGet(const(ulong)[] b,size_t at,size_t n){
	if(!n) return 0;
	immutable k=at>>6, s=at&63;
	ulong r=b[k]>>s;
	if(s+n>64) r|=b[k+1]<<(64-s);
	return r&hbLow(n);
}
pragma(inline,true) void hbPut(ulong[] b,size_t at,size_t n,ulong v){
	if(!n) return;
	immutable k=at>>6, s=at&63, m=hbLow(n);
	b[k]=(b[k]&~(m<<s))|((v&m)<<s);
	if(s+n>64){ immutable h=64-s; b[k+1]=(b[k+1]&~(m>>h))|((v&m)>>h); }
}
void hbCopy(ulong[] to,size_t at,const(ulong)[] from,size_t a,size_t n){
	size_t i=(64-(at&63))&63;
	if(i>n) i=n;
	hbPut(to,at,i,hbGet(from,a,i));
	auto t=(at+i)>>6, f=(a+i)>>6;
	immutable s=(a+i)&63;
	if(!s){ immutable k=(n-i)>>6; to[t..t+k]=from[f..f+k]; i+=64*k; }
	else for(;i+64<=n;i+=64,t++,f++) to[t]=from[f]>>s|from[f+1]<<(64-s);
	hbPut(to,at+i,n-i,hbGet(from,a+i,n-i));
}
ulong[] hbRoom(size_t bits){ return new ulong[(bits+63)>>6]; }
// (For what is written at once.)
ulong[] hbRawRoom(size_t bits){
	import core.memory : GC;
	immutable n=(bits+63)>>6;
	return (cast(ulong*)GC.malloc(8*n,GC.BlkAttr.NO_SCAN))[0..n];
}
// The part that has a bit.
size_t hbPartOf(const HbNode x,size_t at){
	// (Most have parts of one length.)
	immutable k=at/x.ends[0];
	if(k<x.ends.length&&x.ends[k]>at&&(!k||x.ends[k-1]<=at)) return k;
	size_t lo=0, hi=x.ends.length-1;
	while(lo<hi){ immutable m=(lo+hi)/2; if(x.ends[m]>at) hi=m; else lo=m+1; }
	return lo;
}
// Up to 64 bits of a value, from one on.
ulong hbAt(ref const HB v,size_t at,size_t n){
	if(!n) return 0;
	if(v.x is null) return v.w>>at&hbLow(n);
	if(!v.x.parts.length) return hbGet(v.x.bits,v.x.from+at,n);
	ulong r=0;
	size_t got=0;
	for(size_t p=hbPartOf(v.x,at);got<n;p++){
		immutable left=v.x.ends[p]-at-got, k=left<n-got?left:n-got;
		r|=hbAt(v.x.parts[p],at+got-(p?v.x.ends[p-1]:0),k)<<got;
		got+=k;
	}
	return r;
}
void hbInto(ref const HB v,size_t at,size_t n,ulong[] to,size_t where){
	if(!n) return;
	if(v.x is null){ hbPut(to,where,n,v.w>>at); return; }
	if(!v.x.parts.length){ hbCopy(to,where,v.x.bits,v.x.from+at,n); return; }
	size_t got=0;
	for(size_t p=hbPartOf(v.x,at);got<n;p++){
		immutable left=v.x.ends[p]-at-got, k=left<n-got?left:n-got;
		hbInto(v.x.parts[p],at+got-(p?v.x.ends[p-1]:0),k,to,where+got);
		got+=k;
	}
}
// One more value has what this one has, or one less.
pragma(inline,true) void hbShare(ref HB v){ if(v.x !is null) v.x.refs++; }
pragma(inline,true) void hbDrop(ref HB v){ if(v.x !is null) hbLeave(v.x); }
void hbLeave(HbNode x){ if(!--x.refs) foreach(ref p;x.parts) hbDrop(p); }
HB hbNode(HT t,HbNode x){ HB r; r.t=t; r.x=x; return r; }
HB hbSmall(HT t,ulong w){ HB r; r.t=t; r.w=w; return r; }
// What a value has from a bit on, as a value of a type. (The value stays.)
HB hbPart(ref const HB v_,size_t at,HT t){
	auto v=cast(HB*)&v_;
	immutable n=t.n;
	if(n<=64) return hbSmall(t,hbAt(*v,at,n));
	auto x=v.x;
	if(n==x.n){ x.refs++; return hbNode(t,x); }
	if(x.parts.length){
		immutable p=hbPartOf(x,at), b=p?x.ends[p-1]:0;
		if(at+n<=x.ends[p]) return hbPart(x.parts[p],at-b,t);
		if(b==at){
			size_t q=p;
			while(x.ends[q]<at+n) q++;
			if(x.ends[q]==at+n){
				auto parts=x.parts[p..q+1].dup;
				foreach(ref y;parts) hbShare(y);
				return hbNode(t,hbParts(parts));
			}
		}
	}
	auto y=new HbNode;
	y.n=n; y.bits=hbRawRoom(n);
	hbInto(*v,at,n,y.bits,0);
	return hbNode(t,y);
}
HbNode hbParts(HB[] parts){
	auto x=new HbNode;
	x.parts=parts; x.ends=new size_t[parts.length];
	foreach(j,ref p;parts) x.ends[j]=x.n+=p.t.n;
	return x;
}
// Cuts the bits of a large value into up to 64 pieces, of 512 bytes, or of 64 times as much, and so on.
enum size_t hbPiece=4096;
void hbPieces(HbNode x){
	size_t k=hbPiece;
	while(64*k<x.n) k*=64;
	immutable count=(x.n+k-1)/k;
	auto t=HT.vector(k,HT.qubit);
	x.parts=new HB[count]; x.ends=new size_t[count];
	foreach(j;0..count){
		immutable n=j+1<count?k:x.n-j*k;
		auto y=new HbNode;
		y.n=n; y.bits=hbRawRoom(n);
		hbCopy(y.bits,0,x.bits,x.from+j*k,n);
		x.parts[j]=hbNode(n==k?t:HT.vector(n,HT.qubit),y);
		x.ends[j]=j*k+n;
	}
	x.bits=null; x.from=0;
}
// The object of a value that is about to change, for itself.
HbNode hbOwn(HbNode x){
	if(x.refs==1) return x;
	x.refs--;
	if(!x.parts.length&&x.n>=4*hbPiece) hbPieces(x);
	auto y=new HbNode;
	y.n=x.n;
	if(x.parts.length){ y.parts=x.parts.dup; y.ends=x.ends.dup; foreach(ref p;y.parts) hbShare(p); }
	else{ y.bits=hbRawRoom(x.n); hbCopy(y.bits,0,x.bits,x.from,x.n); }
	return y;
}
// (`v` is there no more after it: nor are the values that the functions below put together or take apart.)
void hbWrite(HbNode x,size_t at,HB v){
	if(!x.parts.length){ hbInto(v,0,v.t.n,x.bits,x.from+at); hbDrop(v); return; }
	immutable p=hbPartOf(x,at), b=p?x.ends[p-1]:0, n=v.t.n;
	auto y=&x.parts[p];
	if(b==at&&x.ends[p]==at+n){ v.t=y.t; hbDrop(*y); *y=v; return; }
	if(at+n<=x.ends[p]){
		if(y.x is null) y.w=(y.w&~(hbLow(n)<<(at-b)))|(v.w<<(at-b));
		else{ y.x=hbOwn(y.x); hbWrite(y.x,at-b,v); }
		return;
	}
	// (What lies in several parts, one after the other.)
	size_t got=0;
	for(size_t q=p;got<n;q++){
		immutable to=at+got, k=x.ends[q]<at+n?x.ends[q]-to:n-got;
		if(k) hbWrite(x,to,hbPart(v,got,HT.vector(k,HT.qubit)));
		got+=k;
	}
	hbDrop(v);
}
// Another component in place of the one that is there, which is what this gives.
HB hbSwap(ref HB v,size_t at,HB with_){
	auto old=hbPart(v,at,with_.t);
	immutable n=with_.t.n;
	if(!n) return old;
	if(v.x is null) v.w=(v.w&~(hbLow(n)<<at))|(with_.w<<at);
	else{ v.x=hbOwn(v.x); hbWrite(v.x,at,with_); }
	return old;
}
// The bits of a value in an object of its own, with room for so many before or behind. (As much again, for what comes next.)
HbNode hbGrown(HB v,size_t before,size_t behind){
	immutable n=v.t.n;
	auto x=v.x;
	if(x !is null&&x.refs==1&&x.from>=before&&x.from+n+behind<=64*x.bits.length) return x;
	immutable more=n+before+behind, first=before?(before+more+63)&~63UL:0;
	auto bits=hbRawRoom(first+n+(behind?behind+more:0));
	hbInto(v,0,n,bits,first);
	if(x is null||x.refs!=1){ hbDrop(v); x=new HbNode; }
	x.n=n; x.from=first; x.bits=bits;
	return x;
}
HB hbJoin(HT t,HB a,HB b){
	immutable n=a.t.n, m=b.t.n;
	if(n+m<=64) return hbSmall(t,m?a.w|b.w<<n:a.w);
	if(!m){ a.t=t; return a; }
	if(!n){ b.t=t; return b; }
	immutable pa=a.x !is null&&a.x.parts.length, pb=b.x !is null&&b.x.parts.length;
	if(pa||pb||n>=4096&&m>=4096){
		// (Large ones, or what has some: side by side, or a small one in the last part.)
		auto x=pa?hbOwn(a.x):hbParts([a]);
		if(pb){ auto y=hbOwn(b.x); foreach(j,ref p;y.parts){ x.parts~=p; x.ends~=n+y.ends[j]; } }
		else if(x.parts[$-1].t.n+m<=hbPiece){
			auto last=&x.parts[$-1];
			*last=hbJoin(HT.vector(last.t.n+m,HT.qubit),*last,b);
			x.ends[$-1]=n+m;
		}else{ x.parts~=b; x.ends~=n+m; }
		x.n=n+m;
		return hbNode(t,x);
	}
	if(n>=m){ auto x=hbGrown(a,0,m); hbInto(b,0,m,x.bits,x.from+n); x.n=n+m; hbDrop(b); return hbNode(t,x); }
	auto x=hbGrown(b,n,0);
	x.from-=n; x.n=n+m;
	hbInto(a,0,n,x.bits,x.from);
	hbDrop(a);
	return hbNode(t,x);
}
void hbCut(HB v,HT ta,HT tb,ref HB a,ref HB b){
	immutable n=ta.n, m=tb.n;
	auto x=v.x;
	if(x is null){ a=hbSmall(ta,v.w&hbLow(n)); b=hbSmall(tb,m?v.w>>n:0); return; }
	if(!m){ a=hbNode(ta,x); b=hbSmall(tb,0); return; }
	if(!n){ a=hbSmall(ta,0); b=hbNode(tb,x); return; }
	if(x.refs==1&&!x.parts.length){
		// (The longer one stays where it is.)
		if(n>=m){
			b=hbPart(v,n,tb);
			if(n<=64) a=hbSmall(ta,hbAt(v,0,n)); else{ x.n=n; a=hbNode(ta,x); }
		}else{
			a=hbPart(v,0,ta);
			if(m<=64) b=hbSmall(tb,hbAt(v,n,m)); else{ x.from+=n; x.n=m; b=hbNode(tb,x); }
		}
		return;
	}
	a=hbPart(v,0,ta); b=hbPart(v,n,tb);
	hbDrop(v);
}
HB hbPack(HT t,scope HB[] items){
	if(t.n<=64){
		ulong w=0;
		size_t at=0;
		foreach(ref v;items) if(v.t.n){ w|=v.w<<at; at+=v.t.n; }
		return hbSmall(t,w);
	}
	size_t some=0;
	bool large=false;
	foreach(ref v;items) if(v.t.n){ some++; large|=v.t.n>=1024; }
	if(some==1) foreach(ref v;items) if(v.t.n){ auto r=v; r.t=t; return r; }
	if(large){
		auto parts=new HB[some];
		size_t k=0;
		foreach(ref v;items) if(v.t.n) parts[k++]=v;
		return hbNode(t,hbParts(parts));
	}
	auto x=new HbNode;
	x.n=t.n; x.bits=hbRoom(t.n);
	size_t at=0;
	foreach(ref v;items){ hbInto(v,0,v.t.n,x.bits,at); at+=v.t.n; hbDrop(v); }
	return hbNode(t,x);
}
void hbUnpack(HB v,scope HT[] types,HB[] r){
	if(types.length==1){ r[0]=v; r[0].t=types[0]; return; }
	size_t at=0;
	foreach(j,t;types){ r[j]=hbPart(v,at,t); at+=t.n; }
	hbDrop(v);
}
// Whether two values of the same type are the same.
bool hbSame(ref const HB a,ref const HB b){
	if(a.x is b.x) return a.w==b.w;
	immutable n=a.x.n;
	if(a.x.parts.length&&a.x.ends==b.x.ends){
		foreach(j,ref p;a.x.parts) if(!hbSame(p,b.x.parts[j])) return false;
		return true;
	}
	for(size_t at=0;at<n;at+=64){ immutable k=n-at<64?n-at:64; if(hbAt(a,at,k)!=hbAt(b,at,k)) return false; }
	return true;
}
// The results of a builtin: whoever calls one puts them where they belong at once.
HB[] hbGives(size_t n){
	__gshared HB[] room;
	if(room.length<n) room=new HB[n<16?16:2*n];
	return room[0..n];
}
HB[] hbGives(HB x){ auto r=hbGives(1); r[0]=x; return r; }
HB hbUnit(){ return hbSmall(HT.unit,0); }
HB hbQubit(bool b){ return hbSmall(HT.qubit,b); }
pragma(inline,true) bool hbBit(ref const HB q){ if(q.t is null||q.t.n!=1) slqFail("Expected a qubit"); return q.w!=0; }
HB hbFlip(HB q){ return hbSmall(q.t,!hbBit(q)); }
bool[] hbBools(HB q){
	auto r=new bool[q.t.n], w=hbWords(q);
	foreach(j,ref b;r) b=(w[j>>6]>>(j&63)&1)!=0;
	return r;
}
HB hbOfBools(HT t,const(bool)[] bits){
	if(bits.length!=t.n) slqFail("mismatching length");
	if(t.n<=64){ ulong w=0; foreach(j,b;bits) if(b) w|=1UL<<j; return hbSmall(t,w); }
	auto x=new HbNode;
	x.n=t.n; x.bits=hbRoom(t.n);
	foreach(j,b;bits) if(b) x.bits[j>>6]|=1UL<<(j&63);
	return hbNode(t,x);
}
ulong[] hbWords(ref const HB q){
	auto r=hbRoom(q.t.n);
	hbInto(q,0,q.t.n,r,0);
	return r;
}
HB hbOfWords(HT t,ulong[] w){
	if(t.n<=64) return hbSmall(t,t.n?w[0]&hbLow(t.n):0);
	auto x=new HbNode;
	x.n=t.n; x.bits=w;
	return hbNode(t,x);
}
// The low bits of a number (see `hqUintBits`).
HB hbUint(size_t n,Z v){
	if(n<=64) return hbSmall(hqUintType(n),(v.small?cast(ulong)v.val:n?hqUintWords(n,v)[0]:0)&hbLow(n));
	return hbOfWords(hqUintType(n),hqUintWords(n,v));
}
HB hbUnpackCheck(HV[] types,HB v,HB[] r){
	HT[16] room=void;
	auto ts=types.length<=16?room[0..types.length]:new HT[types.length];
	foreach(j,t;types) ts[j]=hvT(t);
	if(!HT.tuple(ts).eq(v.t)) slqFail("mismatching quantum type");
	hbUnpack(v,ts,r);
	return v;
}
HB hbPackCheck(HV[] types,HB[] items){
	if(types.length!=items.length) slqFail("pack: wrong number of items");
	HT[16] room=void;
	auto ts=types.length<=16?room[0..types.length]:new HT[types.length];
	foreach(j,t;types){ ts[j]=hvT(t); if(!items[j].t.eq(ts[j])) slqFail("mismatching quantum type"); }
	return hbPack(HT.tuple(ts),items);
}
// (Where a call on classical values can be run on a state instead, what gets to such a gate says so to it: see
// `VOp.callAsC`. What was printed by then says whether it can be run again.)
class HqNotClassical: Exception{ this(string what){ super(what); } }
__gshared int hqTryingBits;
__gshared ulong hqPrinted;
noreturn hbNotClassical(string what){
	if(hqTryingBits) throw new HqNotClassical(what);
	slqFail("cannot apply "~what~" to classical values");
}
// A value that goes, where it has to be what another is (which stays), or that has from a bit on.
// (On a state, that is asked for where a condition holds.)
__gshared HC hbCondition; __gshared bool hbOnState;
void hbBad(){ if(hbOnState) hqNever(hbCondition); else if(hqChecking) slqFail("bad forget"); }
void hbGo(HB q,HB want){
	if((hqChecking||hbOnState)&&!hbSame(q,want)) hbBad();
	hbDrop(q);
}
void hbGo(HB q,ref const HB from,size_t at){
	if(hqChecking||hbOnState){
		auto want=hbPart(from,at,q.t);
		if(!hbSame(q,want)) hbBad();
		hbDrop(want);
	}
	hbDrop(q);
}
HV hbMeasureBits(HB q){
	auto r=new HV[q.t.n];
	foreach(j,b;hbBools(q)) r[j]=hvBool(b);
	hbDrop(q);
	return hvBox(hqBitvec,r);
}
// Functions of Silq's library for HQIR that the machine does itself. They go through an array one component after the other, or
// through the bits of an index, as a circuit has to. What they fail for is left to them, as they say how.
struct HbPromoted{ HV[] items, given; uint fn; HT t; HB v; }
__gshared HbPromoted[256] hbPromoted;
// The components of a classical array as quantum ones, as the function `f` makes one of each: `silq_builtin.promote_vec_i`. (Those
// of the last arrays are kept: a program looks into the same one again and again.)
bool hbPromote(HV f,HV[] items,HT t,ref HB r){
	immutable n=items.length;
	// (Where a program has no call of a value in this way, as for an array that is always empty, no value has been lowered for it.)
	if(f.k!=HK.func) return false;
	immutable onState=hqFnOf(f).v[5]==vmNone;
	if(onState&&n&&hqFnOf(f).v[1]==vmNone) return false;
	immutable keep=n*t.n>=512;
	HbPromoted* kept;
	if(keep){
		kept=&hbPromoted[(cast(size_t)items.ptr*0x9E3779B97F4A7C15UL^f.tag*0xC2B2AE3D27D4EB4FUL)>>56];
		if(kept.items.ptr is items.ptr&&kept.items.length==n&&kept.fn==f.tag&&kept.t is t&&kept.given.length==f.items.length){
			bool same=true;
			foreach(j,ref x;f.items) if(!hvSame(x,kept.given[j])){ same=false; break; }
			if(same){ r=kept.v; hbShare(r); return true; }
		}
	}
	auto bits=hbRoom(n*t.n);
	// (Most of these functions make a number of so many bits of what they get, and nothing else.)
	size_t width;
	immutable plain=n>1&&hqMakesUint(f,onState?hqFnOf(f).v[1]:hqFnOf(f).v[5],width)&&width==t.n&&t.eq(hqUintType(width));
	foreach(j,ref x;items){
		if(plain&&x.k==HK.int_){
			if(x.i.small&&width<=64) hbPut(bits,j*width,width,cast(ulong)x.i.val);
			else{ auto v=hbUint(width,x.i); hbInto(v,0,width,bits,j*width); }
			continue;
		}
		HV[] rc; HB[] rq;
		if(!onState) hqCallAsCRev(f,[x],null,null,rc,rq,1);
		else{
			HQ[] made;
			hqCallFull(f,[x],null,null,rc,made,null,1);
			if(made.length==1&&!made[0].err&&made[0].form==HQForm.known) rq=[made[0].bits];
		}
		if(rq.length!=1||!rq[0].t.eq(t)) return false;
		hbInto(rq[0],0,t.n,bits,j*t.n);
		hbDrop(rq[0]);
	}
	r=hbOfWords(HT.vector(n,t),bits);
	if(keep){ hbDrop(kept.v); *kept=HbPromoted(items,f.items,f.tag,t,r); hbShare(r); }
	return true;
}
// Whether a function (`fi`: as it is lowered) gives `silq_builtin.alloc_uint` of its one argument, for numbers of `width` bits.
private bool hqMakesUint(HV f,uint fi,out size_t width){
	if(fi==vmNone) return false;
	auto g=&hqVFns[fi];
	if(g.kind!=VKind.code||g.mode==VMode.cls||g.cargs.length!=f.items.length+1) return false;
	if(!g.read) hqVmRead(g);
	if(g.stated.length!=1) return false;
	auto s=&g.stated[0];
	if(s.op!=VOp.callQ||s.aux!=VTarget.builtin||hqVIds[s.more[0]]!=hqBuiltinId("silq_builtin.alloc_uint")||s.more[2]||s.more[3]||s.more[4]) return false;
	if(s.cc.length||s.qc.length||s.ca.length!=2||s.qrt.length!=1||g.qouts.length!=1||g.qouts[0]!=s.qrt[0]||s.ca[1]!=g.cargs[$-1]) return false;
	foreach(ref x;g.fixed) if(x.r==s.ca[0]) return hvSize(x.v,width);
	foreach(j,r;g.cargs[0..$-1]) if(r==s.ca[0]) return hvSize(f.items[j],width);
	return false;
}
private bool hvSize(ref const HV v,out size_t n){ if(v.k!=HK.int_||!v.i.small||v.i.val<0) return false; n=cast(size_t)v.i.val; return true; }
// A value many times. (It stays.)
HB hbRepeat(size_t n,HT t,HB v){
	auto rt=HT.vector(n,t);
	if(rt.n<=64){ ulong w=0; if(t.n) foreach(j;0..n) w|=v.w<<(j*t.n); return hbSmall(rt,w); }
	if(t.n>=1024){ auto parts=new HB[n]; parts[]=v; foreach(ref p;parts) hbShare(p); return hbNode(rt,hbParts(parts)); }
	auto bits=hbRoom(rt.n);
	foreach(j;0..n) hbInto(v,0,t.n,bits,j*t.n);
	return hbOfWords(rt,bits);
}
bool hbNative(VFn* f,ref VS s,HV[] cv,HB[] qv){
	size_t n, k;
	HT t;
	ref HV c(size_t j){ return cv[s.ca[j]]; }
	switch(f.native){
		case HqNative.qindex, HqNative.qswap:
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype||!hvSize(c(2),k)) return false;
			t=c(1).qt;
			immutable swap=f.native==HqNative.qswap;
			auto arr=swap?&qv[s.qia[0]]:&qv[s.qca[0]], ix=&qv[s.qca[swap?0:1]];
			if(ix.t is null||ix.t.n!=k||arr.t is null||!arr.t.eq(HT.vector(n,t))) return false;
			ulong i=ix.w;
			if(ix.x !is null){ i=hbAt(*ix,0,64); for(size_t at=64;at<k;at+=64) if(hbAt(*ix,at,k-at<64?k-at:64)) return false; }
			if(i>=n) return false;
			if(swap){
				auto v=qv[s.qia[1]], a=*arr;
				if(!v.t.eq(t)) return false;
				v.t=t;
				auto old=hbSwap(a,i*t.n,v);
				qv[s.qrt[0]]=a; qv[s.qrt[1]]=old;
			}else if(!f.rev) qv[s.qrt[0]]=hbPart(*arr,i*t.n,t);
			else{ auto q=qv[s.qia[0]]; if(!q.t.eq(t)) return false; hbGo(q,*arr,i*t.n); }
			return true;
		case HqNative.promote:{
			if(!hvSize(c(1),n)||c(2).k!=HK.qtype||c(3).k!=HK.box||c(3).tag!=hqTuple||c(3).items.length!=n||!hvSize(c(4),k)||k>n) return false;
			HB r;
			if(!hbPromote(c(0),c(3).items[0..k],c(2).qt,r)) return false;
			if(!f.rev){ qv[s.qrt[0]]=r; return true; }
			auto q=qv[s.qia[0]];
			if(!q.t.eq(r.t)){ hbDrop(r); return false; }
			hbGo(q,r); hbDrop(r);
			return true;
		}
		case HqNative.slice:{
			size_t to;
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype||!hvSize(c(2),k)||!hvSize(c(3),to)||k>to||to>n) return false;
			t=c(1).qt;
			auto arr=&qv[s.qca[0]];
			auto st=HT.vector(to-k,t);
			if(!arr.t.eq(HT.vector(n,t))) return false;
			if(!f.rev){ qv[s.qrt[0]]=hbPart(*arr,k*t.n,st); return true; }
			auto q=qv[s.qia[0]];
			if(!q.t.eq(st)) return false;
			hbGo(q,*arr,k*t.n);
			return true;
		}
		case HqNative.repeat:{
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype) return false;
			t=c(1).qt;
			auto v=&qv[s.qca[0]];
			if(!v.t.eq(t)) return false;
			auto r=hbRepeat(n,t,*v);
			if(!f.rev){ qv[s.qrt[0]]=r; return true; }
			auto q=qv[s.qia[0]];
			if(!q.t.eq(r.t)){ hbDrop(r); return false; }
			hbGo(q,r); hbDrop(r);
			return true;
		}
		case HqNative.measure:{
			if(!hvSize(c(0),n)||s.crt.length!=1) return false;
			auto q=qv[s.qia[0]];
			if(q.t is null||!q.t.eq(hqUintType(n))) return false;
			cv[s.crt[0]]=hvInt(n<=62?Z(cast(long)q.w):hqWordsZ(hbWords(q)));
			hbDrop(q);
			return true;
		}
		default: return false;
	}
}
// The number that a value is, if it is known and no more than a word.
bool hqNumber(ref const HQ v,out ulong i){
	if(v.form!=HQForm.known) return false;
	if(v.x is null){ i=v.w; return true; }
	auto b=v.bits;
	i=hbAt(b,0,64);
	for(size_t at=64;at<b.t.n;at+=64) if(hbAt(b,at,b.t.n-at<64?b.t.n-at:64)) return false;
	return true;
}
// ---- Components at an index that is in a superposition ----
// `arr[i]` is a tree of copies in HQIR, under conditions on each bit of `i`, over all components that there are. Here it is one
// step of the list (`HpLook`): each row looks for itself. Which components the rows ask for is found out before, if that is worth
// it: a program that is in few basis states at a time asks for few, however long its arrays are.
struct HqAsked{
	ulong[] numbers; // what the index is where the condition holds, in order;
	bool all;        // or there is too much of that,
	bool any;        // or none;
	ulong most;      // and the greatest of these
	// (In a table by what they are, plus 1.)
	void put(ref ulong[] at,ref size_t n,ulong x,size_t limit){
		any=true;
		if(x>most) most=x;
		if(all) return;
		if(!at.length) at=new ulong[64];
		static void into(ulong[] at,ulong y,ref size_t n){
			size_t k=cast(size_t)(qaMix(y)&(at.length-1));
			while(at[k]){ if(at[k]==y) return; k=(k+1)&(at.length-1); }
			at[k]=y; n++;
		}
		into(at,x+1,n);
		if(n>limit){ all=true; at=null; return; }
		if(2*n>at.length){ auto old=at; at=new ulong[4*old.length]; n=0; foreach(y;old) if(y) into(at,y,n); }
	}
}
struct HqPick{
	const(uint)[] ids;           // the qubits of the index,
	uint[] from; ulong turned;   // their places (`uint.max`: it is the same in all rows), and what it is where the rows have 0
	const(ulong)[] which; size_t count; // the components (see `HpLook`), and how many
	size_t at(size_t e)const{ return which.length?cast(size_t)which[e]:e; }
	// (Before a qubit changes, its copies get another place.)
	void places(){
		foreach(j,ref at;from) if(at!=uint.max){
			at=hpAt(ids[j]);
			if(qaHas[at]==2) qaPendOut(at);
			turned=turned&~(1UL<<j)|cast(ulong)qaOther(at)<<j;
		}
	}
	// What the index is in the rows where conditions hold: at most `limit` numbers.
	HqAsked asked(HC h,size_t limit){
		import core.bitop : bitswap;
		HqAsked r;
		uint[24] room=void;
		auto c=hcAnd(h,null,room[]);
		if(c is null) return r;
		places();
		foreach(u;c) if(qaHas[u&~qaZero]==2) qaPendOut(u&~qaZero);
		qaQueueOut();
		if(qOwed||qDense) qPay();
		qReal();
		static struct Word{ Read v; ulong same; bool live; pragma(inline,true) ulong opIndex(size_t i){ return live?cast(ulong)v[i]:same; } }
		static Word word(uint w){ Word r; r.live=qaWords[w].isLive; if(r.live) r.v=qRead(qaWords[w]); else r.same=qaFill[w]; return r; }
		auto runs=hpRuns(from);
		auto parts=new Word[runs.length];
		foreach(k,ref x;runs) parts[k]=word(x.w);
		QaCond[] conds;
		next: foreach(u;c){
			immutable at=u&~qaZero, one=1UL<<(at&63), want=((u&qaZero)!=0)==qaOther(at)?one:0;
			foreach(ref x;conds) if(x.w==at>>6){ x.mask|=one; x.value|=want; continue next; }
			conds~=QaCond(at>>6,one,want);
		}
		auto asks=new Word[conds.length];
		foreach(k,ref x;conds) asks[k]=word(x.w);
		immutable n=qN;
		auto seen=new HqAsked[(n+qBlock-1)/qBlock];
		void look(size_t b,size_t lo,size_t hi){
			HqAsked r;
			ulong[] at;
			size_t k=0;
			ulong last=0;
			rows: foreach(i;lo..hi){
				foreach(j,ref x;conds) if((asks[j][i]^x.value)&x.mask) continue rows;
				ulong x=turned;
				foreach(j,ref y;runs){ immutable v=(parts[j][i]>>y.shift)&hpMask(y.len); x^=(y.down?bitswap(v)>>(64-y.len):v)<<y.to; }
				if(!r.any||x!=last) r.put(at,k,x,limit);
				last=x;
			}
			foreach(y;at) if(y) r.numbers~=y-1;
			seen[b]=r;
		}
		if(n>qBlock) qBlocks(n,&look); else look(0,0,n);
		ulong[] at;
		size_t k=0;
		foreach(ref x;seen){
			if(x.all){ r.all=r.any=true; if(x.most>r.most) r.most=x.most; }
			else foreach(y;x.numbers) r.put(at,k,y,limit);
		}
		if(!r.all){
			import std.algorithm.sorting : sort;
			foreach(y;at) if(y) r.numbers~=y-1;
			sort(r.numbers);
		}
		return r;
	}
}
enum HqPicked: ubyte{ no, none, one, some }
// What the rows ask of an array of `n` components at an index: nothing (`none`: no row is there), the same component `i` (`one`),
// or several. (`no`: what the function is in HQIR has to do it, as for a row that asks for a component that there is not.) `whole`: the
// bits of the array, if it is not known, or changes.
HqPicked hqPick(ref HqPick p,ref const HQ ix,size_t n,size_t whole,HC h,ref ulong i){
	if(qaStateless||h&&h.err) return HqPicked.no;
	p.ids=hqSee(ix);
	p.from=hpArray(p.ids.length<62?p.ids.length:62);
	p.from[]=uint.max;
	ulong varies=0; // (the bits that are not the same in all rows)
	foreach(j,id;p.ids){
		bool v;
		immutable at=hpAt(id), knows=qaKnows(at,v);
		if(knows&&!v) continue;
		if(j>=62) return HqPicked.no;
		if(knows) p.turned|=1UL<<j; else{ p.from[j]=at; varies|=1UL<<j; }
	}
	if(!varies){ i=p.turned; return HqPicked.one; }
	p.count=n;
	if(p.turned+varies<n&&qN>256){
		import core.bitop : popcnt;
		if(!whole&&n/4<=qN) return HqPicked.some;
		if(popcnt(varies)<=12&&(whole/n<<popcnt(varies))<=1<<16){
			// (All that these bits can be: that needs no look at the rows, which would have to be up to date for it.)
			auto numbers=new ulong[size_t(1)<<popcnt(varies)];
			ulong x=0;
			foreach(ref y;numbers){ y=p.turned|x; x=(x-varies)&varies; }
			p.which=numbers; p.count=numbers.length;
			return HqPicked.some;
		}
	}
	auto asked=p.asked(h,4096);
	if(!asked.any) return HqPicked.none;
	if(asked.most>=n||asked.all&&whole>1<<20) return HqPicked.no;
	if(asked.all) return HqPicked.some;
	if(asked.numbers.length==1){ i=asked.numbers[0]; return HqPicked.one; }
	p.which=asked.numbers; p.count=p.which.length;
	return HqPicked.some;
}
// The bits of these components.
struct HqCells{
	size_t bits, limbs;
	ulong[] table; // those that are known, `limbs` words for each component,
	uint[] ids;    // or all of them, as qubits,
	uint[] same;   // and what is the same in all components, by bits (`uint.max`: nothing)
	this(ref const HqPick p,ref const HQ arr,size_t bits){
		this.bits=bits; limbs=hqWords(bits);
		table=new ulong[p.count*limbs];
		same=hpArray(bits);
		if(arr.form==HQForm.known){
			auto b=arr.bits, differs=new ulong[limbs];
			foreach(e;0..p.count) foreach(l;0..limbs){
				immutable x=hbAt(b,p.at(e)*bits+64*l,l+1<limbs?64:bits-64*l);
				table[e*limbs+l]=x; differs[l]|=x^table[l];
			}
			foreach(j,ref s;same) s=differs[j>>6]>>(j&63)&1?uint.max:hpAlways((table[j>>6]>>(j&63)&1)!=0);
			return;
		}
		ids=new uint[p.count*bits];
		foreach(e;0..p.count) hqSeeInto(arr,p.at(e)*bits,ids[e*bits..(e+1)*bits]);
		foreach(j,ref s;same){ s=ids[j]; foreach(e;1..p.count) if(ids[e*bits+j]!=s){ s=uint.max; break; } }
	}
	// For a step that asks for the bits that `to` has places for: where they are, if any are in the rows. The others are in the table.
	const(uint)[] places(const(uint)[] to,bool trade){
		if(!ids.length) return null;
		bool any=false;
		auto r=new uint[ids.length];
		foreach(k,id;ids){
			immutable j=k%bits, l=k/bits*limbs+(j>>6), one=1UL<<(j&63);
			r[k]=uint.max;
			if(to[j]==uint.max) continue;
			if(hpIsAlways(id)){ if(id==hpYes) table[l]|=one; continue; }
			immutable at=hpAt(id);
			if(qaHas[at]==2||trade&&qaHas[at]) qaPendOut(at);
			if(qaOther(at)!=(trade&&qaOther(to[j]))) table[l]|=one;
			r[k]=at; any=true;
		}
		return any?r:null;
	}
}
void hqPutLook(ref HqPick p,ref HqCells c,const(uint)[] to,HC h,bool trade=false){
	uint[24] room=void;
	auto conds=hcAnd(h,null,room[]);
	if(conds is null) return;
	foreach(at;to) if(at!=uint.max&&qaHas[at]) qaPendOut(at);
	p.places();
	auto cells=c.places(to,trade);
	qaPutWide(conds,(ref const QaWait x)=>cast(QaWide)(trade?new HpTrade(p.from,p.turned,to,p.which,c.table,cells):new HpLook(p.from,p.turned,to,p.which,c.table,cells)));
}
// `arr[ix]`, for components of the type `t`. What is the same in all that the rows ask for is known, or a copy of that.
HQ hqLook(ref HqPick p,ref const HQ arr,HT t,HC h){
	auto c=HqCells(p,arr,t.n);
	auto r=hpArray(t.n), to=hpArray(t.n);
	bool any=false;
	foreach(j,s;c.same){
		to[j]=uint.max;
		if(s==uint.max){ r[j]=to[j]=hpNew(); any=true; }
		else r[j]=hpIsAlways(s)?s:hpCopyOf(s,hcKept(h),hcNever(h));
	}
	if(any) hqPutLook(p,c,to,h);
	return hqList(t,r,true);
}
// The same turned around: a value that is `arr[ix]` goes.
void hqUnlook(ref HqPick p,ref const HQ arr,HQ v,HC h){
	auto c=HqCells(p,arr,v.t.n);
	auto q=hpKept(hqTake(v)), to=hpArray(q.length);
	bool any=false;
	foreach(j,ref id;q){
		if(c.same[j]!=uint.max) continue;
		if(hpIsAlways(id)){ immutable one=id==hpYes; id=hpNew(); if(one) hpXWhere(id,h); }
		hpOwn(id); any=true;
	}
	foreach(j,id;q) to[j]=c.same[j]==uint.max?hpAt(id):uint.max;
	if(any) hqPutLook(p,c,to,h);
	foreach_reverse(j,id;q){
		if(c.same[j]==uint.max) hpGo(id,h);
		else hqUndup(c.same[j..j+1],q[j..j+1],h);
	}
}
// `arr[ix]` and `v` change places. What is known, and the same everywhere, stays that.
void hqTrade(ref HqPick p,ref HQ arr,ref HQ v,HC h){
	auto t=v.t;
	immutable n=t.n;
	auto c=HqCells(p,arr,n);
	auto has=hqSee(v);
	auto varies=new bool[n];
	bool any=false;
	foreach(j,ref x;varies){ x=c.same[j]!=has[j]||!hpIsAlways(has[j]); any|=x; }
	if(!any) return;
	// (Everything else gets places of its own.)
	void own(HQ x,uint[] r){
		hqTakeInto(x,r);
		foreach(j,ref id;r) if(varies[j]&&hpIsAlways(id)){ immutable one=id==hpYes; id=hpNew(); if(one) hpXWhere(id,h); }
	}
	c.ids=new uint[p.count*n]; c.table[]=0;
	foreach(e;0..p.count) own(hqSwapAt(arr,p.at(e)*n,HQ(hbOfWords(t,hbRoom(n)))),c.ids[e*n..(e+1)*n]);
	auto q=hpArray(n), to=hpArray(n);
	own(v,q);
	foreach(j,id;q) if(varies[j]) hpOwn(id);
	foreach(k,id;c.ids) if(varies[k%n]) hpOwn(id);
	foreach(j,id;q) to[j]=varies[j]?hpAt(id):uint.max;
	hqPutLook(p,c,to,h,true);
	v=hqList(t,q,true);
	foreach(e;0..p.count) cast(void)hqSwapAt(arr,p.at(e)*n,hqList(t,hpKept(c.ids[e*n..(e+1)*n]),true));
}
// The same functions of Silq's library as `hbNative` does, on the state.
bool hqNativeQ(VFn* f,ref VS s,HV[] cv,HQ[] qv,HC h){
	size_t n, k;
	HT t;
	ref HV c(size_t j){ return cv[s.ca[j]]; }
	static bool fine(ref const HQ v,HT t){ return v.t !is null&&!v.err&&(cast(HT)v.t).eq(t); }
	switch(f.native){
		case HqNative.qindex, HqNative.qswap:{
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype||!hvSize(c(2),k)) return false;
			t=c(1).qt;
			immutable swap=f.native==HqNative.qswap;
			auto arr=swap?&qv[s.qia[0]]:&qv[s.qca[0]], ix=&qv[s.qca[swap?0:1]];
			ulong i;
			if(ix.t is null||ix.err||ix.t.n!=k||!fine(*arr,HT.vector(n,t))) return false;
			immutable known=hqNumber(*ix,i);
			if(!known||i>=n){
				if(!n||!t.n||(swap||f.rev)&&!fine(qv[s.qia[swap?1:0]],t)) return false;
				HqPick p;
				// (There can be no such component where no row asks for one: `if i<n { … t[i] … }` for an `i` that is known.)
				immutable beyond=known||ix.form==HQForm.known;
				immutable picked=!beyond?hqPick(p,*ix,n,swap||arr.form!=HQForm.known?n*t.n:0,h,i):p.asked(h,1).any?HqPicked.no:HqPicked.none;
				if(picked==HqPicked.no) return false;
				if(picked!=HqPicked.one){
					immutable none=picked==HqPicked.none;
					if(swap){
						auto v=qv[s.qia[1]], a=*arr;
						v.t=t;
						if(!none) hqTrade(p,a,v,h);
						qv[s.qrt[0]]=a; qv[s.qrt[1]]=v;
					}else if(!f.rev) qv[s.qrt[0]]=none?HQ(hbOfWords(t,hbRoom(t.n))):hqLook(p,*arr,t,h);
					else{ auto q=qv[s.qia[0]]; if(none) hqGo(q,h); else hqUnlook(p,*arr,q,h); }
					return true;
				}
			}
			if(i>=n) return false;
			if(swap){
				auto v=qv[s.qia[1]], a=*arr;
				if(!fine(v,t)) return false;
				v.t=t;
				auto old=hqSwapAt(a,i*t.n,v);
				qv[s.qrt[0]]=a; qv[s.qrt[1]]=old;
			}else if(!f.rev) qv[s.qrt[0]]=hqCopy(*arr,i*t.n,t,h);
			else{ auto q=qv[s.qia[0]]; if(!fine(q,t)) return false; hqUncopy(*arr,i*t.n,q,h); }
			return true;
		}
		case HqNative.promote:{
			if(!hvSize(c(1),n)||c(2).k!=HK.qtype||c(3).k!=HK.box||c(3).tag!=hqTuple||c(3).items.length!=n||!hvSize(c(4),k)||k>n) return false;
			HB r;
			if(f.rev&&!fine(qv[s.qia[0]],HT.vector(k,c(2).qt))||!hbPromote(c(0),c(3).items[0..k],c(2).qt,r)) return false;
			if(!f.rev) qv[s.qrt[0]]=HQ(r);
			else{ hqUncopy(HQ(r),0,qv[s.qia[0]],h); hbDrop(r); }
			return true;
		}
		case HqNative.slice:{
			size_t to;
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype||!hvSize(c(2),k)||!hvSize(c(3),to)||k>to||to>n) return false;
			t=c(1).qt;
			auto arr=&qv[s.qca[0]];
			auto st=HT.vector(to-k,t);
			if(!fine(*arr,HT.vector(n,t))) return false;
			if(!f.rev){ qv[s.qrt[0]]=hqCopy(*arr,k*t.n,st,h); return true; }
			auto q=qv[s.qia[0]];
			if(!fine(q,st)) return false;
			hqUncopy(*arr,k*t.n,q,h);
			return true;
		}
		case HqNative.repeat:{
			if(!hvSize(c(0),n)||c(1).k!=HK.qtype) return false;
			t=c(1).qt;
			auto v=&qv[s.qca[0]];
			if(!fine(*v,t)||v.form!=HQForm.known) return false;
			auto r=hbRepeat(n,t,v.bits);
			if(!f.rev){ qv[s.qrt[0]]=HQ(r); return true; }
			auto q=qv[s.qia[0]];
			if(!fine(q,r.t)){ hbDrop(r); return false; }
			hqUncopy(HQ(r),0,q,h); hbDrop(r);
			return true;
		}
		case HqNative.measure:{
			if(!hvSize(c(0),n)||s.crt.length!=1) return false;
			auto q=qv[s.qia[0]];
			if(!fine(q,hqUintType(n))) return false;
			auto w=hbRoom(n);
			hqTold=false;
			hpMeasure(q,(size_t j,bool v){ if(v) w[j>>6]|=1UL<<(j&63); });
			cv[s.crt[0]]=hvInt(n<=62?Z(n?cast(long)w[0]:0L):hqWordsZ(w));
			cv[s.crt[0]].told=hqTold;
			return true;
		}
		default: return false;
	}
}

// ---- The result ----
// As `silq --run` prints values: numbers as numbers, a tuple whose components
// are alike (as far as the values tell, which is what HQIR has of the types)
// in brackets, other tuples in parentheses.
// (Values of the same type, as far as they tell: of the same kinds, tuples of
// as many such components, arrays of components of the same kind, at any
// length, and of a union, members that are alike.)
bool hvAlike(HV a,HV b){
	// (A value of a union: its member, as the simulator takes its type in a member of a union, see `memberType` in qsim.d.)
	static HV member(HV v){ while(v.k==HK.box&&v.tag==hqUnion&&v.items.length==2) v=v.items[1]; return v; }
	a=member(a); b=member(b);
	if(a.k!=b.k) return false;
	if(a.k!=HK.box) return true;
	if(a.tag==hqUnion&&b.tag==hqUnion) return a.items.length!=2||b.items.length!=2||hvAlike(a.items[1],b.items[1]);
	if(a.tag!=b.tag) return false;
	if(a.tag==hqArray){
		static HV[] items(HV v){ return v.items.length==2&&v.items[1].k==HK.box?v.items[1].items:null; }
		auto x=items(a), y=items(b);
		return !x.length||!y.length||hvAlike(x[0],y[0]);
	}
	if(a.tag==hqRational||a.tag==hqComplex) return true;
	if(a.items.length!=b.items.length) return false;
	foreach(j,x;a.items) if(!hvAlike(x,b.items[j])) return false;
	return true;
}
void hvPut(HV v){
	final switch(v.k){
		case HK.null_: slqPut("()"); return;
		case HK.bool_: slqPut(v.b?"1":"0"); return;
		case HK.int_: slqPut(v.i.toString()); return;
		case HK.float_: slqPut(slqReal(v.f)); return;
		case HK.func: slqPut("<func>"); return;
		case HK.qtype: slqPut("_"); return;
		case HK.box:
			if(v.tag==hqRational){
				auto n=v.items.length>0?v.items[0]:hvInt(0), d=v.items.length>1?v.items[1]:hvInt(1);
				slqPut(hvZ(n).toString());
				if(hvZ(d)!=Z(1)){ slqPut("/"); slqPut(hvZ(d).toString()); }
				return;
			}
			if(v.tag==hqComplex){
				auto re=v.items.length>0?hvF(v.items[0]):0, im=v.items.length>1?hvF(v.items[1]):0;
				slqPut(X.of(re,im).toString());
				return;
			}
			if(v.tag==hqUnion){ if(v.items.length==2) hvPut(v.items[1]); else slqPut("???"); return; }
			if(v.tag==hqArray){
				HV[] items;
				if(v.items.length==2&&v.items[1].k==HK.box) items=v.items[1].items;
				slqPut("[");
				foreach(j,x;items){ if(j) slqPut(","); hvPut(x); }
				slqPut("]");
				return;
			}
			if(v.tag==hqTuple){
				bool alike=v.items.length>0;
				foreach(x;v.items) if(!hvAlike(x,v.items[0])){ alike=false; break; }
				slqPut(alike?"[":"(");
				foreach(j,x;v.items){ if(j) slqPut(","); hvPut(x); }
				slqPut(alike?"]":v.items.length==1?",)":")");
				return;
			}
			if(v.tag==hqBitvec){
				slqPut("(");
				foreach(j,x;v.items){ if(j) slqPut(","); hvPut(x); }
				slqPut(v.items.length==1?",)":")");
				return;
			}
			if(v.tag==hqRtti||v.tag==hqQfunc){ slqPut("_"); return; }
			slqPut("???");
			return;
	}
}
// What a function gives as one value, where the program has no function that makes one of it, as what `hqir --dump` writes has
// none: HQIR has the classical part of a tuple, `null` for each component that has none, and the qubits, whose type has as many
// parts. A register is a vector of bits, as HQIR does not say whether it is a number.
HV hvJoined(HV[] classical,HB[] quantum){
	size_t at;
	HV bitsOf(HT t,bool[] v){
		if(t.k==HT.K.qubit) return hvBool(v[at++]);
		if(t.k==HT.K.unit) return HV.init;
		HV[] items;
		foreach(x;t.itemTypes(t.k==HT.K.vector?t.length:t.items.length)) items~=bitsOf(x,v);
		return hvBox(hqTuple,items);
	}
	HV join(HV c,HT t,bool[] v){
		if(!t.n) return c;
		if(c.k==HK.null_) return bitsOf(t,v);
		if(c.k==HK.box&&c.tag==hqUnion&&c.items.length==2) return join(c.items[1],t,v);
		immutable array=c.k==HK.box&&c.tag==hqArray&&c.items.length==2;
		immutable count=t.k==HT.K.vector?t.length:t.k==HT.K.tuple?t.items.length:0;
		auto parts=!array?c.items:c.items[1].k==HK.box?c.items[1].items:new HV[count]; // (an array of what has no classical part)
		if(c.k==HK.box&&(c.tag==hqTuple||array)&&parts.length==count){
			HV[] items;
			foreach(j,x;t.itemTypes(count)) items~=join(parts[j],x,v);
			return array?hvBox(hqArray,[c.items[0],hvBox(hqTuple,items)]):hvBox(hqTuple,items);
		}
		return hvBox(hqTuple,[c,bitsOf(t,v)]);
	}
	HV[] all;
	if(classical.length==1&&quantum.length==1){ at=0; return join(classical[0],quantum[0].t,hbBools(quantum[0])); }
	all=classical.dup;
	foreach(q;quantum){ at=0; all~=bitsOf(q.t,hbBools(q)); }
	return all.length==1?all[0]:hvBox(hqTuple,all);
}
// As Silq prints a value of a type (`view`, from the translator): for each
// tuple of the type whether its components have the same type, which puts
// them in brackets, where they are otherwise in parentheses. The view is
// `Tu<n>:`, `Tn<n>:` or `Tr<n>:` (as the values say) and the views of the n components, `V` or `A` and
// that of the components of a vector or an array, or `.` for the rest. Where
// the value is not of that shape, the value says (`hvPut`).
void hvPutView(HV v,string view){
	if(!view.length){ hvPut(v); return; }
	size_t at=0;
	hvPutView(v,view,at,null);
}
private void hqSkipView(string view,ref size_t at){
	immutable c=view[at++];
	if(c=='V'||c=='A'||c=='F'){ hqSkipView(view,at); return; }
	if(c=='W'){ while(view[at]!=':') at++; at++; hqSkipView(view,at); return; }
	if(c=='v'){ while(view[at]!=':') at++; at++; hqSkipView(view,at); return; }
	if(c=='T'){
		at++;
		size_t n=0;
		while(view[at]!=':') n=10*n+(view[at++]-'0');
		at++;
		foreach(_;0..n) hqSkipView(view,at);
	}
}
// The components of a value that a view of a vector, an array or a tuple of `n` takes it as, if it has that shape.
private bool hvShaped(HV v,char c,size_t n,out HV[] items){
	// (A value that holds nothing is null in HQIR, a tuple of empty arrays as well: its components are.)
	if(v.k==HK.null_){ items=new HV[n]; return true; }
	if(c=='T'){
		if(!(v.k==HK.box&&(v.tag==hqTuple||v.tag==hqBitvec)&&v.items.length==n)) return false;
		items=v.items;
		return true;
	}
	if(v.k==HK.box&&v.tag==hqArray){ items=v.items.length==2&&v.items[1].k==HK.box?v.items[1].items:null; return true; }
	if(v.k==HK.box&&(v.tag==hqTuple||v.tag==hqBitvec)){ items=v.items; return true; }
	return false;
}
private bool hvIsUnion(HV x){ return x.k==HK.box&&x.tag==hqUnion&&x.items.length==2; }
private size_t hvUnknown; // (for types that cannot be told apart: each is another)
// The type of a value as the simulator has it in a member of a union where the type mentions what the union binds
// (`memberType` in qsim.d), as far as the view and the value say it: widths of integers that the view has (`W`),
// lengths of vectors, the components of a vector as its first (where it mentions what is bound, `F`), and a tuple
// whose components come out the same as a vector of them, as the frontend makes it (`tupleTy` in ast/type.d).
private string hvSig(HV v,string view,ref size_t at,HV[] wit){
	import std.conv : text, to;
	import std.string : indexOf;
	import std.algorithm : all;
	import std.array : join;
	while(hvIsUnion(v)){ wit~=v.items[0]; v=v.items[1]; }
	string width;
	if(view[at]=='W'){
		immutable colon=at+view[at..$].indexOf(':');
		auto spec=view[at+1..colon];
		auto comma=spec.indexOf(',');
		immutable w=spec[0..comma].to!long, plus=spec[comma+1..$].to!long;
		if(w<0) width=text(plus);
		else if(w<wit.length&&wit[w].k==HK.int_&&wit[w].i.small()) width=text(wit[w].i.toLong()+plus);
		else width=text("?",hvUnknown++);
		at=colon+1;
	}
	if(view[at]=='F') at++;
	immutable c=view[at];
	if(c=='.'){ at++; return "."~width; }
	if(c=='V'||c=='A'||c=='v'){
		immutable start=at;
		size_t len=0;
		if(c=='v'){
			size_t k=at+1;
			while(view[k]!=':') len=10*len+(view[k++]-'0');
			at=k;
		}
		HV[] items;
		if(!hvShaped(v,c,len,items)){ at=start; hqSkipView(view,at); return text("?",hvUnknown++); }
		at++;
		immutable inner=at;
		auto e=items.length?hvSig(items[0],view,at,wit):"-";
		at=inner;
		hqSkipView(view,at);
		return c=='A'?"A("~e~")":text("V(",e,")",items.length);
	}
	size_t k=at+2, n=0;
	while(view[k]!=':') n=10*n+(view[k++]-'0');
	HV[] items;
	if(!hvShaped(v,'T',n,items)){ hqSkipView(view,at); return text("?",hvUnknown++); }
	at=k+1;
	string[] cs;
	foreach(j;0..n) cs~=hvSig(items[j],view,at,wit);
	if(n&&cs.all!(x=>x==cs[0])) return text("V(",cs[0],")",n);
	return "T("~cs.join(",")~")";
}
// (`wit`: the witnesses of the unions around, outermost first, as the view counts them: see `printView` in slq2d.
// `vv`: the value whose type the simulator writes this one by, where that is another, as for the components of a
// vector whose type mentions what a union around binds, which it writes by the type of the first, see
// `memberType` in qsim.d.)
private void hvPutView(HV v,string view,ref size_t at,HV[] wit,bool hasVV=false,HV vv=HV.init){
	import std.algorithm : all;
	// (A value of a union is the pair of the witness and the member: the view is that of the member.)
	if(hasVV){
		while(hvIsUnion(v)) v=v.items[1];
		while(hvIsUnion(vv)){ wit~=vv.items[0]; vv=vv.items[1]; }
	}else while(hvIsUnion(v)){ wit~=v.items[0]; v=v.items[1]; }
	auto src=hasVV?vv:v;
	// (An integer whose width the view says, for a tuple of such: see below.)
	if(view[at]=='W'){ while(view[at]!=':') at++; at++; }
	bool byFirst=false;
	if(view[at]=='F'){ byFirst=true; at++; }
	immutable c=view[at];
	if(c=='.'){ at++; hvPut(v); return; }
	if(c=='V'||c=='A'||c=='v'){
		HV[] items, from;
		size_t len=0;
		immutable start=at;
		if(c=='v'){
			size_t k=at+1;
			while(view[k]!=':') len=10*len+(view[k++]-'0');
			at=k; // (at the colon, as at the letter of the other two)
		}
		if(!hvShaped(v,c,len,items)){ at=start; if(byFirst) at--; hqSkipView(view,at); hvPut(v); return; }
		immutable known=hasVV&&hvShaped(src,c,len,from);
		at++;
		immutable inner=at;
		slqPut("[");
		foreach(j,x;items){
			if(j) slqPut(",");
			at=inner;
			if(byFirst&&(known?from.length:items.length)) hvPutView(x,view,at,wit,true,known?from[0]:items[0]);
			else if(known&&j<from.length) hvPutView(x,view,at,wit,true,from[j]);
			else hvPutView(x,view,at,wit);
		}
		at=inner;
		hqSkipView(view,at);
		slqPut("]");
		return;
	}
	// A tuple. (`Tr`: in a member of a union, whose type has the witness for the variable of the union,
	// components whose types differ only where they mention it have the same type if the types of their values
	// come out the same, see `hvSig`.)
	size_t k=at+2, n=0;
	while(view[k]!=':') n=10*n+(view[k++]-'0');
	HV[] items, from;
	if(!hvShaped(v,'T',n,items)){ hqSkipView(view,at); hvPut(v); return; }
	immutable known=hasVV&&hvShaped(src,'T',n,from);
	if(!known) from=items;
	bool uniform=view[at+1]=='u';
	if(view[at+1]=='r'&&n){
		size_t p=k+1;
		string[] sigs;
		foreach(j;0..n) sigs~=hvSig(from[j],view,p,wit);
		uniform=sigs.all!(x=>x==sigs[0]);
	}
	at=k+1;
	slqPut(uniform?"[":"(");
	foreach(j,x;items){
		if(j) slqPut(",");
		if(known) hvPutView(x,view,at,wit,true,from[j]);
		else hvPutView(x,view,at,wit);
	}
	slqPut(uniform?"]":n==1?",)":")");
}
// The order of `silq --run`: numbers by their values, tuples and arrays by their first components that differ, a shorter one first.
int hvCmp(HV a,HV b){
	static HV[] seq(HV v){
		if(v.k==HK.box){
			if(v.tag==hqArray) return v.items.length==2&&v.items[1].k==HK.box?v.items[1].items:null;
			if(v.tag==hqUnion) return v.items.length==2?seq(v.items[1]):null;
			return v.items;
		}
		return null;
	}
	if(a.k==HK.box&&a.tag==hqUnion&&a.items.length==2) return hvCmp(a.items[1],b);
	if(b.k==HK.box&&b.tag==hqUnion&&b.items.length==2) return hvCmp(a,b.items[1]);
	static bool number(HV v){ return v.k==HK.bool_||v.k==HK.int_||v.k==HK.float_||v.k==HK.box&&(v.tag==hqRational||v.tag==hqComplex); }
	if(number(a)&&number(b)){
		static double re(HV v){
			final switch(v.k){
				case HK.bool_: return v.b;
				case HK.int_: return v.i.small?v.i.val:v.i.big.toLong(); // (exactness below)
				case HK.float_: return v.f;
				case HK.box:
					if(v.tag==hqRational) return cast(double)hvZ(v.items[0]).big.toLong()/cast(double)hvZ(v.items[1]).big.toLong();
					return v.items.length?hvF(v.items[0]):0;
				case HK.null_, HK.func, HK.qtype: return 0;
			}
		}
		if(a.k==HK.int_&&b.k==HK.int_) return a.i<b.i?-1:a.i>b.i?1:0;
		if(a.k==HK.bool_&&b.k==HK.bool_) return a.b<b.b?-1:a.b>b.b?1:0;
		immutable x=re(a), y=re(b);
		return x<y?-1:x>y?1:0;
	}
	auto s=seq(a), t=seq(b);
	if(a.k==HK.box&&b.k==HK.box){
		foreach(j;0..s.length<t.length?s.length:t.length){ auto c=hvCmp(s[j],t[j]); if(c) return c; }
		return s.length<t.length?-1:s.length>t.length?1:0;
	}
	return a.k<b.k?-1:a.k>b.k?1:0;
}

// A number too large for a word, from its digits.
Z hqBigZ(string digits){ return slqBig(digits); }
HV hqHypot3(HV a,HV b,HV c){ static import std.math; return hvFloat(std.math.hypot(hvF(a),hvF(b),hvF(c))); }
// ---- Calls ----
void hqPrint(HV v){
	hpSure();
	hqPrinted++;
	if(slqJsonStream){ slqPut(`{"event":"print","value":`); hvJson(v); slqPut("}\n"); return; }
	hvPut(v);
	slqPut("\n");
}
void hvJson(HV v){
	// (As `--print-format=json-stream` has values: see `toJSON` in Silq's qsim.d.)
	static void number(double x){
		import std.format : format;
		import std.math : isFinite;
		import std.algorithm : canFind;
		if(!isFinite(x)){ slqPut("null"); return; }
		auto s=format("%.18g",x);
		slqPut(s.canFind('.')||s.canFind('e')?s:s~".0");
	}
	static void integer(Z x){
		immutable small=Z(long.min)<=x&&x<=Z(long.max);
		auto s=x.toString();
		slqPut(small?s:'"'~s~'"');
	}
	final switch(v.k){
		case HK.null_: slqPut("[]"); return;
		case HK.bool_: slqPut(v.b?"true":"false"); return;
		case HK.int_: integer(v.i); return;
		case HK.float_: number(v.f); return;
		case HK.func: slqPut(`{"type":"function"}`); return;
		case HK.qtype: slqPut(`{"type":"type"}`); return;
		case HK.box:
			if(v.tag==hqUnion&&v.items.length==2){ hvJson(v.items[1]); return; }
			if(v.tag==hqRational){
				auto n=v.items.length>0?hvZ(v.items[0]):Z(0), d=v.items.length>1?hvZ(v.items[1]):Z(1);
				slqPut(`{"d":"`~d.toString()~`","n":"`~n.toString()~`","type":"rational"}`);
				return;
			}
			if(v.tag==hqComplex){
				slqPut(`{"im":`); number(v.items.length>1?hvF(v.items[1]):0); slqPut(`,"re":`); number(v.items.length>0?hvF(v.items[0]):0); slqPut(`,"type":"complex"}`);
				return;
			}
			if(v.tag==hqRtti||v.tag==hqQfunc){ slqPut(`{"type":"type"}`); return; }
			HV[] items=v.items;
			if(v.tag==hqArray) items=v.items.length==2&&v.items[1].k==HK.box?v.items[1].items:null;
			slqPut("[");
			foreach(j,x;items){ if(j) slqPut(","); hvJson(x); }
			slqPut("]");
			return;
	}
}
void hqArity(string name,size_t c,size_t qc,size_t qi,size_t nc,size_t nqc,size_t nqi){
	if(c!=nc||qc!=nqc||qi!=nqi) slqFail("wrong arguments for "~name);
}
// The builtins that run on the state, by number.
immutable string[] hqBuiltinNames=[
	"qbuiltin.alloc_unit", "qbuiltin.alloc_0", "qbuiltin.alloc_1", "qbuiltin.alloc_bitvec", "qbuiltin.measure_qubit",
	"qbuiltin.measure_bitvec", "qbuiltin.I", "qbuiltin.X", "qbuiltin.Y", "qbuiltin.H", "qbuiltin.rX", "qbuiltin.rY",
	"qbuiltin.phase", "qbuiltin.dup", "qbuiltin.lifted_X", "qbuiltin.lifted_xor", "qbuiltin.lifted_xnor",
	"qbuiltin.pack", "qbuiltin.cat", "qbuiltin.error", "qbuiltin.abort", "silq_builtin.print",
	"silq_builtin.alloc_uint", "silq_builtin.cindex_i", "silq_builtin.cswap_i", "silq_builtin.iaddc",
	"primitive.qfixed.sin", "primitive.qfixed.cos", "primitive.qfixed.asin", "primitive.qfixed.acos",
	"primitive.qfixed.inv", "silq_builtin.iaddq", "silq_builtin.iltc", "silq_builtin.ieqc", "silq_builtin.iltq",
	"silq_builtin.ieqq"
];
// Those that make of qubits that are known others that are.
immutable bool[] hqPlain=(){
	bool[] r;
	foreach(s;hqBuiltinNames){
		bool other=false;
		foreach(x;["qbuiltin.H","qbuiltin.rX","qbuiltin.rY","qbuiltin.phase","qbuiltin.error","qbuiltin.abort","silq_builtin.print"]) other|=s==x;
		r~=!other;
	}
	return r;
}();
uint hqBuiltinId(string name){ foreach(i,s;hqBuiltinNames) if(s==name) return cast(uint)i; return uint.max; }
// A builtin on the state (`rev`: reversed), under the qubits of `ctl`.
void hqBuiltinFull(uint id,string name,bool rev,HV[] c,HQ[] qc,HQ[] qi,ref HV[] rc,ref HQ[] rq,HC ctl){
	rc=null; rq=null;
	enum of(string name)=hqBuiltinId(name);
	void a(size_t nc,size_t nqc,size_t nqi){ hqArity(name,c.length,qc.length,qi.length,nc,nqc,nqi); }
	if(id<hqPlain.length&&hqPlain[id]&&!(ctl&&ctl.err)&&!(rev&&hqIsFixed(name))){
		// What is known is as on classical values, and so is what is made of it.
		bool known=true;
		foreach(ref x;qc) known&=x.form==HQForm.known;
		foreach(ref x;qi) known&=x.form==HQForm.known;
		if(known){
			HB[8] room=void;
			auto all=qc.length+qi.length<=8?room[0..qc.length+qi.length]:new HB[qc.length+qi.length];
			foreach(j,ref x;qc) all[j]=x.bits;
			foreach(j,ref x;qi) all[qc.length+j]=x.bits;
			HB[] got;
			auto before=hbCondition;
			immutable was=hbOnState;
			hbCondition=ctl; hbOnState=true;
			scope(exit){ hbCondition=before; hbOnState=was; }
			hqBuiltinAsCDir(id,name,rev,c,all[0..qc.length],all[qc.length..$],rc,got);
			rq=hqGives(got.length);
			foreach(j,ref x;got) rq[j]=HQ(x);
			return;
		}
	}
	// (A value that is freed has to be this.)
	void is_(HB want){
		if(qi[0].err){ hqDropAll(qi[0],ctl); return; }
		if(!qi[0].t.eq(want.t)) slqFail("mismatching quantum type");
		hqUncopy(HQ(want),0,qi[0],ctl);
		hbDrop(want);
	}
	switch(id){
		case of!"qbuiltin.alloc_unit": a(0,0,rev); if(!rev) rq=hqGives(hqUnit()); return;
		case of!"qbuiltin.alloc_0", of!"qbuiltin.alloc_1": a(0,0,1); is_(hbQubit(id==of!"qbuiltin.alloc_1")); return;
		case of!"qbuiltin.alloc_bitvec":{ a(2,0,1); auto t=hvT(c[0]); is_(hbOfBitvec(t,c[1])); return; }
		case of!"qbuiltin.measure_qubit": if(rev) break; a(0,0,1); rc=[hqMeasureQubit(qi[0])]; return;
		case of!"qbuiltin.measure_bitvec": if(rev) break; a(1,0,1); rc=[hqMeasureBits(qi[0])]; return;
		case of!"qbuiltin.I": a(0,0,1); rq=hqGives(qi[0]); return;
		case of!"qbuiltin.X": a(0,0,1); rq=hqGives(hqGate(qi[0],qX,ctl)); return;
		case of!"qbuiltin.Y": a(0,0,1); rq=hqGives(hqGate(qi[0],qY,ctl)); return;
		case of!"qbuiltin.H": a(0,0,1); rq=hqGives(hqGate(qi[0],qH,ctl)); return;
		case of!"qbuiltin.rX": a(1,0,1); rq=hqGives(hqGate(qi[0],qRotX(rev?-hvF(c[0]):hvF(c[0])),ctl)); return;
		case of!"qbuiltin.rY": a(1,0,1); rq=hqGives(hqGate(qi[0],qRotY(rev?-hvF(c[0]):hvF(c[0])),ctl)); return;
		case of!"qbuiltin.phase": a(1,0,0); hqPhase(rev?-hvF(c[0]):hvF(c[0]),ctl); return;
		case of!"qbuiltin.dup":
			a(0,1,rev);
			if(!rev) rq=hqGives(hqDup(qc[0],ctl));
			else if(qi[0].err||qc[0].err) hqDropAll(qi[0],ctl);
			else{ if(!qi[0].t.eq(qc[0].t)) slqFail("mismatching quantum type"); hqUncopy(qc[0],0,qi[0],ctl); }
			return;
		case of!"qbuiltin.lifted_X":
			a(0,1,rev);
			if(!rev) rq=hqGives(hqLifted!"!p"(qc[0],qc[0],ctl)); else hqUnlift!"!p"(qc[0],qc[0],qi[0],ctl);
			return;
		case of!"qbuiltin.lifted_xor", of!"qbuiltin.lifted_xnor":
			a(0,2,rev);
			if(!rev) rq=hqGives(id==of!"qbuiltin.lifted_xor"?hqLifted!"p!=q"(qc[0],qc[1],ctl):hqLifted!"p==q"(qc[0],qc[1],ctl));
			else if(id==of!"qbuiltin.lifted_xor") hqUnlift!"p!=q"(qc[0],qc[1],qi[0],ctl);
			else hqUnlift!"p==q"(qc[0],qc[1],qi[0],ctl);
			return;
		case of!"qbuiltin.pack":
			if(!rev) rq=hqGives(hqPack(c,qi));
			else{ a(c.length,0,1); rq=hqUnpack(c,qi[0]); }
			return;
		case of!"qbuiltin.cat":
			if(!rev){ a(4,0,2); rq=hqGives(hqCatQ(c[0],c[1],c[2],c[3],qi[0],qi[1])); }
			else{ a(4,0,1); rq=hqUncat(c[0],c[1],c[2],c[3],qi[0]); }
			return;
		case of!"qbuiltin.error":
			a(0,0,rev);
			hqNever(ctl);
			if(!rev) rq=hqGives(HQ(HT.unit,null,true)); else hqDropAll(qi[0],ctl);
			return;
		case of!"qbuiltin.abort": hqAbort("",0);
		case of!"silq_builtin.print": a(1,0,0); hqPrint(c[0]); return;
		case of!"silq_builtin.alloc_uint":{
			a(2,0,1);
			is_(hbUint(hvN(c[0],"negative width"),hvZ(c[1])));
			return;
		}
		case of!"silq_builtin.cindex_i":{
			a(3,1,rev);
			immutable n=hvN(c[0],"negative length"), i=hvN(c[2],"index out of bounds");
			auto t=hvT(c[1]);
			auto arr=qc[0];
			if(!arr.err&&!arr.t.eq(HT.vector(n,t))) slqFail("mismatching quantum type");
			if(i>=n) slqFail("index out of bounds");
			if(!rev) rq=hqGives(arr.err?HQ(t,null,true):hqCopy(arr,i*t.n,t,ctl));
			else if(arr.err||qi[0].err) hqDropAll(qi[0],ctl);
			else{ if(!qi[0].t.eq(t)) slqFail("mismatching quantum type"); hqUncopy(arr,i*t.n,qi[0],ctl); }
			return;
		}
		case of!"silq_builtin.cswap_i":{
			a(3,0,2);
			immutable n=hvN(c[0],"negative length"), i=hvN(c[2],"index out of bounds");
			auto t=hvT(c[1]);
			if(i>=n) slqFail("cswap_i: index out of bounds");
			auto arr=qi[0], item=qi[1];
			if(!arr.err&&!arr.t.eq(HT.vector(n,t))||!item.err&&!item.t.eq(t)) slqFail("mismatching quantum type");
			auto old=HQ(t,null,true);
			immutable whole=arr.err;
			if(!arr.err) old=hqSwapAt(arr,i*t.n,item.err?HQ(hbOfWords(t,hbRoom(t.n))):item);
			rq=hqGives(2);
			if(item.err||whole&&n>1) rq[0]=HQ(HT.vector(n,t),null,true);
			else{ rq[0]=whole?item:arr; rq[0].t=HT.vector(n,t); }
			rq[1]=old;
			return;
		}
		case of!"silq_builtin.iaddc":
			a(2,0,1);
			rq=hqGives(hqAddConst(hvN(c[0],"negative width"),hvZ(c[1]),qi[0],ctl,rev));
			return;
		case of!"primitive.qfixed.sin", of!"primitive.qfixed.cos", of!"primitive.qfixed.asin", of!"primitive.qfixed.acos", of!"primitive.qfixed.inv":
			a(id==of!"primitive.qfixed.inv"?3:2,0,1);
			hqFixedArgs(name,c);
			if(!rev){ rq=hqGives(hqFixedQ(name,c,qi[0],ctl)); return; }
			hqForget(qi[0],ctl); // (what it is is told by the argument, which the caller has)
			rq=hqGives(HQ(hqUintType(hvN(c[0],"number of bits is too large")),null,true));
			return;
		case of!"silq_builtin.iaddq":
			a(1,1,1);
			rq=hqGives(hqAddQ(hvN(c[0],"negative width"),qc[0],qi[0],ctl,rev));
			return;
		case of!"silq_builtin.iltc", of!"silq_builtin.ieqc":{
			a(2,1,rev);
			immutable n=hvN(c[0],"negative width");
			if(!rev) rq=hqGives(hqCompare(id==of!"silq_builtin.iltc",n,qc[0],null,hqUintBits(n,hvZ(c[1])),ctl));
			else hqUncompare(id==of!"silq_builtin.iltc",n,qc[0],null,false,hqUintBits(n,hvZ(c[1])),qi[0],ctl);
			return;
		}
		case of!"silq_builtin.iltq", of!"silq_builtin.ieqq":{
			a(1,2,rev);
			immutable n=hvN(c[0],"negative width");
			if(!rev) rq=hqGives(qc[1].err?HQ(HT.qubit,null,true):hqCompare(id==of!"silq_builtin.iltq",n,qc[0],hqSee(qc[1]),null,ctl));
			else hqUncompare(id==of!"silq_builtin.iltq",n,qc[0],qc[1].err?null:hqSee(qc[1]),qc[1].err,null,qi[0],ctl);
			return;
		}
		default: break;
	}
	slqFail("unsupported call of "~name~(rev?" reversed":""));
}
// The fixed-point functions of Silq's library (`primitive.qfixed.…`, which the
// simulator has and hqir has not), as the simulator computes them (see
// `slqFixed`): `impl(n,x)` and `impl(n,x,c)` of `int_fixed_point_util.slq`, with
// the number of bits of the argument first. As the library declares them, the
// argument of `sin` and `cos` is signed and the result of `asin` and `acos` is.
// The argument is a copy that the caller made (as Silq passes what is `const` in
// the caller to what is not), and goes; in reverse, what goes is the result,
// and the copy that comes back is not made again: the caller takes it back as
// a copy of what it has (an undup), which there is nothing to check for.
bool hqIsFixed(string name){ return name.length>"primitive.qfixed.".length&&name[0.."primitive.qfixed.".length]=="primitive.qfixed."; }
void hqFixedArgs(string name,HV[] c){
	if(name=="primitive.qfixed.inv"&&!(0<=hvF(c[2]))) slqFail("`invQ` argument negative");
}
bool[] hqFixed(string name,HV[] c,const(bool)[] x){
	immutable f=name["primitive.qfixed.".length..$];
	immutable m=hvN(c[0],"number of bits is too large"), n=hvN(c[1],"number of bits is too large");
	if(x.length!=m) slqFail("mismatching quantum type");
	immutable signedIn=f=="sin"||f=="cos";
	Z v;
	if(m<62){
		long w=0;
		foreach(j,b;x) if(b) w|=1L<<j;
		if(signedIn&&m&&x[m-1]) w-=1L<<m;
		v=Z(w);
	}else{
		import std.bigint : BigInt;
		BigInt w=0;
		foreach_reverse(b;x){ w*=2; if(b) w+=1; }
		if(signedIn&&x[m-1]){ BigInt t=1; foreach(j;0..m) t*=2; w-=t; }
		v=Z(w);
	}
	Z r;
	switch(f){
		case "sin": r=slqFixed!"sin"(v,m,true,Z(cast(long)n),false); break;
		case "cos": r=slqFixed!"cos"(v,m,true,Z(cast(long)n),false); break;
		case "asin": r=slqFixed!"asin"(v,m,false,Z(cast(long)n),true); break;
		case "acos": r=slqFixed!"acos"(v,m,false,Z(cast(long)n),true); break;
		case "inv": r=slqFixed!"inv"(v,m,false,Z(cast(long)n),false,R.of(hvF(c[2]))); break;
		default: slqFail("primitive `"~f~"` not supported");
	}
	return hqUintBits(n,r);
}
HQ hqFixedQ(string name,HV[] c,HQ x,HC ctl){
	immutable n=hvN(c[1],"number of bits is too large");
	if(x.err||ctl&&ctl.err){ hqDropAll(x,ctl); return HQ(hqUintType(n),null,true); }
	if(x.t.n!=hvN(c[0],"number of bits is too large")) slqFail("mismatching quantum type");
	auto given_=hqSee(x);
	auto r=new uint[n], from=new uint[given_.length];
	foreach(ref at;r) at=hpNew();
	foreach(j,id;given_) from[j]=hpAt(id);
	auto v=new bool[from.length];
	uint[24] room=void;
	auto conds=hcAnd(ctl,null,room[]);
	if(conds is null){}
	else if(hpKnown(from,v)){ foreach(j,b;hqFixed(name,c,v)) if(b) hpX(r[j],conds); }
	else{
		foreach(at;from) if(qaHas[at]==2) qaPendOut(at);
		auto given=c.dup;
		string what=name; // (and which one of that name)
		foreach(y;given) what~=" "~hvZ(y).toString();
		auto any=new HpAny(what,from,r,(scope const(bool)[] bits,scope bool[] flips){ flips[]=hqFixed(name,given,bits)[]; });
		qaPutWide(conds,(ref const QaWait x)=>cast(QaWide)any);
	}
	hqForget(x,ctl);
	return HQ(hqUintType(n),r,false);
}
// The classical part of a builtin: nothing, but to print.
void hqBuiltinCls(string name,HV[] c,ref HV[] rc){
	rc=null;
	if(name=="silq_builtin.print"){ hqPrint(c[0]); return; }
	if(hqIsFixed(name)){ hqFixedArgs(name,c); return; }
	if(name=="qbuiltin.measure_qubit"||name=="qbuiltin.measure_bitvec") slqFail("bad call of "~name);
	if(name=="qbuiltin.abort") hqAbort("",0);
}
void hqBuiltinAsC(uint id,string name,HV[] c,HB[] qc,HB[] qi,ref HV[] rc,ref HB[] rq){ hqBuiltinAsCDir(id,name,false,c,qc,qi,rc,rq); }
// A builtin on classical values for its qubits.
void hqBuiltinAsCDir(uint id,string name,bool rev,HV[] c,HB[] qc,HB[] qi,ref HV[] rc,ref HB[] rq){
	rc=null; rq=null;
	enum of(string name)=hqBuiltinId(name);
	void a(size_t nc,size_t nqc,size_t nqi){ hqArity(name,c.length,qc.length,qi.length,nc,nqc,nqi); }
	void is_(ref HB q,HT t){ if(!q.t.eq(t)) slqFail("mismatching quantum type"); }
	// (A qubit of this value: made, or gone.)
	void one(bool b){ if(!rev) rq=hbGives(hbQubit(b)); else{ is_(qi[0],HT.qubit); hbGo(qi[0],hbQubit(b)); } }
	switch(id){
		case of!"qbuiltin.alloc_unit": a(0,0,rev); if(!rev) rq=hbGives(hbUnit()); return;
		case of!"qbuiltin.alloc_0", of!"qbuiltin.alloc_1": a(0,0,rev); one(id==of!"qbuiltin.alloc_1"); return;
		case of!"qbuiltin.alloc_bitvec":{
			a(2,0,rev);
			auto t=hvT(c[0]);
			auto v=hbOfBitvec(t,c[1]);
			if(!rev) rq=hbGives(v); else{ is_(qi[0],t); hbGo(qi[0],v); }
			return;
		}
		case of!"qbuiltin.measure_qubit": if(rev) break; a(0,0,1); rc=[hvBool(hqFollowing?hqKnownOne(hbBit(qi[0])):hbBit(qi[0]))]; return;
		case of!"qbuiltin.measure_bitvec": if(rev) break; a(1,0,1); if(hqFollowing) foreach(b;hbBools(qi[0])) hqKnownOne(b); rc=[hbMeasureBits(qi[0])]; return;
		case of!"qbuiltin.I": a(0,0,1); rq=hbGives(qi[0]); return;
		case of!"qbuiltin.X": a(0,0,1); rq=hbGives(hbFlip(qi[0])); return;
		case of!"qbuiltin.Y": a(0,0,1); if(hqOnlyBits||hbOnState) hqPhase(hbBit(qi[0])?-PI/2:PI/2,hbOnState?hbCondition:null); rq=hbGives(hbFlip(qi[0])); return;
		case of!"qbuiltin.H", of!"qbuiltin.rX", of!"qbuiltin.rY": hbNotClassical(name);
		case of!"qbuiltin.phase": a(1,0,0); if(hqOnlyBits) hqPhase(rev?-hvF(c[0]):hvF(c[0]),null); return;
		case of!"qbuiltin.dup":
			a(0,1,rev);
			if(!rev){ rq=hbGives(qc[0]); hbShare(rq[0]); } else{ is_(qi[0],qc[0].t); hbGo(qi[0],qc[0]); }
			return;
		case of!"qbuiltin.lifted_X": a(0,1,rev); one(!hbBit(qc[0])); return;
		case of!"qbuiltin.lifted_xor": a(0,2,rev); one(hbBit(qc[0])!=hbBit(qc[1])); return;
		case of!"qbuiltin.lifted_xnor": a(0,2,rev); one(hbBit(qc[0])==hbBit(qc[1])); return;
		case of!"qbuiltin.pack":
			if(!rev) rq=hbGives(hbPackCheck(c,qi));
			else{ a(c.length,0,1); rq=hbGives(c.length); hbUnpackCheck(c,qi[0],rq); }
			return;
		case of!"qbuiltin.cat":{
			a(4,0,rev?1:2);
			auto ta=hvT(c[1]), tb=hvT(c[3]);
			auto t=hqCatType(ta,hvN(c[0],"negative length"),tb,hvN(c[2],"negative length"));
			if(!rev){ is_(qi[0],ta); is_(qi[1],tb); rq=hbGives(hbJoin(t,qi[0],qi[1])); }
			else{ is_(qi[0],t); rq=hbGives(2); hbCut(qi[0],ta,tb,rq[0],rq[1]); }
			return;
		}
		case of!"qbuiltin.error": a(0,0,rev); if(hqChecking) slqFail("bad forget"); if(!rev) rq=hbGives(hbUnit()); return;
		case of!"qbuiltin.abort": hqAbort("",0);
		case of!"silq_builtin.print": a(1,0,0); hqPrint(c[0]); return;
		case of!"silq_builtin.alloc_uint":{
			a(2,0,rev);
			auto v=hbUint(hvN(c[0],"negative width"),hvZ(c[1]));
			if(!rev) rq=hbGives(v); else{ is_(qi[0],v.t); hbGo(qi[0],v); }
			return;
		}
		case of!"silq_builtin.cindex_i":{
			a(3,1,rev);
			immutable n=hvN(c[0],"negative length"), i=hvN(c[2],"index out of bounds");
			auto t=hvT(c[1]);
			if(i>=n) slqFail("index out of bounds");
			is_(qc[0],HT.vector(n,t));
			if(!rev) rq=hbGives(hbPart(qc[0],i*t.n,t)); else{ is_(qi[0],t); hbGo(qi[0],qc[0],i*t.n); }
			return;
		}
		case of!"silq_builtin.cswap_i":{
			a(3,0,2);
			immutable n=hvN(c[0],"negative length"), i=hvN(c[2],"index out of bounds");
			auto t=hvT(c[1]);
			if(i>=n) slqFail("cswap_i: index out of bounds");
			is_(qi[0],HT.vector(n,t)); is_(qi[1],t);
			auto old=hbSwap(qi[0],i*t.n,qi[1]);
			rq=hbGives(2);
			rq[0]=qi[0]; rq[1]=old;
			return;
		}
		case of!"silq_builtin.iaddc", of!"silq_builtin.iaddq":{
			immutable q=id==of!"silq_builtin.iaddq";
			a(q?1:2,q,1);
			immutable n=hvN(c[0],"negative width");
			if(qi[0].t.n!=n||q&&qc[0].t.n!=n) slqFail("mismatching quantum type");
			auto k=q?qc[0]:hbUint(n,hvZ(c[1])), r=qi[0];
			if(n<=64) r.w=(rev?r.w-k.w:r.w+k.w)&hbLow(n);
			else{
				auto x=hbWords(r);
				hqWAdd(x,hbWords(k),n,rev);
				hbDrop(r);
				r=hbOfWords(r.t,x);
			}
			rq=hbGives(r);
			return;
		}
		case of!"silq_builtin.iltc", of!"silq_builtin.ieqc", of!"silq_builtin.iltq", of!"silq_builtin.ieqq":{
			immutable q=id==of!"silq_builtin.iltq"||id==of!"silq_builtin.ieqq", lt=id==of!"silq_builtin.iltc"||id==of!"silq_builtin.iltq";
			a(q?1:2,q?2:1,rev);
			immutable n=hvN(c[0],"negative width");
			if(qc[0].t.n!=n||q&&qc[1].t.n!=n) slqFail("mismatching quantum type");
			auto y=q?qc[1]:hbUint(n,hvZ(c[1]));
			if(n<=64) one(lt?qc[0].w<y.w:qc[0].w==y.w);
			else{ immutable d=hqWCmp(hbWords(qc[0]),hbWords(y)); one(lt?d<0:d==0); }
			return;
		}
		case of!"primitive.qfixed.sin", of!"primitive.qfixed.cos", of!"primitive.qfixed.asin", of!"primitive.qfixed.acos", of!"primitive.qfixed.inv":
			a(id==of!"primitive.qfixed.inv"?3:2,0,1);
			hqFixedArgs(name,c);
			if(rev) break;
			rq=hbGives(hbOfBools(hqUintType(hvN(c[1],"number of bits is too large")),hqFixed(name,c,hbBools(qi[0]))));
			hbDrop(qi[0]);
			return;
		default: break;
	}
	slqFail("unsupported call of "~name~(rev?" reversed":"")~" on classical values");
}
// ---- The machine that runs programs of HQIR ----
// slq2d lowers each function of the program, in each way in which it is
// called, to the words of a function of this machine (see `Lowering` in
// slq2d's hqir2d.d), and the program to the words of all of them; this reads
// them and runs `main`. A statement is its kind and flags, its length, the
// facts of its condition (register·2 + value), classical and quantum, its
// registers: classical arguments, quantum ones that it reads and that it
// takes, classical and quantum results; then what its kind needs.
struct VFn{
	string name;
	VKind kind;
	VMode mode;
	bool rev;            // of a builtin: called reversed
	bool memo;           // of a classical part that does not print: what it gives for the same arguments is remembered
	bool loop;           // it is a loop of the Silq program
	ubyte native;        // a function that the machine does itself where it can (`HqNative`; then `rev` as well)
	string msg;          // of a builtin: which; of one that fails: what it says
	uint ncregs, nqregs, nsaves;
	const(uint)[] cargs, qcargs, qins, qouts, crets;
	bool retC;           // whether it gives back its classical results
	const(uint)[] argOwn, retOwn; // (see `owned` in the translator)
	const(uint)[] code;
	VS[] stated;         // its statements, taken out of the words when it is first called, but
	VC[] fixed;          // for the constants that it has in any case
	bool read;           // (they are taken out)
}
struct VC{ uint r; HV v; }
__gshared VFn[] hqVFns;
__gshared string[] hqVStrs;
__gshared uint[] hqVIds; // of those that name a builtin that runs on the state: its number
__gshared HV[] hqVLits;
__gshared Z[] hqVZs;
__gshared uint[] hqVTags;
__gshared uint hqVMain, hqVPrint;
__gshared bool hqVMainQ, hqVMainBits, hqVJson;
__gshared string hqVView;
// What a function value can be: a function of the program, each way in which it can be called (its lowered function, or none).
struct HF{ string name; uint[7] v; }
__gshared HF[] hqFns;
HF* hqFnOf(HV f){ if(f.k!=HK.func) hqWrong("func",f); return &hqFns[f.tag]; }
uint hqWay(HV f,int variant){
	immutable r=hqFnOf(f).v[variant];
	if(r==vmNone) slqFail("slq2d: a function value called in a way that was not lowered; this is a bug in slq2d");
	return r;
}
// (`how`: 0 the function as it is, for a call that measures; 1 its quantum part; 2 the reverse of that.)
void hqCallFull(HV f,HV[] c,HQ[] qc,HQ[] qi,ref HV[] rc,ref HQ[] rq,HC ctl,int how){ hqVmFull(hqWay(f,how==2?2:how==1?1:0),f.items~c,qc,qi,rc,rq,ctl); }
void hqCallCls(HV f,HV[] c,ref HV[] rc){ hqVmCls(hqWay(f,3),f.items~c,rc); }
void hqCallAsC(HV f,HV[] c,HB[] qc,HB[] qi,ref HV[] rc,ref HB[] rq){ hqVmBits(hqWay(f,4),f.items~c,qc,qi,rc,rq); }
void hqCallAsCRev(HV f,HV[] c,HB[] qc,HB[] qi,ref HV[] rc,ref HB[] rq,int how){ hqVmBits(hqWay(f,how==2?6:how==1?5:4),f.items~c,qc,qi,rc,rq); }

// Reads the words of a lowered program.
void hqVmLoad(const(ubyte)[] blob){
	if(blob.length%4) slqFail("slq2d: a lowered program of HQIR that is not whole");
	auto w=new uint[blob.length/4];
	(cast(ubyte[])w)[]=blob[];
	size_t at=0;
	uint next(){ if(at>=w.length) slqFail("slq2d: a lowered program of HQIR that is not whole"); return w[at++]; }
	const(uint)[] list(){ immutable n=next(); if(at+n>w.length) slqFail("slq2d: a lowered program of HQIR that is not whole"); auto r=w[at..at+n]; at+=n; return r; }
	if(next()!=vmMagic||next()!=3) slqFail("slq2d: not a lowered program of HQIR of this version");
	hqVStrs=new string[next()];
	foreach(ref s;hqVStrs){
		immutable n=next();
		immutable words=(n+3)/4;
		s=cast(string)(cast(ubyte[])w[at..at+words])[0..n].idup;
		at+=words;
	}
	hqVIds=new uint[hqVStrs.length];
	foreach(j,s;hqVStrs) hqVIds[j]=hqBuiltinId(s);
	hqVMain=next(); hqVPrint=next(); { immutable fl=next(); hqVMainQ=(fl&1)!=0; hqVMainBits=(fl&2)!=0; } hqVView=hqVStrs[next()]; hqVJson=next()!=0;
	slqPlaces=hqVStrs[next()]; slqLines=hqVStrs[next()]; hqVWheres=list(); slqWhereNow=&hqWhere;
	// (Numbers, each a small one in two words or the digits of a large one.)
	hqVZs=new Z[next()];
	{
		auto zw=list();
		size_t k=0;
		foreach(ref z;hqVZs){
			if(zw[k]==2){ z=Z(cast(long)(zw[k+1]|cast(ulong)zw[k+2]<<32)); k+=3; }
			else{ z=hqBigZ(hqVStrs[zw[k+1]]); k+=2; }
		}
	}
	auto tagNames=list();
	hqVTags=new uint[tagNames.length];
	foreach(j,t;tagNames) hqVTags[j]=hqTag(hqVStrs[t]);
	hqVLits=new HV[next()];
	{
		auto lw=list();
		size_t k=0;
		foreach(ref l;hqVLits) l=hqVmLit(lw,k);
	}
	hqFns=new HF[next()];
	foreach(ref e;hqFns){
		e.name=hqVStrs[next()];
		foreach(ref v;e.v) v=next();
	}
	hqVFns=new VFn[next()];
	foreach(ref f;hqVFns){
		f.name=hqVStrs[next()];
		f.kind=cast(VKind)next(); f.mode=cast(VMode)next();
		{ immutable fl=next(); f.rev=(fl&1)!=0; f.memo=(fl&2)!=0; f.loop=(fl&4)!=0; f.native=cast(ubyte)(fl>>8); }
		f.msg=hqVStrs[next()];
		f.ncregs=next(); f.nqregs=next(); f.nsaves=next();
		f.cargs=list(); f.qcargs=list(); f.qins=list(); f.qouts=list(); f.crets=list();
		f.retC=next()!=0;
		f.argOwn=list(); f.retOwn=list();
		f.code=list();
	}
}
HV hqVmLit(const(uint)[] w,ref size_t k){
	final switch(w[k++]){
		case 0: return HV.init;
		case 1: return hvBool(w[k++]!=0);
		case 2:{ auto r=hvInt(cast(long)(w[k]|cast(ulong)w[k+1]<<32)); k+=2; return r; }
		case 3: return hvInt(hqBigZ(hqVStrs[w[k++]]));
		case 4:{ ulong b=w[k]|cast(ulong)w[k+1]<<32; k+=2; return hvFloat(*cast(double*)&b); }
		case 5:{
			immutable t=hqVTags[w[k]], n=w[k+1];
			k+=2;
			auto items=new HV[n];
			foreach(ref x;items) x=hqVmLit(w,k);
			return hvBox(t,items);
		}
		case 6:{
			immutable fn=w[k], n=w[k+1];
			k+=2;
			auto items=new HV[n];
			foreach(ref x;items) x=hqVmLit(w,k);
			return hvFunc(fn,items);
		}
		case 7: return hvQt(hqVmQt(w,k));
	}
}
HT hqVmQt(const(uint)[] w,ref size_t k){
	final switch(w[k++]){
		case 0: return HT.unit;
		case 1: return HT.qubit;
		case 2:{ immutable n=w[k++]; return HT.vector(n,hqVmQt(w,k)); }
		case 3:{
			auto items=new HT[w[k++]];
			foreach(ref x;items) x=hqVmQt(w,k);
			return HT.tuple(items);
		}
	}
}
// The registers of the functions that run, on stacks: a frame is taken where the last one ends, and
// given back, cleared, when the function returns. (Parts are never moved: a frame that does not fit
// is in a part after it.)
struct HStack(T){
	T[][] parts; // blocks, one after the other
	size_t part; // the one in use
	T* at, end;  // what is free in it
	T[] take(size_t n,out T* mark){
		mark=at;
		if(n>end-at) return further(n);
		auto r=at[0..n];
		at+=n;
		return r;
	}
	void give(T[] r,T* mark){
		r[]=T.init;
		if(part) while(part&&!(parts[part].ptr<=mark&&mark<=end)){ part--; end=parts[part].ptr+parts[part].length; }
		at=mark is null?parts.length?parts[0].ptr:null:mark;
	}
	private T[] further(size_t n){
		if(parts.length) part++;
		if(part==parts.length) parts~=new T[n>(1<<16)?n:1<<16];
		else if(parts[part].length<n) parts[part]=new T[n];
		at=parts[part].ptr; end=at+parts[part].length;
		auto r=at[0..n];
		at+=n;
		return r;
	}
}
__gshared HStack!HV hqCStack;
__gshared HStack!HQ hqQStack;
__gshared HStack!HB hqBStack;
__gshared HStack!(HQ[]) hqSQStack;
__gshared HStack!(HB[]) hqSBStack;
// The functions on the state, on classical values for the qubits, and on what is classical alone.
void hqVmFull(uint fi,HV[] c,HQ[] qc,HQ[] qi,ref HV[] cr,ref HQ[] qr,HC ctl){
	auto f=&hqVFns[fi];
	final switch(f.kind){
		case VKind.builtin: hqBuiltinFull(hqBuiltinId(f.msg),f.msg,f.rev,c,qc,qi,cr,qr,ctl); return;
		case VKind.fails: slqFail(f.msg);
		case VKind.code: break;
	}
	if(f.mode!=VMode.state) slqFail("slq2d: a function called on the state that is lowered for another; this is a bug in slq2d");
	HV* m0; HQ* m1; HQ[]* m2;
	auto cv=hqCStack.take(f.ncregs,m0); scope(exit) hqCStack.give(cv,m0);
	auto qv=hqQStack.take(f.nqregs,m1); scope(exit) hqQStack.give(qv,m1);
	auto sv=hqSQStack.take(f.nsaves,m2); scope(exit) hqSQStack.give(sv,m2);
	hqVmArgs(f,c,qc.length,qi.length,cv);
	foreach(j,r;f.qcargs) qv[r]=qc[j];
	foreach(j,r;f.qins) qv[r]=qi[j];
	hqVmRun!(VMode.state)(f,cv,qv,sv,ctl,fi);
	cr=hqVmResults(f,cv);
	qr=new HQ[f.qouts.length];
	foreach(j,r;f.qouts) qr[j]=qv[r];
}
// A call on classical values (without qubits for arguments or results) as the whole function, on a state of
// one row of its own: the state that is there waits meanwhile.
void hqAsCOnState(uint fi,HV[] c,ref HV[] cr){
	qaQueueOut(); // (what waits there is for its rows)
	auto places=hpStow();
	auto waiting=qStow();
	qGrow(qBuf,qBytes,16);
	qN=1; qN0=1; qA[0]=Amp(1.0,0.0); qPhantom=false; qPoisoned=false;
	qScale=[Amp(1,0),Amp(1,0)]; qGhost=false; qLazy.on=false; qPaired=false; qFullLost();
	hpBegin();
	scope(exit){ auto t=qStow(); qGive(t.buf,t.bytes); qInstall(waiting); hpInstall(places); }
	HQ[] qr;
	hpRun(fi,c,cr,qr);
	if(qr.length) slqFail("slq2d: a call on classical values that gives qubits back; this is a bug in slq2d");
}
// What the words of the rows hold leaves with them, and comes back.
struct HpKept{
	uint qubits; Col[] words; ulong[] not, reads, writes, maskOf, valueOf, fixed, fill, must, may, lose, free, left;
	uint[] last; ulong[] askedAt; QaDef[] defs; ulong[] time; ushort[] counts, readBy; QaM[] pend; ubyte[] has; uint[] held; size_t low;
	HpCopy[] copies; uint copied, spare; uint[] first; uint no, yes;
}
HpKept hpStow(){
	return HpKept(qaQubits,qaWords,qaNot,qaReads,qaWrites,qaMaskOf,qaValueOf,qaFixed,qaFill,qaMust,qaMay,qaLose,hpFree,hpLeft,qaLast,qaAskedAt,qaDefs,qaTime,qaCounts,qaReadBy,qaPend,qaHas,hpHeld,hpLow,hpCopies,hpCopied,hpSpare,hpFirst,hpNo,hpYes);
}
void hpInstall(ref HpKept k){
	qaQueued=0; qaCondsUsed=0; qaChecks=0; qaLoses=qaEnds=false; qaGoneSteps=qaFactorsIn=0;
	qaQubits=k.qubits; qaWords=k.words; qaNot=k.not; qaReads=k.reads; qaWrites=k.writes; qaMaskOf=k.maskOf; qaValueOf=k.valueOf; qaFixed=k.fixed; qaFill=k.fill;
	qaMust=k.must; qaMay=k.may; qaLose=k.lose; hpFree=k.free; hpLeft=k.left;
	qaLast=k.last; qaAskedAt=k.askedAt; qaDefs=k.defs; qaTime=k.time; qaCounts=k.counts; qaReadBy=k.readBy; qaPend=k.pend; qaHas=k.has; hpHeld=k.held; hpLow=k.low;
	hpCopies=k.copies; hpCopied=k.copied; hpSpare=k.spare; hpFirst=k.first; hpNo=k.no; hpYes=k.yes;
	if(qaConds.length<8*qaWords.length+8192) qaConds.length=16*qaWords.length+8192;
	if(hqVWheres.length&&qaEndWhere.length<qaDefs.length) qaEndWhere.length=qaDefs.length;
}
// ---- A circuit that a program became ----
// `--match-silq` and `--match-hqir` for a program of OpenQASM that `hqir --qasm` made: its first qubits hold the quantum results of
// `main`, one after the other. The classical ones are not in it, but only what it measured on the way. So `main` runs once more,
// and what it measures is what the circuit found.
//
// Not all of it need be measured in the circuit: hqir leaves out a qubit where it knows what it is, from the program or from what
// the gates do, as for `H(H(0))`. But one that can be either is open in both. So `main` runs on a state, where a qubit that is the
// same in all rows is that, and one that is open is what the next one was that was open in the circuit. All of these have to be
// used up then.
//
// Where the state is large, it is tried first without one (`qaStateless`): a gate leaves a qubit of which nothing is known then, and
// one that is measured takes the next outcome of all of them, if it is not known what it is, or in any case (`hqEach`). hqir knows
// what the program says before it runs: so what depends on an outcome is not known here (`HV.told`, `hqLoose`), though the machine
// could tell what it is.
__gshared bool hqFollowing, hqEach, hqLooseBits;
__gshared bool hqTold; // of what is measured now, something is an outcome
__gshared size_t hqToldAt;
final class HqUnlike: SlqError{ this(){ super("the circuit is another one"); } }
bool hqOutcome(){
	if(hqToldAt==qaOutcomes.length) throw new HqUnlike;
	return qaOutcomes[hqToldAt++];
}
bool hqNextOutcome(bool same,bool v,double one){
	if(same) return v;
	while(hqToldAt<qaOutcomes.length&&!qaOpens[hqToldAt]) hqToldAt++;
	return hqOutcome();
}
bool hqKnownOne(bool v){
	if(qaStateless&&(hqEach||hqLooseBits)){ if(hqOutcome()!=v) throw new HqUnlike; hqTold=true; }
	return v;
}
// The same value, of which nothing is known.
HQ hqLoose(HQ q,HC h){
	if(q.err||!q.t.n) return q;
	if(q.form==HQForm.tree){
		auto parts=hqOpen(q);
		auto r=new HQ[parts.length];
		foreach(j,ref p;parts) r[j]=hqLoose(p,h);
		return hqOf(q.t,r);
	}
	if(q.form==HQForm.known&&q.t.n>hqSmall) return hqLoose(hqPieces(q),h);
	return HQ(q.t,hqReal(q,h),false,q.lent);
}
// Runs `main` along with the circuit that has run, and gives the places of its first qubits.
uint[] hqFollow(ref HV[] cr,ref HQ[] qr){
	qaSettle();
	if(qOwed||qDense) qPay();
	qReal();
	auto at=qaAt.dup;
	auto places=hpStow();
	auto waiting=qStow();
	immutable outer=slqGhost;
	bool found=false;
	// (What it prints is only seen of the run that is the one.)
	immutable captured=slqCapture;
	auto before=slqBuf;
	scope(exit) slqCapture=captured;
	SlqError failed=null;
	immutable large=qN>1<<18||qaMostRows>1<<18;
	foreach(way;large?[1,2,0]:[0,1,2]){
		slqCapture=true; slqBuf=null;
		qGrow(qBuf,qBytes,16);
		qN=1; qN0=1; qA[0]=Amp(1.0,0.0); qPhantom=false; qPoisoned=false;
		qScale=[Amp(1,0),Amp(1,0)]; qGhost=false; qLazy.on=false; qPaired=false; qFullLost();
		hpBegin();
		hqFollowing=true; qaStateless=way!=0; hqEach=way==2; hqLooseBits=false; hqToldAt=0;
		if(!qaStateless) qaNext=&hqNextOutcome;
		scope(exit){ qaStateless=hqFollowing=false; qaNext=null; auto t=qStow(); qGive(t.buf,t.bytes); }
		try{
			if(hqVMainBits) hpRunBits(hqVMain,cr,qr); else hpRun(hqVMain,null,cr,qr);
			if(!qaStateless) while(hqToldAt<qaOutcomes.length&&!qaOpens[hqToldAt]) hqToldAt++;
			found=hqToldAt==qaOutcomes.length;
		}catch(HqUnlike e) slqGhost=outer;
		catch(SlqError e){ slqGhost=outer; if(failed is null) failed=e; } // (with other outcomes than it had, or as the program does)
		if(found) break;
	}
	qInstall(waiting); hpInstall(places);
	auto printed=slqBuf;
	slqBuf=before; slqCapture=captured;
	import std.conv : text;
	if(!found&&failed !is null) throw failed;
	if(!found) slqFail(text("the classical results cannot be told from the ",qaOutcomes.length," outcomes of the circuit: the program has another number of them, or others"));
	slqPut(cast(string)printed);
	size_t n=0;
	foreach(ref q;qr) n+=q.err?0:q.t.n;
	if(n>at.length) slqFail(text("the circuit has ",at.length," qubits, and the program gives ",n));
	return at[0..n];
}
// Two programs in one, see `matchedWords` in slq2d's hqir2d.d.
void hqLoadBoth(const(ubyte)[] blob){
	auto n=(cast(const(uint)*)blob.ptr)[0..2];
	size_t at=8;
	foreach(x;(cast(const(uint)*)(blob.ptr+at))[0..n[1]]) qaUntold[x]=true;
	at+=4*n[1];
	qaTelling=true;
	qaLoad(blob[at..at+n[0]]);
	at=(at+n[0]+15)&~size_t(15);
	hqVmLoad(blob[at..$]);
}
// A function from its start to its end: what happened first is what fails, if both a forget and something after it do.
void hpRun(uint fi,HV[] c,ref HV[] cr,ref HQ[] qr){
	try hqVmFull(fi,c,null,null,cr,qr,null);
	catch(SlqError e){ hpSure(); throw e; }
	hpSure();
	if(qChecking){
		qaQueueOut(); hpCheck();
		size_t held=0, had=0;
		foreach(at,n;hpHeld) if(!hpIsAlways(cast(uint)at)) held+=n;
		foreach(ref x;hpCopies[0..hpCopied]) held+=x.held-(x.held&&x.own);
		foreach(ref q;qr) if(!q.err) foreach(id;hqSee(q)) had+=!hpIsAlways(id);
		if(held!=had) slqFail("slq2d: qubits that no value has are not free; this is a bug in slq2d");
	}
}
// The same for a program in which nothing makes a superposition: on the bits of its qubits. (`hqOnlyBits`: they are the state,
// and not what a call on classical values has for its qubits, so that a phase is one of the state.)
__gshared bool hqOnlyBits;
void hpRunBits(uint fi,ref HV[] cr,ref HQ[] qr){
	HB[] got;
	hqOnlyBits=true;
	hqVmBits(fi,null,null,null,cr,got);
	hqOnlyBits=false;
	qr=new HQ[got.length];
	foreach(j,ref x;got) qr[j]=HQ(x);
}
// `circuit_call[f](x…) <- q…`, also `circuit_call_rev`: a function that applies the conditions of its call itself. It is told how
// many qubits these are and whether it is to do the reverse, and has them, 1 where the call is to happen, as its first argument,
// and gives them back: `f(n,rev,x…) <- c,q…`. So it is called without a condition, also for the rows that the call is not for: there it
// changes nothing, and in the places of `q` can be something else, as the other half of a value. That is why its results come
// back to these places. (What it gets of the conditions are copies: it can change them for a while, and other copies are told by them
// in which rows they are.)
void hqCircuit(uint fi,bool value,HV[] c,HQ[] qi,bool rev,ref HQ[] rq,HC k){
	foreach(ref v;qi) if(v.err) slqFail("slq2d: a circuit_call on an error; this is a bug in slq2d");
	if(hcNever(k)){ rq=qi.dup; return; }
	auto mine=new uint[][](qi.length);
	foreach(j,ref v;qi){
		mine[j]=hpKept(hqReal(v,k));
		foreach(id;mine[j]) hpOwn(id);
	}
	void give(){
		rq=new HQ[qi.length];
		foreach(j,ref v;qi) rq[j]=v.t.n?HQ(v.t,mine[j],false):HQ(hbSmall(v.t,0));
	}
	uint[24] room=void;
	auto known=hcAll(k is null?null:k.c,null,room[]);
	if(known is null&&k !is null&&k.c.length){ give(); return; } // (they contradict one another after all)
	auto on=hpKept(known);
	auto ct=HT.vector(on.length,HT.qubit);
	auto args=new HQ[1+qi.length];
	if(on.length){
		auto given=hpArray(on.length);
		foreach(j,u;on){
			if(!(u&qaZero)){ given[j]=hpCopyOf(u,null,false); continue; }
			given[j]=hpNew();
			hpX(given[j],on[j..j+1]);
		}
		args[0]=HQ(ct,given,false,true);
	}else args[0]=HQ(hbSmall(ct,0));
	foreach(j,ref v;qi){ args[1+j]=v.t.n?HQ(v.t,hpKept(mine[j]),false):HQ(hbSmall(v.t,0)); hqHold(args[1+j]); }
	HV[] cr; HQ[] got;
	if(value) hqCallFull(c[0],[hvInt(Z(on.length)),hvBool(rev)]~c[1..$],null,args,cr,got,null,0);
	else hqVmFull(fi,[hvInt(Z(on.length)),hvBool(rev)]~c,null,args,cr,got,null);
	if(cr.length||got.length!=args.length) slqFail("Circuit function returned incompatible result count");
	foreach(j,ref v;got) if(v.err) slqFail("Bad forget in circuit function");
	if(!got[0].t.eq(ct)) slqFail("Circuit function returned incompatible control type");
	uint[uint] moved; // what was at a place before a result came there: where that is now
	uint[] done;
	foreach(j,ref v;got[1..$]){
		if(!v.t.eq(qi[j].t)) slqFail("Circuit function returned incompatible qtype");
		foreach(i,id;hqReal(v,null)){
			immutable to=hpAt(mine[j][i]), its=hpOwn(id);
			done~=id;
			uint at=its;
			if(auto p=its in moved){ at=*p; moved.remove(its); }
			if(at==to) continue;
			immutable uint[1] a=[at], b=[to];
			hpX(at,b[]); hpX(to,a[]); hpX(at,b[]);
			moved[to]=at;
		}
	}
	foreach(j,id;hqReal(got[0],null)){
		if(hpLent(id)&&hpAt(id)==on[j]){ hpReturn(id); continue; }
		uint at=hpOwn(id);
		if(auto p=at in moved) at=*p;
		hpX(at,on[j..j+1]);
		done~=id;
	}
	foreach(id;done){ if(hpHolds(id)>1) hpHolds(id)--; else hpClear(hpEnds(id)); }
	give();
}
// The same where a program has one basis state, or on classical values: there is no condition left then that a qubit decides.
void hqCircuitOnBits(uint fi,bool value,HV[] c,HB[] qi,bool rev,ref HB[] rq){
	HV[] cr; HB[] got;
	auto args=[hbSmall(HT.unit,0)]~qi;
	if(value) hqCallAsC(c[0],[hvInt(Z(0)),hvBool(rev)]~c[1..$],null,args,cr,got);
	else hqVmBits(fi,[hvInt(Z(0)),hvBool(rev)]~c,null,args,cr,got);
	if(cr.length||got.length!=args.length) slqFail("Circuit function returned incompatible result count");
	rq=got[1..$];
}
void hqVmBits(uint fi,HV[] c,HB[] qc,HB[] qi,ref HV[] cr,ref HB[] qr){
	auto f=&hqVFns[fi];
	final switch(f.kind){
		case VKind.builtin: hqBuiltinAsCDir(hqBuiltinId(f.msg),f.msg,f.rev,c,qc,qi,cr,qr); return;
		case VKind.fails: slqFail(f.msg);
		case VKind.code: break;
	}
	if(f.mode!=VMode.bits) slqFail("slq2d: a function called on classical values for its qubits that is lowered for another; this is a bug in slq2d");
	HV* m0; HB* m1; HB[]* m2;
	auto cv=hqCStack.take(f.ncregs,m0); scope(exit) hqCStack.give(cv,m0);
	auto qv=hqBStack.take(f.nqregs,m1); scope(exit) hqBStack.give(qv,m1);
	auto sv=hqSBStack.take(f.nsaves,m2); scope(exit) hqSBStack.give(sv,m2);
	hqVmArgs(f,c,qc.length,qi.length,cv);
	foreach(j,r;f.qcargs) qv[r]=qc[j];
	foreach(j,r;f.qins) qv[r]=qi[j];
	hqVmRun!(VMode.bits)(f,cv,qv,sv,null,fi);
	cr=hqVmResults(f,cv);
	qr=hbGives(f.qouts.length);
	foreach(j,r;f.qouts) qr[j]=qv[r];
}
void hqVmCls(uint fi,HV[] c,ref HV[] cr){
	auto f=&hqVFns[fi];
	final switch(f.kind){
		case VKind.builtin: hqBuiltinCls(f.msg,c,cr); return;
		case VKind.fails: slqFail(f.msg);
		case VKind.code: break;
	}
	if(f.mode!=VMode.cls) slqFail("slq2d: a classical function that is lowered for another way; this is a bug in slq2d");
	// (Remembered as a call from registers is, see `hqVmClsAt`: a call through a value comes here.)
	size_t h=0;
	if(f.memo){
		h=hqMemoHash(fi,c.length,(size_t j)=>c[j]);
		if(hqFollowing) foreach(ref x;c) if(hvTold(x)){ h=0; break; }
		if(h) if(auto got=hqMemoFind(h,fi,c.length,(size_t j)=>c[j])){ cr=f.retC?got.at[got.args..got.args+got.rets]:null; return; }
	}
	HV* m0;
	auto cv=hqCStack.take(f.ncregs,m0); scope(exit) hqCStack.give(cv,m0);
	hqVmArgs(f,c,0,0,cv);
	HQ[] qv; HQ[][] sv;
	hqVmRun!(VMode.cls)(f,cv,qv,sv,null,fi);
	cr=hqVmResults(f,cv);
	if(h) hqMemoKeep(h,fi,c,cr);
}
// What classical parts gave for their arguments (see `memo`): a table of chains by a hash of the
// function and the arguments, up to a million entries, then emptied. Only small arguments (up to 256
// values in all) are remembered; numbers that are floats are the same only bit for bit.
// (Arguments and results lie one behind the other in large arrays.)
struct HMemo{ size_t h; HV* at; uint fi, next; ushort args, rets; }
__gshared HMemo[] hqMemo;
__gshared uint[] hqMemoFirst; // by the low bits of the hash: the first entry, plus 1
__gshared size_t hqMemoCount, hqMemoHeld; // entries, and values that they hold
__gshared HV[] hqMemoRoom; // what is free of the last array
__gshared ulong hqMemoHits, hqMemoMisses; // (for the profile)
size_t hvHash(HV v,ref size_t budget){
	if(!budget) return 0;
	budget--;
	size_t h=v.k*0x9E3779B97F4A7C15UL;
	final switch(v.k){
		case HK.null_: return h;
		case HK.bool_: return h^v.b;
		case HK.int_: return h^v.i.toHash();
		case HK.float_: return h^*cast(ulong*)&v.f;
		case HK.box, HK.func:
			h^=v.tag*0x100000001B3UL;
			// (A large one by where its items are: values are not changed in place, so the same items are the
			// same value; another copy of them is another value to the table, which only finds less then.)
			if(v.items.length>64) return h^(cast(size_t)v.items.ptr*0x9E3779B97F4A7C15UL+v.items.length);
			foreach(x;v.items){ h=(h^hvHash(x,budget))*0x100000001B3UL; if(!budget) return 0; }
			return h;
		case HK.qtype: return h^v.qt.hash;
	}
}
bool hvSame(HV a,HV b){
	if(a.k!=b.k) return false;
	final switch(a.k){
		case HK.null_: return true;
		case HK.bool_: return a.b==b.b;
		case HK.int_: return a.i==b.i;
		case HK.float_: return *cast(ulong*)&a.f==*cast(ulong*)&b.f;
		case HK.box, HK.func:
			if(a.tag!=b.tag||a.items.length!=b.items.length) return false;
			if(a.items.ptr is b.items.ptr) return true;
			foreach(j,x;a.items) if(!hvSame(x,b.items[j])) return false;
			return true;
		case HK.qtype: return a.qt.eq(b.qt);
	}
}
// The hash of a call, 0 if its arguments are too large to be remembered.
size_t hqMemoHash(A)(uint fi,size_t n,scope A arg){
	size_t budget=256, h=fi*0xC2B2AE3D27D4EB4FUL+1;
	foreach(j;0..n){ h=(h^hvHash(arg(j),budget))*0x100000001B3UL; if(!budget) return 0; }
	h^=h>>29;
	return h?h:1;
}
// What a call gave that was made before. (`arg`: its arguments, by number.)
HMemo* hqMemoFind(A)(size_t h,uint fi,size_t n,scope A arg){
	if(hqMemoFirst.length) next: for(uint k=hqMemoFirst[h&($-1)];k;k=hqMemo[k-1].next){
		auto e=&hqMemo[k-1];
		if(e.h!=h||e.fi!=fi||e.args!=n) continue;
		foreach(j;0..n) if(!hvSame(arg(j),e.at[j])) continue next;
		if(hqVmProfiling) hqMemoHits++;
		return e;
	}
	if(hqVmProfiling) hqMemoMisses++;
	return null;
}
// (All of it is forgotten when it holds sixteen million values, or a million calls.)
void hqMemoKeep(size_t h,uint fi,const(HV)[] args,const(HV)[] rets){
	immutable n=args.length+rets.length;
	if(args.length>ushort.max||rets.length>ushort.max) return;
	if(hqMemoCount>=1<<20||hqMemoHeld+n>16<<20){ hqMemo=null; hqMemoFirst=null; hqMemoRoom=null; hqMemoCount=hqMemoHeld=0; }
	if(!hqMemoFirst.length) hqMemoFirst=new uint[1<<16];
	if(hqMemoCount==hqMemo.length) hqMemo.length=hqMemoCount?2*hqMemoCount:1024;
	if(hqMemoRoom.length<n) hqMemoRoom=new HV[n>4096?n:4096];
	hqMemoRoom[0..args.length]=cast(HV[])args[]; hqMemoRoom[args.length..n]=cast(HV[])rets[];
	auto first=&hqMemoFirst[h&($-1)];
	hqMemo[hqMemoCount++]=HMemo(h,hqMemoRoom.ptr,fi,*first,cast(ushort)args.length,cast(ushort)rets.length);
	*first=cast(uint)hqMemoCount;
	hqMemoRoom=hqMemoRoom[n..$];
	hqMemoHeld+=n;
}
// A classical call of a lowered function, from the registers of the caller to them.
void hqVmClsAt(uint fi,ref VS s,HV[] callerCv){
	auto args=s.ca, rets=s.crt;
	auto f=&hqVFns[fi];
	ulong mine=s.fl&VFl.owns?hqAllMine(s):0;
	if(f.kind!=VKind.code||f.mode!=VMode.cls){
		HV* m;
		auto c=hqCStack.take(args.length,m); scope(exit) hqCStack.give(c,m);
		foreach(j,r;args) c[j]=callerCv[r];
		HV[] rc;
		hqVmCls(fi,c,rc);
		if(rc.length<rets.length) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
		foreach(j,r;rets) callerCv[r]=rc[j];
		return;
	}
	if(args.length!=f.cargs.length) slqFail("wrong number of classical arguments for "~f.name);
	HV* m0;
	auto cv=hqCStack.take(f.ncregs,m0); scope(exit) hqCStack.give(cv,m0);
	foreach(j,r;f.cargs) cv[r]=callerCv[args[j]];
	size_t h=0;
	if(f.memo){
		h=hqMemoHash(fi,args.length,(size_t j)=>callerCv[args[j]]);
		if(h&&mine){
			// (A large array that nothing else has cannot be there: the table knows it by where it is. The others stay as they are for the table.)
			static bool large(ref const HV v){ if(v.k!=HK.box) return false; if(v.items.length>64) return true; foreach(ref x;v.items) if(x.own&&large(x)) return true; return false; }
			bool any=false;
			foreach(j,r;args) if(j<64&&(mine>>j&1)&&large(callerCv[r])){ any=true; break; }
			if(any) h=0; else mine=0;
		}
		if(hqFollowing) foreach(r;args) if(hvTold(callerCv[r])){ h=0; break; }
		if(h) if(auto got=hqMemoFind(h,fi,args.length,(size_t j)=>callerCv[args[j]])){
			if(rets.length>got.rets) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
			foreach(j,r;rets) callerCv[r]=got.at[got.args+j];
			return;
		}
	}
	HQ[] qv; HQ[][] sv;
	hqGivenOwn=mine;
	hqVmRun!(VMode.cls)(f,cv,qv,sv,null,fi);
	if(!h&&s.fl&VFl.owns) hqAllMade(s,hqGaveOwn);
	if(rets.length&&(!f.retC||f.crets.length<rets.length)) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
	if(h){
		HV* m;
		immutable n=f.retC?f.crets.length:0;
		auto all=hqCStack.take(args.length+n,m); scope(exit) hqCStack.give(all,m);
		foreach(j,r;args) all[j]=callerCv[r];
		foreach(j;0..n) all[args.length+j]=cv[f.crets[j]];
		hqMemoKeep(h,fi,all[0..args.length],all[args.length..$]);
	}
	foreach(j,r;rets) callerCv[r]=cv[f.crets[j]];
}
private void hqVmArgs(VFn* f,HV[] c,size_t nqc,size_t nqi,HV[] cv){
	if(c.length!=f.cargs.length) slqFail("wrong number of classical arguments for "~f.name);
	if(f.mode!=VMode.cls&&(nqc!=f.qcargs.length||nqi!=f.qins.length)) slqFail("wrong number of quantum arguments for "~f.name);
	foreach(j,r;f.cargs) cv[r]=c[j];
}
private HV[] hqVmResults(VFn* f,HV[] cv){
	if(!f.retC) return null;
	auto r=new HV[f.crets.length];
	foreach(j,x;f.crets) r[j]=cv[x];
	return r;
}
// For work on this machine, SLQ_HQ_PROFILE=1: how many statements of each function run, written at the end.
__gshared ulong[] hqVmCounts;
__gshared bool hqVmProfiling;
shared static this(){ import core.stdc.stdlib : getenv; auto e=getenv("SLQ_HQ_PROFILE"); hqVmProfiling=e !is null; if(e !is null&&e[0]>'1'&&e[1]) hqVmNextDump=1UL<<((e[0]-'0')*10+e[1]-'0')%64; }
__gshared ulong hqVmVisits, hqVmNextDump=1UL<<28; // (SLQ_HQ_PROFILE=20: also after 2^20 statements, and each time that there are twice as many)
__gshared ulong[ulong] hqVmCalls; // (caller·2^32 + callee: how often)
__gshared ulong[ulong] hqVmKinds; // (what kinds of statements ran, those whose conditions hold)
private void hqVmRan(ref VS s){
	ulong key=s.op;
	if(s.op==VOp.cb) key|=cast(ulong)s.aux<<8;
	else if(s.op==VOp.callCls||s.op==VOp.callAsC||s.op==VOp.callQ) key|=cast(ulong)s.aux<<8|(s.aux==VTarget.builtin?(cast(ulong)s.more[0]<<32|cast(ulong)(s.more[2]!=0)<<24):0);
	hqVmKinds[key]++;
}
__gshared uint hqVmCur=uint.max;
__gshared uint[] hqVmStack; // (the functions that are running, the first first)
shared static ~this(){ if(hqVmProfiling) hqVmDump(); }
void hqVmDump(){
	import core.stdc.stdio : fprintf, stderr;
	import std.algorithm : sort;
	size_t[] order;
	foreach(i,n;hqVmCounts) if(n) order~=i;
	order.sort!((a,b)=>hqVmCounts[a]>hqVmCounts[b]);
	ulong total=0; foreach(n;hqVmCounts) total+=n;
	fprintf(stderr,"statements: %llu\n",total);
	{
		import core.memory : GC;
		auto g=GC.stats;
		fprintf(stderr,"memory: %llu MB in use, %llu MB free; remembered: %llu calls with %llu values, asked for %llu times and not there %llu times\n",
			cast(ulong)g.usedSize>>20,cast(ulong)g.freeSize>>20,cast(ulong)hqMemoCount,cast(ulong)hqMemoHeld,hqMemoHits+hqMemoMisses,hqMemoMisses);
	}
	foreach(i;order[0..order.length<40?order.length:40]) fprintf(stderr,"%12llu %.*s (%d)\n",hqVmCounts[i],cast(int)hqVFns[i].name.length,hqVFns[i].name.ptr,cast(int)hqVFns[i].mode);
	// (Which calls, from where: of the forty that are made most.)
	ulong[] keys=hqVmCalls.keys;
	keys.sort!((a,b)=>hqVmCalls[a]>hqVmCalls[b]);
	// (First those into a classical part from what is not one.)
	ulong[] into;
	foreach(key;keys){ immutable from=cast(uint)(key>>32), to=cast(uint)key; if(hqVFns[to].mode==VMode.cls&&(from==uint.max||hqVFns[from].mode!=VMode.cls)) into~=key; }
	fprintf(stderr,"calls into classical parts:\n");
	foreach(key;into[0..into.length<20?into.length:20]){
		immutable from=cast(uint)(key>>32), to=cast(uint)key;
		string name(uint f){ return f==uint.max?"(the program)":hqVFns[f].name; }
		int how(uint f){ return f==uint.max?-1:cast(int)hqVFns[f].mode; }
		fprintf(stderr,"%12llu %.*s (%d) <- %.*s (%d)\n",hqVmCalls[key],cast(int)name(to).length,name(to).ptr,how(to),cast(int)name(from).length,name(from).ptr,how(from));
	}
	ulong[] kinds=hqVmKinds.keys;
	kinds.sort!((a,b)=>hqVmKinds[a]>hqVmKinds[b]);
	fprintf(stderr,"kinds of statements:\n");
	foreach(key;kinds[0..kinds.length<40?kinds.length:40]){
		import std.conv : to;
		immutable op=cast(VOp)(key&0xff);
		string what=to!string(op);
		if(op==VOp.cb) what~=" "~to!string(cast(CB)(key>>8));
		else if(op==VOp.callCls||op==VOp.callAsC||op==VOp.callQ){
			immutable t=cast(VTarget)(key>>8&0xff);
			what~=" "~to!string(t);
			if(t==VTarget.builtin) what~=" "~hqVStrs[cast(size_t)(key>>32)]~(key>>24&1?" (rev)":"");
		}
		fprintf(stderr,"%12llu %.*s\n",hqVmKinds[key],cast(int)what.length,what.ptr);
	}
	// (What is running now: the functions that are, each with how many times it is there in a row.)
	fprintf(stderr,"running:\n");
	for(size_t k=0;k<hqVmStack.length;){
		size_t e=k+1;
		while(e<hqVmStack.length&&hqVmStack[e]==hqVmStack[k]) e++;
		auto f=&hqVFns[hqVmStack[k]];
		fprintf(stderr,"  %.*s (%d) ×%d\n",cast(int)f.name.length,f.name.ptr,cast(int)f.mode,cast(int)(e-k));
		k=e;
	}
	fprintf(stderr,"calls:\n");
	foreach(key;keys[0..keys.length<40?keys.length:40]){
		immutable from=cast(uint)(key>>32), to=cast(uint)key;
		string name(uint f){ return f==uint.max?"(the program)":hqVFns[f].name; }
		int how(uint f){ return f==uint.max?-1:cast(int)hqVFns[f].mode; }
		fprintf(stderr,"%12llu %.*s (%d) <- %.*s (%d)\n",hqVmCalls[key],cast(int)name(to).length,name(to).ptr,how(to),cast(int)name(from).length,name(from).ptr,how(from));
	}
}
// The statements of a function, one after the other.
void hqVmRun(VMode mode,Q)(VFn* f,HV[] cv,Q[] qv,Q[][] sv,HC ctl,uint fi=uint.max){
	immutable outer=hqVmCur;
	if(!f.read) hqVmRead(f);
	if(hqVmProfiling&&fi!=uint.max){
		if(hqVmCounts.length<hqVFns.length) hqVmCounts.length=hqVFns.length;
		hqVmCounts[fi]+=f.stated.length;
		hqVmVisits+=f.stated.length;
		hqVmCalls[(cast(ulong)outer<<32)|fi]++;
		hqVmStack~=fi;
		if(hqVmVisits>=hqVmNextDump){ hqVmNextDump*=2; hqVmDump(); }
		hqVmCur=fi;
	}
	HqFrame here=HqFrame(hqFrame,f,0);
	if(immutable given=hqGivenOwn){ hqGivenOwn=0; foreach(j,x;f.argOwn) if(j<64&&x!=255&&(given>>j&1)) here.own|=1UL<<x; }
	hqFrame=&here;
	scope(exit){ if(hqVmProfiling&&fi!=uint.max){ hqVmStack=hqVmStack[0..$-1]; hqVmStack.assumeSafeAppend(); } hqVmCur=outer; hqFrame=here.up; }
	foreach(ref x;f.fixed) cv[x.r]=x.v;
	auto stated=f.stated;
	for(size_t k=0;k<stated.length;){
		auto s=&stated[k];
		here.at=k;
		if(!hqVmHolds!mode(*s,cv,qv,k)) continue;
		if(hqVmProfiling) hqVmRan(*s);
		hqVmStmt!mode(*s,cv,qv,sv,ctl);
		k++;
	}
	ulong gave=0;
	if(here.own) foreach(j,x;f.retOwn) if(j<64&&x!=255&&(here.own>>x&1)) gave|=1UL<<j;
	hqGaveOwn=gave;
}
void hqVmRead(VFn* f){
	size_t k=0, n=0;
	for(size_t q=0;q<f.code.length;q+=f.code[q+1]) k++;
	auto r=new VS[k];
	foreach(ref s;r){ s=hqVmParse(f.code[n..n+f.code[n+1]]); n+=f.code[n+1]; }
	k=0;
	foreach(ref s;r){
		if(s.op==VOp.lit&&!s.cc.length) f.fixed~=VC(s.crt[0],hqVLits[s.more[0]]);
		else r[k++]=s;
	}
	f.stated=r[0..k];
	// (Where a condition does not hold, it does not for the statements after this one that have it as well.)
	size_t facts=0;
	foreach(ref s;f.stated) facts+=s.cc.length+s.qc.length;
	auto room=new uint[facts];
	foreach_reverse(j,ref s;f.stated){
		immutable m=s.cc.length+s.qc.length;
		auto to=room[$-m..$]; room=room[0..$-m];
		auto t=j+1<k?&f.stated[j+1]:null;
		foreach(i,ref x;to){
			immutable q=i>=s.cc.length, fact=q?s.qc[i-s.cc.length]:s.cc[i];
			x=cast(uint)(j+1);
			// (Of a whole call the classical part runs, whatever the qubits are.)
			if(t !is null&&!(q&&t.fl&VFl.whole)) foreach(l,y;q?t.qc:t.cc) if(y==fact){ x=t.skip[(q?t.cc.length:0)+l]; break; }
		}
		s.skip=to;
	}
	f.read=true;
}
// The functions that are running, each at one of its statements, the innermost first. (`node`: that as a number, see `hqNode`.)
struct HqFrame{ HqFrame* up; VFn* f; size_t at; size_t nodeAt; ulong nodeTime; uint node; ulong own; }
__gshared HqFrame* hqFrame;
// Arrays that nothing else has (see `owned` in the translator). `HqFrame.own`: which registers have such a one, by the numbers that
// they have for that, 0 to 63: what `box` or `box_replace` has made, or what such a register has handed on when it was asked for
// for the last time. A component of an array that has an array of its own says it itself (`HV.own`).
__gshared ulong hqGivenOwn, hqGaveOwn; // of the arguments and the results of a call, by their places, for the function that it calls and from it
private bool hqMine(ref const VS s,size_t j){ return j<s.given.length&&s.given[j]!=255&&(hqFrame.own>>s.given[j]&1)!=0; }
private void hqMade(ref const VS s,size_t j){ if(j<s.made.length&&s.made[j]!=255) hqFrame.own|=1UL<<s.made[j]; }
private ulong hqAllMine(ref const VS s){
	ulong r=0;
	if(!hqFollowing) foreach(j;0..s.given.length<64?s.given.length:64) if(hqMine(s,j)) r|=1UL<<j;
	return r;
}
private void hqAllMade(ref const VS s,ulong own){ if(own&&!hqFollowing) foreach(j;0..s.made.length<64?s.made.length:64) if(own>>j&1) hqMade(s,j); }
private void hqVmOwned(ref VS s,HV[] cv){
	HV a(size_t j){ return cv[s.ca[j]]; }
	HV r;
	bool own=true;
	switch(cast(CB)s.aux){
		case CB.box:
			auto items=new HV[s.ca.length];
			foreach(j,x;s.ca){ items[j]=cv[x]; items[j].own=hqMine(s,j); }
			r=hvBox(hqVTags[s.more[0]],items);
			break;
		case CB.boxReplace:
			auto v=a(3);
			v.own=hqMine(s,3);
			r=hqReplace(hqVTags[s.more[0]],a(0),a(1),a(2),v,hqMine(s,1));
			break;
		case CB.boxIndex:
			auto b=a(1);
			own=false;
			if(hqMine(s,1)&&b.k==HK.box){
				auto i=hvZ(a(2));
				if(i>=Z(0)&&i<Z(cast(long)b.items.length)) own=b.items[cast(size_t)i.toLong()].own;
			}
			r=hqIndex(hqVTags[s.more[0]],a(0),b,a(2));
			break;
		case CB.boxSlice:
			own=hqMine(s,1);
			goto default;
		case CB.boxCat:
			// (What goes on behind the first one's items is that one.)
			own=s.ca.length>1&&hqMine(s,1)&&a(1).k==HK.box&&a(1).items.length;
			r=hqVmBuiltin(CB.boxCat,s.more,s.ca,cv);
			if(own) foreach(ref x;r.items[a(1).items.length..$]) x.own=false;
			break;
		default:
			if(s.aux!=CB.boxSlice) own=false;
			r=hqVmBuiltin(cast(CB)s.aux,s.more,s.ca,cv);
			break;
	}
	cv[s.crt[0]]=r;
	if(own) hqMade(s,0);
}
// Where the program was at a check that waits: a statement, and the call that its function was running for.
struct HqNode{ uint up; uint where; bool loop; }
__gshared HqNode[] hqNodes=[HqNode.init];
__gshared ulong hqNodeTime=1;
uint hqNode(){
	// (Down from the first of the functions around that has its number already: a loop can be a million calls deep.)
	static HqFrame*[] way;
	size_t n=0;
	auto h=hqFrame;
	for(;h&&(h.nodeTime!=hqNodeTime||h.nodeAt!=h.at);h=h.up){
		if(n==way.length) way.length=way.length?2*way.length:64;
		way[n++]=h;
	}
	uint last=h?h.node:0;
	while(n){
		h=way[--n];
		hqNodes~=HqNode(last,h.f.stated[h.at].where,h.f.loop);
		last=h.node=cast(uint)(hqNodes.length-1);
		h.nodeAt=h.at; h.nodeTime=hqNodeTime;
	}
	return last;
}
__gshared const(uint)[] hqVWheres;
// Where something fails: in the Silq file, as far as the HQIR has the places, with the calls that it happened in, and in the
// words of the simulator, if it is a function of Silq's library that says so.
void hqWhere(SlqError e){
	uint[] places;
	uint says;
	bool loop=false;
	void one(uint at,bool isLoop){
		if(at) foreach(k;0..hqVWheres[at-1]){
			if(!k&&loop) continue;
			immutable said=hqVWheres[at+2*k], place=hqVWheres[at+2*k+1];
			if(place) places~=place;
			else if(!places.length&&hqVStrs[said].length) says=said;
		}
		loop=isLoop;
	}
	// (Where the program was at a check that has waited.)
	if(immutable then=qaFailedAt){ qaFailedAt=0; for(uint k=then;k;k=hqNodes[k].up) one(hqNodes[k].where,hqNodes[k].loop); }
	else for(auto h=hqFrame;h;h=h.up) one(h.f.stated[h.at].where,h.f.loop);
	// (Whether an array has a component is asked first, as in the simulator, and whether the index is one of them for each basis state.)
	if(says&&e.msg=="bad forget"&&hqVStrs[says]=="array index out of bounds") e.msg="index out of bounds";
	else if(says&&(e.msg=="Aborted"||e.msg=="bad forget")) e.msg=hqVStrs[says];
	if(places.length){ e.at=places[0]; e.calls=places[1..$]; }
	else if(!slqPlaces.length) e.hint="note: this HQIR has no places in a Silq file; `hqir` keeps them with `--no-strip`\n";
	e.traced=true;
}
private struct VS{
	VOp op; uint fl, aux, where;
	const(uint)[] cc, qc, ca, qca, qia, crt, qrt, more, given, made;
	const(uint)[] skip; // for each of its conditions, `cc` and then `qc`: which statement is next if that does not hold
}
private VS hqVmParse(const(uint)[] s){
	VS r;
	r.op=cast(VOp)(s[0]&0xff); r.fl=(s[0]>>8)&0xff; r.aux=s[0]>>16; r.where=s[2];
	size_t at=3;
	const(uint)[] list(){ immutable n=s[at]; auto x=s[at+1..at+1+n]; at+=1+n; return x; }
	r.cc=list(); r.qc=list(); r.ca=list(); r.qca=list(); r.qia=list(); r.crt=list(); r.qrt=list();
	if(r.fl&VFl.owns){ r.given=list(); r.made=list(); }
	r.more=s[at..$];
	return r;
}
// Whether the conditions of a statement hold: the classical ones, and on classical values for the qubits the others as well. If not,
// `next` is the statement where the program goes on.
pragma(inline,true) private bool hqVmHolds(VMode mode,Q)(ref VS s,HV[] cv,Q[] qv,ref size_t next){
	foreach(j,x;s.cc) if(hvB(cv[x>>1])!=((x&1)!=0)){ next=s.skip[j]; return false; }
	static if(mode==VMode.bits) foreach(j,x;s.qc) if(hbBit(qv[x>>1])!=((x&1)!=0)){ next=s.skip[s.cc.length+j]; if(s.fl&VFl.whole) hqVmWholeCls(s,cv); return false; }
	return true;
}
private void hqVmStmt(VMode mode,Q)(ref VS s,HV[] cv,Q[] qv,Q[][] sv,HC ctl){
	// On the state, the quantum part makes the control: the rows where its qubits are what it says.
	static if(mode==VMode.state){
		HC k=s.qc.length?hcFor(ctl,s.qc,qv):ctl;
		scope(exit) if(k!is ctl) hcDone(k);
		if(s.fl&VFl.errPath){
			// (A qubit of the condition, or a value that the statement only reads, that is an error: as in hqir,
			// what it would take goes as an error, and what it would make is one.)
			bool err=s.qc.length&&k.err;
			foreach(r;s.qca) err|=qv[r].err;
			// (Nor is there anything to do where no row can be, as in a block whose condition is known not to hold: what
			// the statement would make is not looked at by anything that rows get to.)
			if(hcNever(k)&&(!s.crt.length||s.fl&VFl.whole)) err=true;
			if(err){
				foreach(r;s.qia) hqDropAll(qv[r],k);
				if(s.fl&VFl.whole) hqVmWholeCls(s,cv);
				else if(s.crt.length) slqFail("bad forget with classical condition");
				foreach(r;s.qrt) qv[r]=HQ(HT.unit,null,true);
				return;
			}
		}
	}else HC k=null;
	// The half of a garbage pair that uncomputes checks nothing that goes, in all that it calls.
	static if(mode!=VMode.cls){
		immutable chk=hqChecking;
		if(s.fl&VFl.gin) hqChecking=false;
		scope(exit) hqChecking=chk;
	}
	final switch(s.op){
		case VOp.lit: cv[s.crt[0]]=hqVLits[s.more[0]]; return;
		case VOp.cond:
			immutable which=hvB(cv[s.ca[0]])?2:1;
			cv[s.crt[0]]=cv[s.ca[which]];
			if(hqFollowing){ if(cv[s.ca[0]].told) cv[s.crt[0]]=hvTell(cv[s.crt[0]]); }
			else if(s.fl&VFl.owns&&hqMine(s,which)) hqMade(s,0);
			return;
		case VOp.abort: hqAbort(hqVStrs[s.more[0]],0);
		case VOp.cb:
			if(hqFollowing) hqVmTelling(s,cv);
			else if(s.fl&VFl.owns) hqVmOwned(s,cv);
			else cv[s.crt[0]]=hqVmBuiltin(cast(CB)s.aux,s.more,s.ca,cv);
			return;
		case VOp.csplit:
			static if(mode!=VMode.cls){ if(hvB(cv[s.ca[0]])) qv[s.qrt[1]]=qv[s.qia[0]]; else qv[s.qrt[0]]=qv[s.qia[0]]; }
			return;
		case VOp.cmerge:
			static if(mode!=VMode.cls) qv[s.qrt[0]]=hvB(cv[s.ca[0]])?qv[s.qia[1]]:qv[s.qia[0]];
			static if(mode==VMode.state) if(hqFollowing&&cv[s.ca[0]].told) qv[s.qrt[0]]=hqLoose(qv[s.qrt[0]],k);
			return;
		case VOp.qsplit:
			static if(mode!=VMode.cls){
				auto x=qv[s.qia[0]];
				static if(mode==VMode.state) hqSplit(qv[s.qca[0]],x,k,qv[s.qrt[0]],qv[s.qrt[1]]);
				else{ immutable one=hbBit(qv[s.qca[0]]); qv[s.qrt[one?0:1]]=HB.init; qv[s.qrt[one?1:0]]=x; }
			}
			return;
		case VOp.qmerge:
			static if(mode==VMode.bits) qv[s.qrt[0]]=hbBit(qv[s.qca[0]])?qv[s.qia[1]]:qv[s.qia[0]];
			else static if(mode==VMode.state) qv[s.qrt[0]]=hqMerge(qv[s.qca[0]],qv[s.qia[0]],qv[s.qia[1]],k);
			return;
		case VOp.forget:
			static if(mode==VMode.state) hqForget(qv[s.qia[0]],k); else static if(mode==VMode.bits) hbDrop(qv[s.qia[0]]);
			return;
		case VOp.callCls, VOp.callAsC, VOp.callQ:
			// (Most calls: of a function, from the registers of this one, or of a builtin on bits. The others go through lists of arguments.)
			if(!s.more[3]&&!s.more[4]){
				if(s.op==VOp.callCls&&s.aux==VTarget.fn){ hqVmClsAt(s.more[0],s,cv); return; }
				static if(mode!=VMode.cls) if(s.op==VOp.callQ&&s.more[1]<3){
					if(s.aux==VTarget.fn&&hqVFns[s.more[0]].kind==VKind.code){ hqVmFnAt!mode(s,s.more[0],cv,qv,k); return; }
					static if(mode==VMode.bits) if(s.aux==VTarget.builtin&&!hqFollowing&&s.ca.length<=hqFew&&s.qca.length<=hqFew&&s.qia.length<=hqFew){
						hqVmBuiltinOnBits(s,hqVIds[s.more[0]],hqVStrs[s.more[0]],s.more[2]!=0,cv,qv);
						return;
					}
				}
			}
			hqVmCall!mode(s,cv,qv,sv,k);
			return;
	}
}
// A classical builtin whose arguments can depend on outcomes: its result does then, but for what it only hands on.
private void hqVmTelling(ref VS s,HV[] cv){
	immutable op=cast(CB)s.aux;
	bool any=false;
	foreach(x;s.ca) any|=hvTold(cv[x]);
	auto r=hqVmBuiltin(op,s.more,s.ca,cv);
	if(any) switch(op){
		case CB.box, CB.boxCat, CB.func, CB.boxReverse: break;
		// (Where or how much of it: then any of it could be there.)
		case CB.boxIndex, CB.boxSlice, CB.boxReplace, CB.boxRepeat:{
			bool where=false;
			foreach(x;s.ca) if(cv[x].k==HK.int_&&cv[x].told) where=true;
			if(where) r=hvTell(r);
			break;
		}
		default: r=hvTell(r); break;
	}
	cv[s.crt[0]]=r;
}
// The classical part of a whole call (see `mergeCalls` in slq2d), for where its quantum part does not run.
private void hqVmWholeCls(ref VS s,HV[] cv){
	immutable target=cast(VTarget)s.aux;
	if(target==VTarget.fn){ hqVmClsAt(s.more[5],s,cv); return; }
	auto c=new HV[s.ca.length];
	foreach(j,r;s.ca) c[j]=cv[r];
	HV[] rc;
	hqCallCls(c[0],c[1..$],rc);
	if(rc.length<s.crt.length) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
	foreach(j,r;s.crt) cv[r]=rc[j];
}
// A builtin with few arguments on classical values for its qubits, from the registers and back.
enum hqFew=6;
private void hqVmBuiltinOnBits(ref VS s,uint id,string name,bool rev,HV[] cv,HB[] qv){
	enum of(string name)=hqBuiltinId(name);
	// (Those that a program is full of.)
	if(id==of!"qbuiltin.alloc_unit"&&s.qia.length==rev&&!s.ca.length&&!s.qca.length){ if(!rev) qv[s.qrt[0]]=hbUnit(); return; }
	if(id==of!"qbuiltin.dup"&&!rev&&s.qca.length==1&&!s.qia.length&&!s.ca.length){ auto v=qv[s.qca[0]]; hbShare(v); qv[s.qrt[0]]=v; return; }
	HV[hqFew] c=void; HB[hqFew] qc=void, qi=void;
	foreach(j,r;s.ca) c[j]=cv[r];
	foreach(j,r;s.qca) qc[j]=qv[r];
	foreach(j,r;s.qia) qi[j]=qv[r];
	HV[] rc; HB[] rq;
	hqBuiltinAsCDir(id,name,rev,c[0..s.ca.length],qc[0..s.qca.length],qi[0..s.qia.length],rc,rq);
	if(rc.length<s.crt.length||rq.length<s.qrt.length) slqFail("slq2d: a call that gives back fewer results than it has; this is a bug in slq2d");
	foreach(j,r;s.crt) cv[r]=rc[j];
	foreach(j,r;s.qrt) qv[r]=rq[j];
}
private void hqVmCall(VMode mode,Q)(ref VS s,HV[] cv,Q[] qv,Q[][] sv,HC k){
	immutable target=cast(VTarget)s.aux, what=s.more[0], how=s.more[1], rev=s.more[2]!=0, save=s.more[3], restore=s.more[4];
	static if(mode!=VMode.cls){
		if(restore){
			// (An uncomputation that is not made: see `pairs` in slq2d.)
			foreach(r;s.qia){ static if(mode==VMode.state) hqDropAll(qv[r],k); else hbDrop(qv[r]); }
			auto kept=sv[restore-1];
			if(kept.length<s.qrt.length) slqFail("slq2d: an uncomputation without what its computation kept; this is a bug in slq2d");
			foreach(j,r;s.qrt) qv[r]=kept[j];
			sv[restore-1]=null;
			return;
		}
		if(save){
			auto kept=new Q[s.qia.length];
			foreach(j,r;s.qia){
				kept[j]=qv[r];
				// (What was made of it goes. So that is made of a copy: this one stays where it is.)
				static if(mode==VMode.state) qv[r]=hqDup(qv[r],k); else hbShare(qv[r]);
			}
			sv[save-1]=kept;
		}
	}
	if(s.op==VOp.callCls&&target==VTarget.fn){ hqVmClsAt(what,s,cv); return; }
	static if(mode!=VMode.cls) if(s.op==VOp.callQ&&how<3&&target==VTarget.fn&&hqVFns[what].kind==VKind.code){ hqVmFnAt!mode(s,what,cv,qv,k); return; }
	// (A single argument is given where it is.)
	HV* cm;
	auto c=s.ca.length==1?cv[s.ca[0]..s.ca[0]+1]:hqCStack.take(s.ca.length,cm); scope(exit) if(s.ca.length!=1) hqCStack.give(c,cm);
	if(s.ca.length!=1) foreach(j,r;s.ca) c[j]=cv[r];
	HV[] rc;
	void cres(){
		if(rc.length<s.crt.length) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
		foreach(j,r;s.crt) cv[r]=rc[j];
	}
	void qres(Q[] rq){
		cres();
		if(rq.length<s.qrt.length) slqFail("slq2d: a call that gives back fewer quantum results than it has; this is a bug in slq2d");
		foreach(j,r;s.qrt) qv[r]=rq[j];
	}
	bool told=false;
	if(hqFollowing) foreach(ref x;c) told|=hvTold(x);
	final switch(s.op){
		case VOp.callCls:
			final switch(target){
				case VTarget.indirect: hqCallCls(c[0],c[1..$],rc); break;
				case VTarget.builtin: hqBuiltinCls(hqVStrs[what],c,rc); if(told) foreach(ref x;rc) x=hvTell(x); break;
				case VTarget.fn: hqVmCls(what,c,rc); break;
			}
			cres();
			return;
		case VOp.callAsC:{
			immutable only=hqOnlyBits, loose=hqLooseBits;
			hqOnlyBits=false;
			hqLooseBits|=told;
			scope(exit){ hqOnlyBits=only; hqLooseBits=loose; }
			scope(success) if(told) foreach(r;s.crt) cv[r]=hvTell(cv[r]);
			HB[] qa, qi, rq;
			static if(mode==VMode.bits){
				qa=new HB[s.qca.length]; foreach(j,r;s.qca) qa[j]=qv[r];
				qi=new HB[s.qia.length]; foreach(j,r;s.qia) qi[j]=qv[r];
			}
			final switch(target){
				case VTarget.indirect:
					// (As below, with the whole function that the value is.)
					if(s.more.length>5&&s.more[5]){
						immutable printed=hqPrinted;
						hqTryingBits++;
						try{ hqCallAsC(c[0],c[1..$],qa,qi,rc,rq); hqTryingBits--; }
						catch(HqNotClassical x){
							hqTryingBits--;
							if(hqPrinted!=printed) slqFail("slq2d: unsupported: a call on classical values that prints and then applies "~x.msg);
							rc=null; rq=null;
							hqAsCOnState(hqWay(c[0],0),c[0].items~c[1..$],rc);
						}
						break;
					}
					hqCallAsC(c[0],c[1..$],qa,qi,rc,rq);
					break;
				case VTarget.builtin: hqBuiltinAsC(hqVIds[what],hqVStrs[what],c,qa,qi,rc,rq); break;
				case VTarget.fn:
					// (A function that gets to a gate that makes a superposition, as a QFT does in an adder: run on a
					// state of its own, from the start, if it has printed nothing by then. See `superposes`.)
					if(s.more.length>5&&s.more[5]){
						immutable printed=hqPrinted;
						hqTryingBits++;
						try{ hqVmBits(what,c,qa,qi,rc,rq); hqTryingBits--; }
						catch(HqNotClassical x){
							hqTryingBits--;
							if(hqPrinted!=printed) slqFail("slq2d: unsupported: a call on classical values that prints and then applies "~x.msg);
							rc=null; rq=null;
							hqAsCOnState(s.more[5]-1,c,rc);
						}
						break;
					}
					hqVmBits(what,c,qa,qi,rc,rq);
					break;
			}
			static if(mode==VMode.bits) qres(rq);
			else cres();
			return;
		}
		case VOp.callQ:
			static if(mode==VMode.cls) slqFail("slq2d: a quantum call in the classical part of a function; this is a bug in slq2d");
			else{
				static if(mode==VMode.bits) alias qs=hqBStack; else alias qs=hqQStack;
				Q* am, im;
				auto qa=s.qca.length==1?qv[s.qca[0]..s.qca[0]+1]:qs.take(s.qca.length,am); scope(exit) if(s.qca.length!=1) qs.give(qa,am);
				if(s.qca.length!=1) foreach(j,r;s.qca) qa[j]=qv[r];
				auto qi=s.qia.length==1?qv[s.qia[0]..s.qia[0]+1]:qs.take(s.qia.length,im); scope(exit) if(s.qia.length!=1) qs.give(qi,im);
				if(s.qia.length!=1) foreach(j,r;s.qia) qi[j]=qv[r];
				Q[] rq;
				if(how>=3){
					static if(mode==VMode.bits) hqCircuitOnBits(what,target==VTarget.indirect,c,qi,how==4,rq); else hqCircuit(what,target==VTarget.indirect,c,qi,how==4,rq,k);
					qres(rq);
					return;
				}
				static if(mode==VMode.bits){
					final switch(target){
						case VTarget.indirect: hqCallAsCRev(c[0],c[1..$],qa,qi,rc,rq,how); break;
						case VTarget.builtin: hqBuiltinAsCDir(hqVIds[what],hqVStrs[what],rev,c,qa,qi,rc,rq); break;
						case VTarget.fn: hqVmBits(what,c,qa,qi,rc,rq); break;
					}
				}else{
					final switch(target){
						case VTarget.indirect: hqCallFull(c[0],c[1..$],qa,qi,rc,rq,k,how); break;
						case VTarget.builtin:
							hqBuiltinFull(hqVIds[what],hqVStrs[what],rev,c,qa,qi,rc,rq,k);
							if(told) foreach(ref q;rq) q=hqLoose(q,k);
							break;
						case VTarget.fn: hqVmFull(what,c,qa,qi,rc,rq,k); break;
					}
					qres(rq);
					return;
				}
				qres(rq);
			}
			return;
		case VOp.lit, VOp.cond, VOp.abort, VOp.cb, VOp.csplit, VOp.cmerge, VOp.qsplit, VOp.qmerge, VOp.forget: assert(0);
	}
}
// A call of a lowered function on the state, or on classical values for the qubits, from the registers of the caller to its
// own and back.
private void hqVmFnAt(VMode mode,Q)(ref VS s,uint fi,HV[] cv,Q[] qv,HC k){
	auto f=&hqVFns[fi];
	if(f.mode!=mode) slqFail("slq2d: a function called in another way than it is lowered for; this is a bug in slq2d");
	static if(mode==VMode.bits){ alias qs=hqBStack; alias ss=hqSBStack; }else{ alias qs=hqQStack; alias ss=hqSQStack; }
	if(s.ca.length!=f.cargs.length) slqFail("wrong number of classical arguments for "~f.name);
	if(s.qca.length!=f.qcargs.length||s.qia.length!=f.qins.length) slqFail("wrong number of quantum arguments for "~f.name);
	if(f.native&&s.qrt.length==f.qouts.length){
		static if(mode==VMode.bits){ if(hbNative(f,s,cv,qv)) return; }
		else if(hqNativeQ(f,s,cv,qv,k)){
			if(hqFollowing){
				bool told=false;
				foreach(r;s.ca) told|=hvTold(cv[r]);
				if(told) foreach(r;s.qrt) qv[r]=hqLoose(qv[r],k);
			}
			return;
		}
	}
	HV* m0; Q* m1; Q[]* m2;
	auto c=hqCStack.take(f.ncregs,m0); scope(exit) hqCStack.give(c,m0);
	auto q=qs.take(f.nqregs,m1); scope(exit) qs.give(q,m1);
	auto kept=ss.take(f.nsaves,m2); scope(exit) ss.give(kept,m2);
	foreach(j,r;f.cargs) c[r]=cv[s.ca[j]];
	foreach(j,r;f.qcargs) q[r]=qv[s.qca[j]];
	foreach(j,r;f.qins) q[r]=qv[s.qia[j]];
	if(s.fl&VFl.owns) hqGivenOwn=hqAllMine(s);
	hqVmRun!mode(f,c,q,kept,k,fi);
	if(s.fl&VFl.owns) hqAllMade(s,hqGaveOwn);
	if(s.crt.length&&(!f.retC||f.crets.length<s.crt.length)) slqFail("slq2d: a call that gives back fewer classical results than it has; this is a bug in slq2d");
	if(f.qouts.length<s.qrt.length) slqFail("slq2d: a call that gives back fewer quantum results than it has; this is a bug in slq2d");
	foreach(j,r;s.crt) cv[r]=c[f.crets[j]];
	foreach(j,r;s.qrt) qv[r]=q[f.qouts[j]];
}
// The classical builtins.
HV hqVmBuiltin(CB op,const(uint)[] more,const(uint)[] ca,HV[] cv){
	HV a(size_t i){ return cv[ca[i]]; }
	HV[] all(){ auto r=new HV[ca.length]; foreach(j,x;ca) r[j]=cv[x]; return r; }
	final switch(op){
		case CB.boolXor:{ bool r=false; foreach(x;ca) r^=hvB(cv[x]); return hvBool(r); }
		case CB.intLinear:{
			auto k=hqVZs[more[0]..more[0]+ca.length+1];
			Z r=k[0];
			foreach(j,x;ca) r=r+k[j+1]*hvZ(cv[x]);
			return hvInt(r);
		}
		case CB.intMul:{ Z r=Z(1); foreach(x;ca) r=r*hvZ(cv[x]); return hvInt(r); }
		case CB.intDiv: return hvInt(hqFloorDiv(hvZ(a(0)),hvZ(a(1))));
		case CB.intMod: return hvInt(hqFloorMod(hvZ(a(0)),hvZ(a(1))));
		case CB.intPow: return hvInt(hqPow(hvZ(a(0)),hvZ(a(1))));
		case CB.intGcd: return hvInt(hqGcd(hvZ(a(0)),hvZ(a(1))));
		case CB.intEq: return hvBool(hvZ(a(0))==hvZ(a(1)));
		case CB.intLt: return hvBool(hvZ(a(0))<hvZ(a(1)));
		case CB.intXor:{ Z r=hqVZs[more[0]]; foreach(x;ca) r=hqBits!"^"(r,hvZ(cv[x])); return hvInt(r); }
		case CB.intOr:{ Z r=hqVZs[more[0]]; foreach(x;ca) r=hqBits!"|"(r,hvZ(cv[x])); return hvInt(r); }
		case CB.intAnd:{ Z r=hqVZs[more[0]]; foreach(x;ca) r=hqBits!"&"(r,hvZ(cv[x])); return hvInt(r); }
		case CB.float1:
			switch(more[0]){
				static foreach(j,n;vmFloat1) case j: return hvFloat(hqFloat1!n(a(0)));
				default: assert(0);
			}
		case CB.float2:
			switch(more[0]){
				static foreach(j,n;vmFloat2) case j: return hvFloat(hqFloat2!n(a(0),a(1)));
				default: assert(0);
			}
		case CB.floatHypot3: return hqHypot3(a(0),a(1),a(2));
		case CB.floatFloorInt: return hqFloorInt(a(0));
		case CB.floatCeilInt: return hqCeilInt(a(0));
		case CB.floatNearestEven: return hqNearestEven(a(0));
		case CB.floatFromInt: return hqFromInt(a(0));
		case CB.floatEq: return hvBool(hvF(a(0))==hvF(a(1)));
		case CB.floatLt: return hvBool(hvF(a(0))<hvF(a(1)));
		case CB.box: return hvBox(hqVTags[more[0]],all());
		case CB.boxRepeat: return hqRepeat(hqVTags[more[0]],a(0),a(1));
		case CB.boxCat: return hqCat(hqVTags[more[0]],all());
		case CB.boxIndex: return hqIndex(hqVTags[more[0]],a(0),a(1),a(2));
		case CB.boxReplace: return hqReplace(hqVTags[more[0]],a(0),a(1),a(2),a(3));
		case CB.boxSlice: return hqSlice(hqVTags[more[0]],a(0),a(1),a(2),a(3));
		case CB.boxReverse: return hqReverse(hqVTags[more[0]],a(0),a(1));
		case CB.func: return hqPartial(more[0]==vmNone?-1:cast(int)more[0],all());
		case CB.qtSize: return hqQtSize(a(0));
		case CB.qtDummy: return hqQtDummy(a(0));
		case CB.qtTuple: return hqQtTuple(all());
		case CB.qtVector: return hqQtVector(a(0),a(1));
		case CB.qtArray: return hqQtArray(a(0),a(1));
	}
}

EOD";
