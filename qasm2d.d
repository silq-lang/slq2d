// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

// The OpenQASM frontend of slq2d: programs of OpenQASM 2 and 3, read and
// translated for the runtime of the Silq frontend. Gates, measurements and what
// is done if a bit is set are a table that the runtime goes through, where
// their qubits and angles are known. Everything else, such as arithmetic on
// what was measured, is D code, which goes through pieces of that table. A
// program that is only a table needs no compiler: the same executable runs all
// of them. See README.md.
module qasm2d;

import std.algorithm, std.array, std.range : iota, zip;
import std.conv : to, text;
import std.format : format;
import std.string : startsWith, endsWith, indexOf, stripRight, strip, replace;

// ---- Places and errors ----
final class Source{
	string name, text;
	this(string name,string text){ this.name=name; this.text=text; }
}
struct Pos{
	Source of;
	uint at, len; // in bytes
	Pos upTo(Pos b){ return b.of is of&&b.at>=at?Pos(of,at,b.at+b.len-at):this; }
}
// A place as the runtime has them (see `slqSays`): the file, the line and the column, the line itself, and what marks it.
struct Place{ string where, line, marks; }
Place placeOf(Pos p){
	import std.utf : count;
	if(p.of is null) return Place("(no place)","","^");
	auto t=p.of.text;
	size_t at=min(p.at,t.length), from=at;
	while(from&&t[from-1]!='\n') from--;
	size_t end=at;
	while(end<t.length&&t[end]!='\n') end++;
	uint line=1;
	foreach(c;t[0..from]) if(c=='\n') line++;
	auto text=t[from..end].stripRight;
	string blank;
	foreach(dchar c;t[from..at]) blank~=c=='\t'?"\t":" ";
	immutable to=min(max(at,min(at+p.len,end)),t.length);
	immutable n=count(t[at..to]);
	return Place(format("%s:%s:%s",p.of.name,line,count(t[from..at])),text,blank~"^"~"─".replicate(n?n-1:0));
}
class QasmError: Exception{
	Pos at;
	this(Pos at,string msg){ super(msg); this.at=at; }
	// As the frontend of Silq says it.
	string rendered(bool coloured){
		auto p=placeOf(at);
		if(!coloured) return p.where~": error: "~msg~"\n"~p.line~"\n"~p.marks~"\n";
		immutable k=p.marks.indexOf('^');
		return "\033[1m"~p.where~": \033[31merror: \033[0m\033[1m"~msg~"\033[0m\n"~p.line~"\n"~p.marks[0..k]~"\033[1m\033[32m"~p.marks[k..$]~"\n\033[0m\n";
	}
}
noreturn fail(Pos at,string msg){ throw new QasmError(at,msg); }

// ---- Tokens ----
enum TT: ubyte{ id, integer, real_, imaginary, time, str, op, hardware, line, eof }
struct Token{
	TT t;
	bool big;         // an integer of more than 64 bits
	string s;         // the text (without the quotes, the `$`, or what a line starts with)
	Pos at;
	ulong i;          // of an integer
	double r=0;       // of a number
}
private bool startsName(dchar c){ import std.uni : isAlpha; return c=='_'||(c<128?c>='a'&&c<='z'||c>='A'&&c<='Z':isAlpha(c)); }
private bool inName(dchar c){ return startsName(c)||c>='0'&&c<='9'; }
private bool digitAt(string s,size_t k){ return k<s.length&&s[k]>='0'&&s[k]<='9'; }

struct Lexer{
	Source of;
	size_t i;
	string before;   // the token before
	TT kind=TT.eof;
	this(Source of){ this.of=of; }
	Token make(TT t,size_t from,string s){ Token x; x.t=t; x.s=s; x.at=Pos(of,cast(uint)from,cast(uint)(i-from)); return x; }
	noreturn bad(size_t from,size_t to,string msg){ fail(Pos(of,cast(uint)from,cast(uint)(to-from)),msg); }
	Token next(){
		auto r=read();
		before=r.s; kind=r.t;
		return r;
	}
	private Token read(){
		import std.utf : decode;
		auto source=of.text;
		string restOfLine(){ immutable f=i; while(i<source.length&&source[i]!='\n') i++; return source[f..i].stripRight; }
		// (What `OPENQASM` is followed by is a version and not a number.)
		immutable version_=kind==TT.id&&before=="OPENQASM";
		for(;;){
			if(i>=source.length){ i=source.length; return make(TT.eof,i,null); }
			immutable c=source[i];
			if(c==' '||c=='\t'||c=='\r'||c=='\n'||c=='\v'||c=='\f'){ i++; continue; }
			if(c==0xEF&&source[i..$].startsWith("\uFEFF")){ i+=3; continue; }
			if(c=='/'&&i+1<source.length&&source[i+1]=='/'){ while(i<source.length&&source[i]!='\n') i++; continue; }
			if(c=='/'&&i+1<source.length&&source[i+1]=='*'){
				auto e=source.indexOf("*/",i+2);
				if(e<0) bad(i,i+2,"comment without an end");
				i=e+2;
				continue;
			}
			break;
		}
		immutable c=source[i], from=i;
		if(version_){ while(digitAt(source,i)||i<source.length&&source[i]=='.') i++; if(i>from) return make(TT.real_,from,source[from..i]); }
		if(c=='#'||c=='p') if(source[i..$].startsWith("#pragma")||source[i..$].startsWith("pragma")&&(i+6==source.length||!inName(source[i+6]))){
			i+=c=='#'?7:6;
			auto rest=restOfLine();
			return make(TT.line,from,"pragma"~rest);
		}
		if(c=='#'&&source[i..$].startsWith("#dim")){ i+=4; return make(TT.op,from,"#dim"); }
		if(c=='@'&&(kind==TT.eof||kind==TT.line||kind==TT.op&&(before==";"||before=="{"||before=="}"))&&i+1<source.length&&startsName(source[i+1])){
			auto rest=restOfLine();
			return make(TT.line,from,rest);
		}
		if(digitAt(source,i)||c=='.'&&digitAt(source,i+1)) return number(from);
		if(c=='"'||c=='\''){
			i++;
			while(i<source.length&&source[i]!=c&&source[i]!='\n') i++;
			if(i>=source.length||source[i]=='\n') bad(from,i,"string without an end");
			i++;
			return make(TT.str,from,source[from+1..i-1]);
		}
		if(c=='$'&&digitAt(source,i+1)){
			i++;
			while(digitAt(source,i)) i++;
			return make(TT.hardware,from,source[from+1..i]);
		}
		{
			size_t k=i;
			dchar d=decode(source,k);
			if(startsName(d)){
				do{ i=k; if(i>=source.length) break; d=source[i]; if(d<128) k=i+1; else{ k=i; d=decode(source,k); } }while(inName(d));
				return make(TT.id,from,source[from..i]);
			}
		}
		static immutable ops=["**=","<<=",">>=","**","++","->","==","!=","<=",">=","<<",">>","&&","||","+=","-=","*=","/=","&=","|=","^=","%=",
			"[","]","{","}","(",")",":",";",".",",","=","+","-","*","/","%","|","&","^","@","~","!","<",">"];
		foreach(o;ops) if(source[i]==o[0]&&source[i..$].startsWith(o)){ i+=o.length; return make(TT.op,from,o); }
		size_t k=i;
		decode(source,k);
		bad(i,k,"unexpected character `"~source[i..k]~"`");
	}
	private Token number(size_t from){
		auto source=of.text;
		// Digits can have `_` between them.
		string digits(bool function(char) ok){
			immutable f=i;
			bool plain=true;
			while(i<source.length&&(ok(source[i])||source[i]=='_'&&i>f&&i+1<source.length&&ok(source[i+1]))){ if(source[i]=='_') plain=false; i++; }
			return plain?source[f..i]:source[f..i].replace("_","");
		}
		static bool decimal(char c){ return c>='0'&&c<='9'; }
		Token integer(string s,uint base){
			auto t=make(TT.integer,from,s);
			if(!s.length) bad(from,i,"number without digits");
			foreach(char d;s){
				immutable v=d<='9'?d-'0':(d|32)-'a'+10;
				if(t.i>(ulong.max-v)/base) t.big=true;
				t.i=t.i*base+v;
				t.r=t.r*base+v;
			}
			return t;
		}
		if(source[i]=='0'&&i+1<source.length) switch(source[i+1]){
			case 'x','X': i+=2; return integer(digits((char c)=>c>='0'&&c<='9'||c>='a'&&c<='f'||c>='A'&&c<='F'),16);
			case 'b','B': i+=2; return integer(digits((char c)=>c=='0'||c=='1'),2);
			case 'o','O': i+=2; return integer(digits((char c)=>c>='0'&&c<='7'),8);
			default: break;
		}
		auto s=digits(&decimal);
		bool whole=true;
		if(i<source.length&&source[i]=='.'){ whole=false; i++; s=(s.length?s:"0")~"."; auto d=digits(&decimal); s~=d.length?d:"0"; }
		if(i<source.length&&(source[i]=='e'||source[i]=='E')){
			size_t k=i+1;
			if(k<source.length&&(source[k]=='+'||source[k]=='-')) k++;
			if(digitAt(source,k)){ whole=false; s~=source[i..k]; i=k; s~=digits(&decimal); }
		}
		// A unit, right behind the number or after a space.
		size_t k=i;
		while(k<source.length&&(source[k]==' '||source[k]=='\t')) k++;
		if(k<source.length&&(source[k]>=128||source[k]>='a'&&source[k]<='z')) foreach(u;["im","dt","ns","us","µs","μs","ms","s"]) if(source[k..$].startsWith(u)){
			immutable e=k+u.length;
			if(e==source.length||!inName(source[e])&&source[e]<128){
				i=e;
				auto t=make(u=="im"?TT.imaginary:TT.time,from,u);
				t.r=to!double(s);
				return t;
			}
		}
		if(whole) return integer(s,10);
		auto t=make(TT.real_,from,s);
		t.r=to!double(s);
		return t;
	}
}

// ---- Syntax ----
enum EK: ubyte{ integer, real_, bool_, bits, name, unary, binary, call, cast_, index, range, set, list, measure, hardware, concat, time, quantumCall }
final class E{
	EK k;
	bool b, big;
	Pos at;        // what it says, from its beginning
	string s;      // a name, an operator, the bits of a string
	E[] a;         // operands; of a range: from, step (or null), to; of an index: the value, then what stands in the brackets
	Ty type;       // of a conversion
	ulong i; double r=0;
	this(EK k,Pos at,string s=null,E[] a=null){ this.k=k; this.at=at; this.s=s; this.a=a; }
}
enum TK: ubyte{ bit, bool_, int_, uint_, float_, angle, complex, duration, stretch, qubit, array, void_ }
final class Ty{
	TK k;
	bool readonly, mutable;
	Pos at;
	E size;        // of a register or a number, or null
	Ty of;         // of an array
	E[] dims;
	E rank;        // `#dim = 2`
	this(TK k,Pos at,E size=null){ this.k=k; this.at=at; this.size=size; }
}
enum MK: ubyte{ inv, pow, ctrl, negctrl }
struct Modifier{ MK k; Pos at; E e; }
enum SK: ubyte{ block, declare, constant, qubits, alias_, assign, gate, gphase, measure, reset, if_, for_, while_, switch_, break_, continue_, return_, end, expression, defineGate, defineSub, io }
struct Param{ Pos at; string name; Ty type; }
final class S{
	SK k;
	bool hasOther, output;
	Pos at;
	string name;     // that is declared or called; the operator of an assignment
	Ty type;
	E[] e;           // values: what is assigned to and what is assigned; the arguments of a gate; a condition; what a loop goes over
	E[] on;          // the qubits of a gate
	Modifier[] mods;
	Param[] params;  // of a gate (names alone) or a subroutine
	Param[] qubits;  // of a gate
	S[] body, other;
	E[][] cases;     // of a switch: the values, and what is done
	S[][] bodies;
	this(SK k,Pos at){ this.k=k; this.at=at; }
}

// Reads a program one statement of the outermost scope at a time, so that a
// circuit of millions of gates is never in memory as a whole.
final class Parser{
	private Lexer lex;
	private Token[] t;  // from the statement that is being read on
	private size_t p;
	private static struct Outer{ Lexer lex; Token[] t; size_t p; }
	private Outer[] outer; // the files that include this one
	string[] reading;      // their paths, and that of this one
	int version_=3;
	bool stated;           // a file said which version it is
	bool begun;            // there was a statement
	bool[string] std;      // the libraries that are included: `qelib1.inc`, `stdgates.inc`
	string delegate(string path,Pos at,out string found) read; // the text of another file
	bool delegate(ref Lexer) quickly; // takes what it can of the text, whole statements; whether there was something
	this(Source of,string path){ lex=Lexer(of); reading=[path]; }

	private void ensure(size_t k){ while(t.length<=k){ if(t.length&&t[$-1].t==TT.eof) t~=t[$-1]; else t~=lex.next(); } }
	@property ref Token cur(){ ensure(p); return t[p]; }
	ref Token ahead(size_t k){ ensure(p+k); return t[p+k]; }
	static bool says(ref Token x,string s){ return (x.t==TT.op||x.t==TT.id)&&x.s==s; }
	bool is_(string s){ return says(cur,s); }
	bool nextIs(string s){ return says(ahead(1),s); }
	Token next(){ auto r=cur; if(r.t!=TT.eof) p++; return r; }
	bool take(string s){ if(!is_(s)) return false; next(); return true; }
	string said(ref Token x){ return x.t==TT.eof?"the end of the file":x.t==TT.str?"\""~x.s~"\"":x.t==TT.hardware?"`$"~x.s~"`":"`"~x.s~"`"; }
	Pos expect(string s){
		if(!is_(s)) fail(cur.at,"expected `"~s~"`, not "~said(cur));
		return next().at;
	}
	Pos here(){ return p?t[p-1].at:cur.at; } // of what was read last
	static bool keyword(string s){
		switch(s){
			case "OPENQASM","include","defcalgrammar","def","cal","defcal","gate","extern","box","let","break","continue","if","else","end","return","for","while","in","switch","case","default",
				"nop","input","output","const","readonly","mutable","qreg","qubit","creg","bool","bit","int","uint","float","angle","complex","array","void","duration","stretch","gphase","inv","ctrl","negctrl",
				"durationof","delay","reset","measure","barrier","true","false": return true;
			default: return false;
		}
	}
	// (In a program of OpenQASM 2 only the words of that are taken.)
	bool taken(string s){
		if(version_>=3) return keyword(s);
		switch(s){ case "OPENQASM","include","gate","if","qreg","creg","reset","measure","barrier","opaque": return true; default: return false; }
	}
	string name(){
		if(cur.t!=TT.id||taken(cur.s)) fail(cur.at,"expected a name, not "~said(cur));
		return next().s;
	}

	// The next statement, or null at the end.
	private S[] ready;
	S statement(){
		while(!ready.length){
			if(p){ t=t[p..$].dup; p=0; }
			if(!t.length&&quickly&&quickly(lex)) begun=true;
			if(cur.t==TT.eof){
				if(!outer.length) return null;
				lex=outer[$-1].lex; t=outer[$-1].t; p=outer[$-1].p;
				outer.length--;
				reading.length--;
				continue;
			}
			if(is_("OPENQASM")){
				auto at=next().at;
				auto v=next();
				if(v.s!="2"&&v.s!="2.0"&&v.s!="3"&&v.s!="3.0"&&v.s!="3.1"&&v.s!="3.2") fail(v.at,"OpenQASM "~v.s~" is not supported, but 2.0, 3.0 and 3.1");
				immutable now=v.s[0]-'0';
				// (A file that is included can say it again.)
				if(begun&&!outer.length) fail(at,"the version comes before everything else");
				if(stated&&now!=version_) fail(v.at,"this is OpenQASM "~v.s~", included in a program of the other version");
				version_=now;
				stated=true;
				expect(";");
				continue;
			}
			if(is_("include")){ include(); continue; }
			begun=true;
			one(ready);
		}
		auto r=ready[0];
		ready=ready[1..$];
		return r;
	}
	private void include(){
		next();
		if(cur.t!=TT.str) fail(cur.at,"expected the name of a file, not "~said(cur));
		auto f=next();
		expect(";");
		import std.path : baseName;
		immutable lib=baseName(f.s);
		if(lib=="qelib1.inc"||lib=="stdgates.inc"){
			if(!stated&&!begun&&lib=="qelib1.inc") version_=2; // (the library of OpenQASM 2)
			std[lib]=true;
			return;
		}
		string found;
		if(!read) fail(f.at,"no file can be included here");
		auto text=read(f.s,f.at,found);
		if(reading.canFind(found)) fail(f.at,"`"~f.s~"` includes itself");
		outer~=Outer(lex,t,p);
		reading~=found;
		lex=Lexer(new Source(found,text));
		t=null; p=0;
	}
	private S[] block(){
		S[] r;
		expect("{");
		while(!is_("}")){
			if(cur.t==TT.eof) fail(cur.at,"expected `}`, not the end of the file");
			if(is_("include")) fail(cur.at,"`include` stands outside of all blocks");
			one(r);
		}
		next();
		return r;
	}
	// A statement, or a block of them, as what a condition or a loop does.
	private S[] body_(){
		if(is_("{")) return block();
		S[] r;
		one(r);
		return r;
	}
	private Ty type(){
		auto at=cur.at;
		if(is_("readonly")||is_("mutable")){
			immutable changes=next().s=="mutable";
			auto r=type();
			if(r.k!=TK.array) fail(at,"only arrays are `readonly` or `mutable`");
			r.readonly=!changes; r.mutable=changes;
			return r;
		}
		TK k;
		switch(cur.t==TT.id?cur.s:""){
			case "bit","creg": k=TK.bit; break;
			case "bool": k=TK.bool_; break;
			case "int": k=TK.int_; break;
			case "uint": k=TK.uint_; break;
			case "float": k=TK.float_; break;
			case "angle": k=TK.angle; break;
			case "complex": k=TK.complex; break;
			case "duration": k=TK.duration; break;
			case "stretch": k=TK.stretch; break;
			case "qubit","qreg": k=TK.qubit; break;
			case "array": k=TK.array; break;
			case "void": k=TK.void_; break;
			default: fail(cur.at,"expected a type, not "~said(cur));
		}
		next();
		auto r=new Ty(k,at);
		if(k==TK.array){
			expect("[");
			r.of=type();
			expect(",");
			if(take("#dim")){ expect("="); r.rank=expression(); }
			else do{ if(is_("]")) break; r.dims~=expression(); }while(take(","));
			expect("]");
		}else if(k==TK.complex){ if(take("[")){ r.of=type(); expect("]"); } }
		else if(k!=TK.bool_&&k!=TK.void_&&k!=TK.duration&&k!=TK.stretch&&take("[")){ r.size=expression(); expect("]"); }
		r.at=at.upTo(here());
		return r;
	}
	private bool startsType(){
		if(version_<3||cur.t!=TT.id) return false;
		switch(cur.s){ case "bit","bool","int","uint","float","angle","complex","duration","stretch","array","readonly","mutable": return true; default: return false; }
	}
	private void one(ref S[] to){
		auto first=cur, at=cur.at;
		if(first.t==TT.line){ next(); return; } // (a pragma or an annotation: what they say is for other tools)
		if(is_("{")){ auto s=new S(SK.block,at); s.body=block(); to~=s; return; }
		if(is_(";")){ next(); return; }
		if(first.t==TT.id) switch(first.s){
			case "qreg","creg":{
				next();
				auto s=new S(first.s=="qreg"?SK.qubits:SK.declare,cur.at);
				s.name=name();
				s.type=new Ty(first.s=="qreg"?TK.qubit:TK.bit,at);
				if(take("[")){ s.type.size=expression(); expect("]"); }
				expect(";");
				to~=s;
				return;
			}
			case "gate":{
				next();
				auto s=new S(SK.defineGate,cur.at);
				s.name=name();
				if(take("(")){ while(!is_(")")){ auto w=cur.at; s.params~=Param(w,name()); if(!take(",")) break; } expect(")"); }
				do{ if(is_("{")) break; auto w=cur.at; s.qubits~=Param(w,name()); }while(take(","));
				s.body=block();
				to~=s;
				return;
			}
			case "opaque":{
				if(version_>=3) break;
				next();
				auto s=new S(SK.defineGate,cur.at);
				s.name=name();
				if(take("(")){ while(!is_(")")){ auto w=cur.at; s.params~=Param(w,name()); if(!take(",")) break; } expect(")"); }
				do{ auto w=cur.at; s.qubits~=Param(w,name()); }while(take(","));
				s.output=true; // (has no body)
				expect(";");
				to~=s;
				return;
			}
			case "if":{
				next();
				auto s=new S(SK.if_,at);
				expect("(");
				s.e=[expression()];
				expect(")");
				s.body=body_();
				if(version_>=3&&take("else")){ s.hasOther=true; s.other=body_(); }
				to~=s;
				return;
			}
			case "measure":{
				next();
				auto s=new S(SK.measure,at);
				s.on=[operand()];
				if(take("->")) s.e=[operand()];
				s.at=at.upTo(here());
				expect(";");
				to~=s;
				return;
			}
			case "reset":{
				next();
				auto s=new S(SK.reset,at);
				s.on=[operand()];
				s.at=at.upTo(here());
				expect(";");
				to~=s;
				return;
			}
			case "barrier":{
				next();
				while(!is_(";")){ operand(); if(!take(",")) break; }
				expect(";");
				return;
			}
			default: break;
		}
		if(version_>=3&&first.t==TT.id) switch(first.s){
			case "nop","delay":{
				next();
				if(take("[")){ expression(); expect("]"); }
				while(!is_(";")){ operand(); if(!take(",")) break; }
				expect(";");
				return;
			}
			case "qubit":{
				auto s=new S(SK.qubits,at);
				s.type=type();
				s.at=cur.at;
				s.name=name();
				expect(";");
				to~=s;
				return;
			}
			case "box":{
				next();
				if(take("[")){ expression(); expect("]"); }
				auto s=new S(SK.block,at);
				s.body=block();
				to~=s;
				return;
			}
			case "const":{
				next();
				auto s=new S(SK.constant,at);
				s.type=type();
				s.at=cur.at;
				s.name=name();
				expect("=");
				s.e=[value()];
				expect(";");
				to~=s;
				return;
			}
			case "input","output":{
				next();
				auto s=new S(SK.io,at);
				s.output=first.s=="output";
				s.type=type();
				s.at=cur.at;
				s.name=name();
				expect(";");
				to~=s;
				return;
			}
			case "let":{
				next();
				auto s=new S(SK.alias_,cur.at);
				s.name=name();
				expect("=");
				s.e=[aliased()];
				expect(";");
				to~=s;
				return;
			}
			case "break","continue","end":{
				next();
				to~=new S(first.s=="break"?SK.break_:first.s=="continue"?SK.continue_:SK.end,at);
				expect(";");
				return;
			}
			case "return":{
				next();
				auto s=new S(SK.return_,at);
				if(!is_(";")) s.e=[value()];
				expect(";");
				to~=s;
				return;
			}
			case "while":{
				next();
				auto s=new S(SK.while_,at);
				expect("(");
				s.e=[expression()];
				expect(")");
				s.body=body_();
				to~=s;
				return;
			}
			case "for":{
				next();
				auto s=new S(SK.for_,at);
				s.type=type();
				s.at=cur.at;
				s.name=name();
				expect("in");
				if(take("[")){ s.e=[rangeOr()]; expect("]"); }
				else if(is_("{")) s.e=[set()];
				else s.e=[expression()];
				s.body=body_();
				to~=s;
				return;
			}
			case "switch":{
				next();
				auto s=new S(SK.switch_,at);
				expect("(");
				s.e=[expression()];
				expect(")");
				expect("{");
				while(!is_("}")){
					if(is_("default")){ if(s.hasOther) fail(cur.at,"a `switch` with two `default`s"); next(); s.hasOther=true; s.other=block(); continue; }
					expect("case");
					E[] of;
					do{ if(is_("{")) break; of~=expression(); }while(take(","));
					s.cases~=of; s.bodies~=block();
				}
				next();
				to~=s;
				return;
			}
			case "def":{
				next();
				auto s=new S(SK.defineSub,cur.at);
				s.name=name();
				expect("(");
				while(!is_(")")){
					Param x;
					if(is_("creg")||is_("qreg")){
						auto w=next();
						x.at=cur.at;
						x.name=name();
						x.type=new Ty(w.s=="qreg"?TK.qubit:TK.bit,w.at);
						if(take("[")){ x.type.size=expression(); expect("]"); }
					}else{ x.type=type(); x.at=cur.at; x.name=name(); }
					s.params~=x;
					if(!take(",")) break;
				}
				expect(")");
				s.type=take("->")?type():new Ty(TK.void_,at);
				s.body=block();
				to~=s;
				return;
			}
			case "extern": fail(at,"`extern` functions are not supported: there is nothing that they could be linked to");
			case "defcalgrammar": while(!is_(";")&&cur.t!=TT.eof) next(); expect(";"); return;
			case "cal","defcal":{
				// What only says how hardware does a gate.
				while(!is_("{")&&cur.t!=TT.eof) next();
				int depth=0;
				do{ if(cur.t==TT.eof) fail(cur.at,"expected `}`, not the end of the file"); if(is_("{")) depth++; else if(is_("}")) depth--; next(); }while(depth);
				return;
			}
			default: break;
		}
		if(startsType()&&!castAhead()){
			auto s=new S(SK.declare,at);
			s.type=type();
			s.at=cur.at;
			s.name=name();
			if(take("=")) s.e=[value()];
			expect(";");
			to~=s;
			return;
		}
		if(isGate()){ to~=gate(); return; }
		if(version_<3) fail(at,first.t==TT.id&&!taken(first.s)?"expected the qubits of the gate `"~first.s~"`":"expected a statement, not "~said(first));
		// An assignment, or an expression for what it does.
		auto left=expression();
		switch(cur.t==TT.op?cur.s:""){
			case "=","+=","-=","*=","/=","&=","|=","^=","<<=",">>=","%=","**=":{
				auto s=new S(SK.assign,at);
				s.name=next().s;
				s.e=[left,value()];
				s.at=at.upTo(here());
				expect(";");
				to~=s;
				return;
			}
			case "->":{ // (`f(x) -> c;`)
				auto s=new S(SK.assign,at);
				next();
				s.name="=";
				s.e=[operand(),left];
				expect(";");
				to~=s;
				return;
			}
			default: break;
		}
		auto s=new S(SK.expression,at);
		s.e=[left];
		expect(";");
		to~=s;
	}
	// `int[8](x);`: a type that a value in parentheses follows is a conversion.
	private bool castAhead(){
		size_t k=1;
		if(says(ahead(k),"[")){
			int depth=0;
			for(;ahead(k).t!=TT.eof;k++){
				if(says(ahead(k),"[")) depth++;
				else if(says(ahead(k),"]")&&!--depth){ k++; break; }
			}
		}
		return says(ahead(k),"(");
	}
	// Whether a statement is a gate: a name, perhaps with arguments in parentheses, and then what it is done to.
	private bool isGate(){
		if(cur.t!=TT.id) return false;
		if(version_>=3&&(is_("inv")||is_("ctrl")||is_("negctrl")||is_("pow")&&nextIs("(")||is_("gphase"))) return true;
		size_t k=1;
		void skip(string open,string close){
			int depth=0;
			for(;ahead(k).t!=TT.eof;k++){
				if(says(ahead(k),open)) depth++;
				else if(says(ahead(k),close)&&!--depth){ k++; break; }
			}
		}
		static bool names(ref Token x){ return x.t==TT.id&&x.s!="in"||x.t==TT.hardware; }
		if(says(ahead(k),"(")) skip("(",")");
		if(names(ahead(k))) return true;
		if(version_>=3&&says(ahead(k),"[")){ skip("[","]"); return names(ahead(k)); } // (`f[100ns] q;`: how long it takes)
		return false;
	}
	private S gate(){
		auto from=cur.at;
		auto s=new S(SK.gate,from);
		if(version_>=3) for(;;){
			Modifier m;
			m.at=cur.at;
			if(is_("inv")) m.k=MK.inv;
			else if(is_("ctrl")) m.k=MK.ctrl;
			else if(is_("negctrl")) m.k=MK.negctrl;
			else if(is_("pow")&&nextIs("(")) m.k=MK.pow;
			else break;
			next();
			if(m.k!=MK.inv&&take("(")){ m.e=expression(); expect(")"); }
			m.at=m.at.upTo(here());
			expect("@");
			s.mods~=m;
		}
		if(version_>=3&&take("gphase")) s.k=SK.gphase;
		else s.name=name();
		if(take("(")){ while(!is_(")")){ s.e~=expression(); if(!take(",")) break; } expect(")"); }
		else if(s.k==SK.gphase&&!is_(";")) s.e~=expression(); // (`gphase -π/2;`)
		if(version_>=3&&take("[")){ expression(); expect("]"); }
		while(!is_(";")){ s.on~=operand(); if(!take(",")) break; }
		s.at=from.upTo(here());
		expect(";");
		return s;
	}
	private E operand(){
		if(cur.t==TT.hardware) return primary();
		if(cur.t!=TT.id||taken(cur.s)) fail(cur.at,"expected a qubit or a register, not "~said(cur));
		return postfix();
	}
	private E aliased(){
		auto first=expression();
		if(!is_("++")) return first;
		auto c=new E(EK.concat,first.at,"++",[first]);
		while(take("++")) c.a~=expression();
		c.at=first.at.upTo(here());
		return c;
	}
	// What a variable can be given: an expression, a list for an array, or what a measurement or a subroutine gives.
	private E value(){
		if(is_("{")) return list();
		// (`f(x) q, r`: a call with the qubits behind it, as once in OpenQASM 3)
		if(cur.t==TT.id&&!taken(cur.s)&&isGate()){
			auto f=next();
			auto r=new E(EK.quantumCall,f.at,f.s);
			if(take("(")){ while(!is_(")")){ r.a~=expression(); if(!take(",")) break; } expect(")"); }
			do r.a~=operand(); while(take(","));
			r.at=f.at.upTo(here());
			return r;
		}
		return aliased();
	}
	private E list(){
		auto r=new E(EK.list,cur.at);
		expect("{");
		while(!is_("}")){ r.a~=is_("{")?list():expression(); if(!take(",")) break; }
		expect("}");
		r.at=r.at.upTo(here());
		return r;
	}
	private E set(){
		auto r=list();
		r.k=EK.set;
		return r;
	}
	private E rangeOr(){
		auto from=cur.at;
		E a=is_(":")?null:expression();
		if(!is_(":")) return a;
		next();
		E b=is_(":")||is_("]")||is_(",")?null:expression();
		E c=null;
		if(take(":")){ c=b; b=is_("]")||is_(",")?null:expression(); }
		return new E(EK.range,from.upTo(here()),null,[a,c,b]);
	}
	E expression(){ return binary(0); }
	// The operators, those that bind least first.
	private static int levelOf(string s,bool two){
		switch(s){
			case "||": return 0; case "&&": return 1; case "|": return 2; case "^": return two?-1:3; case "&": return 4;
			case "==","!=": return 5; case "<",">","<=",">=": return 6; case "<<",">>": return 7; case "+","-": return 8; case "*","/","%": return 9;
			default: return -1;
		}
	}
	private E binary(int level){
		auto r=unary();
		for(;;){
			if(cur.t!=TT.op) return r;
			immutable l=levelOf(cur.s,version_<3);
			if(l<level) return r;
			auto op=next();
			auto b=binary(l+1);
			r=new E(EK.binary,r.at.upTo(b.at),op.s,[r,b]);
		}
	}
	private E unary(){
		if(cur.t==TT.op&&(cur.s=="-"||cur.s=="+"||cur.s=="~"||cur.s=="!")){
			auto op=next();
			auto a=unary();
			return new E(EK.unary,op.at.upTo(a.at),op.s,[a]);
		}
		auto x=postfix();
		if(cur.t==TT.op&&(cur.s=="**"||version_<3&&cur.s=="^")){
			next();
			auto b=unary();
			return new E(EK.binary,x.at.upTo(b.at),"**",[x,b]);
		}
		return x;
	}
	private E postfix(){
		auto r=primary();
		while(is_("[")){
			auto at=next().at;
			auto x=new E(EK.index,r.at,null,[r]);
			if(is_("{")) x.a~=set();
			else do{ if(is_("]")) break; x.a~=rangeOr(); }while(take(","));
			expect("]");
			x.at=r.at.upTo(here());
			if(x.a.length<2||x.a[1] is null) fail(at,"index without a value");
			r=x;
		}
		return r;
	}
	private E primary(){
		auto x=cur, at=cur.at;
		final switch(x.t){
			case TT.integer:{ next(); auto r=new E(EK.integer,at); r.i=x.i; r.r=x.r; r.big=x.big; return r; }
			case TT.real_:{ next(); auto r=new E(EK.real_,at); r.r=x.r; return r; }
			case TT.imaginary: fail(at,"complex numbers are not supported");
			case TT.time:{ next(); auto r=new E(EK.time,at,x.s); r.r=x.r; return r; }
			case TT.str:{
				next();
				string s;
				foreach(char c;x.s) if(c=='0'||c=='1') s~=c; else if(c!='_') fail(at,"expected a string of bits");
				if(!s.length) fail(at,"expected a string of bits");
				return new E(EK.bits,at,s);
			}
			case TT.hardware:{ next(); return new E(EK.hardware,at,x.s); }
			case TT.line, TT.eof: fail(at,"expected an expression, not "~said(x));
			case TT.op:
				if(take("(")){ auto r=expression(); expect(")"); return r; }
				fail(at,"expected an expression, not "~said(x));
			case TT.id: break;
		}
		if(version_>=3){
			if(is_("true")||is_("false")){ next(); auto r=new E(EK.bool_,at); r.b=x.s=="true"; return r; }
			if(is_("measure")){ next(); auto q=operand(); return new E(EK.measure,at.upTo(q.at),null,[q]); }
			if(is_("durationof")) fail(at,"`durationof` is not supported: gates take no time here");
			if(startsType()){
				auto ty=type();
				expect("(");
				auto r=new E(EK.cast_,at,null,[expression()]);
				r.type=ty;
				expect(")");
				r.at=at.upTo(here());
				return r;
			}
		}
		if(taken(x.s)) fail(at,"expected an expression, not "~said(x));
		next();
		if(take("(")){
			auto r=new E(EK.call,at,x.s);
			while(!is_(")")){ r.a~=expression(); if(!take(",")) break; }
			expect(")");
			r.at=at.upTo(here());
			return r;
		}
		return new E(EK.name,at,x.s);
	}
}

// ---- Gates ----
// What gates are, for the translator and for the runtime: a gate becomes
// matrices on single qubits, under conditions on others, factors and exchanges
// of two qubits. A program that knows an angle only when it runs does it then.
immutable string qasmMatrices=q"EOD
struct QaCis{ double re, im; }
// cos x and sin x; exact where x is a multiple of π/4 as well as a double says that.
QaCis qaCis(double x){
	import std.math : sin, cos, rint, abs;
	enum double quarter=0.78539816339744830962, half=0.70710678118654752440;
	immutable k=rint(x/quarter);
	if(abs(k)<1e9&&abs(x-k*quarter)<=1e-15*(1+abs(x))) final switch(cast(int)(cast(long)k&7)){
		case 0: return QaCis(1,0); case 1: return QaCis(half,half); case 2: return QaCis(0,1); case 3: return QaCis(-half,half);
		case 4: return QaCis(-1,0); case 5: return QaCis(-half,-half); case 6: return QaCis(0,-1); case 7: return QaCis(half,-half);
	}
	return QaCis(cos(x),sin(x));
}
// A matrix on one qubit: real and imaginary part of what |0⟩ and |1⟩ give |0⟩, and then |1⟩.
alias QaM=double[8];
// (What rounding left beside 0, ½, √½ and 1 goes: so it is seen that two gates undo each other.)
QaM qaClean(QaM m){
	import std.math : abs;
	foreach(ref x;m) foreach(y;[0.0,0.5,0.70710678118654752440,1.0]) if(abs(abs(x)-y)<=2e-15){ x=x<0?-y:y; if(y==0) x=0; break; }
	return m;
}
// What rounding made of a unitary matrix, as one again. (`qaDagger` is the inverse only of a unitary one. A gate that gets past
// a matrix which is off by ε would be off by 2ε, and what it leaves in that matrix makes it so as well, twice as much each time.)
QaM qaSteady(QaM m){
	import std.math : abs;
	// What M†M has beside 1.
	immutable p=m[0]*m[0]+m[1]*m[1]+m[4]*m[4]+m[5]*m[5]-1, q=m[2]*m[2]+m[3]*m[3]+m[6]*m[6]+m[7]*m[7]-1;
	immutable re=m[0]*m[2]+m[1]*m[3]+m[4]*m[6]+m[5]*m[7], im=m[0]*m[3]-m[1]*m[2]+m[4]*m[7]-m[5]*m[6];
	if(abs(p)+abs(q)+abs(re)+abs(im)<=1e-15) return m;
	// M·(3-M†M)/2
	QaM r;
	for(uint k=0;k<8;k+=4){
		r[k]=m[k]-0.5*(m[k]*p+m[k+2]*re+m[k+3]*im);
		r[k+1]=m[k+1]-0.5*(m[k+1]*p+m[k+3]*re-m[k+2]*im);
		r[k+2]=m[k+2]-0.5*(m[k+2]*q+m[k]*re-m[k+1]*im);
		r[k+3]=m[k+3]-0.5*(m[k+3]*q+m[k+1]*re+m[k]*im);
	}
	return r;
}
// First b, then a.
QaM qaMul(ref const QaM a,ref const QaM b){
	QaM r;
	foreach(i;0..2) foreach(j;0..2){
		double re=0, im=0;
		foreach(k;0..2){
			immutable p=2*(2*i+k), q=2*(2*k+j);
			re+=a[p]*b[q]-a[p+1]*b[q+1]; im+=a[p]*b[q+1]+a[p+1]*b[q];
		}
		r[2*(2*i+j)]=re; r[2*(2*i+j)+1]=im;
	}
	return qaClean(qaSteady(r));
}
QaM qaTimes(ref const QaM a,QaCis f){
	QaM r;
	foreach(k;0..4){ r[2*k]=a[2*k]*f.re-a[2*k+1]*f.im; r[2*k+1]=a[2*k]*f.im+a[2*k+1]*f.re; }
	return qaClean(r);
}
QaM qaDagger(ref const QaM m){ return [m[0],-m[1], m[4],-m[5], m[2],-m[3], m[6],-m[7]]; }
// A condition is the number of a qubit that has to be 1, or, with the highest bit, 0.
enum uint qaZero=1u<<31;
EOD";
mixin(qasmMatrices);
immutable string qasmShared=q"EOD
// The gate U of OpenQASM 2: cos θ/2, −e^iλ sin θ/2; e^iφ sin θ/2, e^i(φ+λ) cos θ/2.
QaM qaU(double theta,double phi,double lambda){
	immutable h=qaCis(theta/2), f=qaCis(phi), l=qaCis(lambda), b=qaCis(phi+lambda);
	return qaClean([h.re,0, -h.im*l.re,-h.im*l.im, h.im*f.re,h.im*f.im, h.re*b.re,h.re*b.im]);
}
QaM qaTurn(double lambda){ immutable l=qaCis(lambda); return [1,0, 0,0, 0,0, l.re,l.im]; }
QaM qaPowerM(QaM m,double k){
	import std.math : sqrt, atan2, rint, abs, PI, hypot;
	if(k==rint(k)&&abs(k)<9e15){
		// (By squares, so that it is as exact as the gate.)
		if(k<0){ m=qaDagger(m); k=-k; }
		QaM r=[1,0, 0,0, 0,0, 1,0];
		for(auto n=cast(ulong)k;n;n>>=1){ if(n&1) r=qaMul(m,r); if(n>1) m=qaMul(m,m); }
		return r;
	}
	// The eigenvalues, their angles in (−π, π], and what of the matrix belongs to either.
	static struct C{ double re, im; C opBinary(string op)(C b) const{
		static if(op=="*") return C(re*b.re-im*b.im,re*b.im+im*b.re);
		else static if(op=="/"){ immutable d=b.re*b.re+b.im*b.im; return C((re*b.re+im*b.im)/d,(im*b.re-re*b.im)/d); }
		else return mixin("C(re"~op~"b.re,im"~op~"b.im)"); } }
	immutable a=C(m[0],m[1]), b=C(m[2],m[3]), c=C(m[4],m[5]), d=C(m[6],m[7]);
	immutable half=C(0.5,0), s=(a+d)*half, e=(a-d)*half, q=e*e+b*c;
	immutable z=hypot(q.re,q.im);
	C w=C(sqrt((z+q.re)/2>0?(z+q.re)/2:0),sqrt((z-q.re)/2>0?(z-q.re)/2:0));
	if(q.im<0) w.im=-w.im;
	C power(C x){
		double t=atan2(x.im,x.re);
		if(t<=-PI+1e-12) t+=2*PI;
		if(abs(t)<1e-15) t=0;
		immutable r=qaCis(t*k);
		return C(r.re,r.im);
	}
	if(hypot(w.re,w.im)<1e-12){ immutable f=power(s); return qaClean([f.re,f.im, 0,0, 0,0, f.re,f.im]); }
	immutable x=s+w, y=s-w, fx=power(x), fy=power(y), n=w+w;
	QaM r;
	foreach(i,v;[a,b,c,d]){
		immutable one=C(i==0||i==3?1:0,0), t=((v-y*one)*fx-(v-x*one)*fy)/n;
		r[2*i]=t.re; r[2*i+1]=t.im;
	}
	return qaClean(r);
}
// What a gate is done as. (Its conditions: see `qaZero`.)
struct QaPrim{
	ubyte kind;       // 0: the matrix `m` on the qubit `a`; 1: a factor, the first of `m`; 2: `a` and `b` change places
	QaM m=[1,0, 0,0, 0,0, 1,0];
	uint a, b;
	const(uint)[] under;
}
alias QaPut=void delegate(ref const QaPrim);
// What a gate computes from its arguments: operations on a stack.
enum QaOp: ubyte{ number, argument, neg, add, sub, mul, div, pow, sin, cos, tan, asin, acos, atan, exp, log, sqrt, floor, ceil, mod }
struct QaNum{ QaOp op; double v=0; }
double qaNumber(const(QaNum)[] code,const(double)[] args){
	static import std.math;
	if(code.length==1) return code[0].op==QaOp.number?code[0].v:args[cast(size_t)code[0].v];
	double[] st;
	double[32] room;
	size_t n=0;
	st=code.length>32?new double[code.length]:room[];
	foreach(ref c;code) final switch(c.op){
		case QaOp.number: st[n++]=c.v; break;
		case QaOp.argument: st[n++]=args[cast(size_t)c.v]; break;
		case QaOp.neg: st[n-1]=-st[n-1]; break;
		case QaOp.add: n--; st[n-1]+=st[n]; break;
		case QaOp.sub: n--; st[n-1]-=st[n]; break;
		case QaOp.mul: n--; st[n-1]*=st[n]; break;
		case QaOp.div: n--; st[n-1]/=st[n]; break;
		case QaOp.pow: n--; st[n-1]=std.math.pow(st[n-1],st[n]); break;
		case QaOp.mod: n--; st[n-1]=std.math.fmod(st[n-1],st[n]); break;
		case QaOp.sin: st[n-1]=qaCis(st[n-1]).im; break;
		case QaOp.cos: st[n-1]=qaCis(st[n-1]).re; break;
		case QaOp.tan: st[n-1]=std.math.tan(st[n-1]); break;
		case QaOp.asin: st[n-1]=std.math.asin(st[n-1]); break;
		case QaOp.acos: st[n-1]=std.math.acos(st[n-1]); break;
		case QaOp.atan: st[n-1]=std.math.atan(st[n-1]); break;
		case QaOp.exp: st[n-1]=std.math.exp(st[n-1]); break;
		case QaOp.log: st[n-1]=std.math.log(st[n-1]); break;
		case QaOp.sqrt: st[n-1]=std.math.sqrt(st[n-1]); break;
		case QaOp.floor: st[n-1]=std.math.floor(st[n-1]); break;
		case QaOp.ceil: st[n-1]=std.math.ceil(st[n-1]); break;
	}
	return st[0];
}
// A gate that a program defines: a list of others, the qubits by their number in its list of them.
struct QaMod{ ubyte k; uint n; const(QaNum)[] e; } // 0: `inv`, 1: `pow(e)`, 2: `ctrl(n)`, 3: `negctrl(n)`
struct QaUse{ ubyte k; uint n; double e=0; }      // the same, computed
struct QaStmt{ uint gate; const(QaMod)[] mods; const(QaNum[])[] args; const(uint)[] on; }
struct QaGate{ string name; uint params, qubits; const(QaStmt)[] body; }
__gshared const(QaGate)[] qaGates;
// The gates that are known. (`…2`: as OpenQASM 2 has it, which is another factor on all rows.)
enum QaG: uint{ U2, U3, factor, id, x, y, z, h, s, sdg, t, tdg, sx, sx2, sxdg2, rx, ry, rz, p, u2of2, u2of3, u3of3,
	cx, cy, cz, ch, csx, swap, ccx, cswap, crx, cry, crz, cp, cu3, cu, ch2, rxx2, rzz2, rccx, rc3x, c3x, c3sx, c4x, defined=64 }
class QaCannot: Exception{ this(string msg){ super(msg); } }
void qaKnown(uint g,const(double)[] p,const(uint)[] q,const(uint)[] under,scope QaPut put){
	enum double half=0.70710678118654752440, pi=3.14159265358979323846;
	static immutable QaM X=[0,0, 1,0, 1,0, 0,0], Y=[0,0, 0,-1, 0,1, 0,0], Z=[1,0, 0,0, 0,0, -1,0], H=[half,0, half,0, half,0, -half,0],
		SX=[0.5,0.5, 0.5,-0.5, 0.5,-0.5, 0.5,0.5];
	// A matrix on the last of these qubits, under the ones before it.
	void on(QaM m,const(uint)[] at...){
		QaPrim r;
		r.m=m; r.a=at[$-1]; r.under=at.length>1?under~at[0..$-1]:under;
		put(r);
	}
	switch(g){
		case QaG.U2: on(qaU(p[0],p[1],p[2]),q[0]); return;
		case QaG.U3: { immutable m=qaU(p[0],p[1],p[2]); on(qaTimes(m,qaCis(p[0]/2)),q[0]); return; }
		case QaG.factor: { QaPrim r; immutable f=qaCis(p[0]); r.kind=1; r.m=[f.re,f.im, 0,0, 0,0, f.re,f.im]; r.under=under; put(r); return; }
		case QaG.id: return;
		case QaG.x: on(X,q[0]); return;
		case QaG.y: on(Y,q[0]); return;
		case QaG.z: on(Z,q[0]); return;
		case QaG.h: on(H,q[0]); return;
		case QaG.s: on(qaTurn(pi/2),q[0]); return;
		case QaG.sdg: on(qaTurn(-pi/2),q[0]); return;
		case QaG.t: on(qaTurn(pi/4),q[0]); return;
		case QaG.tdg: on(qaTurn(-pi/4),q[0]); return;
		case QaG.sx: on(SX,q[0]); return;
		case QaG.sx2: on(qaTimes(SX,qaCis(-pi/4)),q[0]); return;
		case QaG.sxdg2: { immutable m=qaDagger(SX); on(qaTimes(m,qaCis(pi/4)),q[0]); return; }
		case QaG.rx: on(qaU(p[0],-pi/2,pi/2),q[0]); return;
		case QaG.ry: on(qaU(p[0],0,0),q[0]); return;
		case QaG.rz: { immutable f=qaCis(p[0]/2); on([f.re,-f.im, 0,0, 0,0, f.re,f.im],q[0]); return; }
		case QaG.p: on(qaTurn(p[0]),q[0]); return;
		case QaG.u2of2: on(qaU(pi/2,p[0],p[1]),q[0]); return;
		case QaG.u2of3: { immutable m=qaU(pi/2,p[0],p[1]); on(qaTimes(m,qaCis(-(p[0]+p[1])/2)),q[0]); return; }
		case QaG.u3of3: { immutable m=qaU(p[0],p[1],p[2]); on(qaTimes(m,qaCis(-(p[1]+p[2])/2)),q[0]); return; }
		case QaG.cx: on(X,q[0],q[1]); return;
		case QaG.cy: on(Y,q[0],q[1]); return;
		case QaG.cz: on(Z,q[0],q[1]); return;
		case QaG.ch: on(H,q[0],q[1]); return;
		case QaG.csx: on(SX,q[0],q[1]); return;
		case QaG.ch2: { on(H,q[0],q[1]); const(double)[1] turn=[pi/4]; qaKnown(QaG.factor,turn[],null,under,put); return; }
		case QaG.swap: { QaPrim r; r.kind=2; r.a=q[0]; r.b=q[1]; r.under=under; put(r); return; }
		case QaG.ccx: on(X,q[0],q[1],q[2]); return;
		case QaG.cswap: { QaPrim r; r.kind=2; r.a=q[1]; r.b=q[2]; r.under=under~q[0]; put(r); return; }
		case QaG.crx: on(qaU(p[0],-pi/2,pi/2),q[0],q[1]); return;
		case QaG.cry: on(qaU(p[0],0,0),q[0],q[1]); return;
		case QaG.crz: { immutable f=qaCis(p[0]/2); on([f.re,-f.im, 0,0, 0,0, f.re,f.im],q[0],q[1]); return; }
		case QaG.cp: on(qaTurn(p[0]),q[0],q[1]); return;
		case QaG.cu3: on(qaU(p[0],p[1],p[2]),q[0],q[1]); return;
		case QaG.cu: { immutable m=qaU(p[0],p[1],p[2]); on(qaTimes(m,qaCis(p[3])),q[0],q[1]); return; }
		case QaG.rxx2: on(qaU(pi/2,p[0],0),q[0]); on(H,q[1]); on(X,q[0],q[1]); on(qaTurn(-p[0]),q[1]); on(X,q[0],q[1]); on(H,q[1]); on(qaU(pi/2,-pi,pi-p[0]),q[0]); return;
		case QaG.rzz2: on(X,q[0],q[1]); on(qaTurn(p[0]),q[1]); on(X,q[0],q[1]); return;
		case QaG.rccx:
			on(H,q[2]); on(qaTurn(pi/4),q[2]); on(X,q[1],q[2]); on(qaTurn(-pi/4),q[2]); on(X,q[0],q[2]); on(qaTurn(pi/4),q[2]); on(X,q[1],q[2]); on(qaTurn(-pi/4),q[2]); on(H,q[2]);
			return;
		case QaG.rc3x:
			on(H,q[3]); on(qaTurn(pi/4),q[3]); on(X,q[2],q[3]); on(qaTurn(-pi/4),q[3]); on(H,q[3]);
			on(X,q[0],q[3]); on(qaTurn(pi/4),q[3]); on(X,q[1],q[3]); on(qaTurn(-pi/4),q[3]); on(X,q[0],q[3]); on(qaTurn(pi/4),q[3]); on(X,q[1],q[3]); on(qaTurn(-pi/4),q[3]);
			on(H,q[3]); on(qaTurn(pi/4),q[3]); on(X,q[2],q[3]); on(qaTurn(-pi/4),q[3]); on(H,q[3]);
			return;
		case QaG.c3x: on(X,q[0],q[1],q[2],q[3]); return;
		case QaG.c3sx: on(SX,q[0],q[1],q[2],q[3]); return;
		case QaG.c4x: on(X,q[0],q[1],q[2],q[3],q[4]); return;
		default: break;
	}
	auto f=&qaGates[g-QaG.defined];
	foreach(ref s;f.body){
		auto args=new double[s.args.length];
		foreach(k,a;s.args) args[k]=qaNumber(a,p);
		auto at=new uint[s.on.length];
		foreach(k,x;s.on) at[k]=q[x];
		QaUse[] mods;
		foreach(ref m;s.mods) mods~=QaUse(m.k,m.n,m.k==1?qaNumber(m.e,p):0);
		qaApply(s.gate,mods,args,at,under,put);
	}
}
// The same with modifiers, the outermost first.
void qaApply(uint g,const(QaUse)[] mods,const(double)[] p,const(uint)[] q,const(uint)[] under,scope QaPut put){
	if(!mods.length){ qaKnown(g,p,q,under,put); return; }
	import std.math : rint, abs, atan2;
	// (The conditions stand outside: `inv` and `pow` of a gate under conditions are those of the gate, under them.)
	const(QaUse)[] rest;
	foreach(ref m;mods){
		if(m.k<2){ rest~=m; continue; }
		uint[] more=under.dup;
		foreach(x;q[0..m.n]) more~=m.k==3?x^qaZero:x;
		under=more; q=q[m.n..$];
	}
	if(!rest.length){ qaKnown(g,p,q,under,put); return; }
	QaPrim[] all;
	void keep(ref const QaPrim r){
		QaPrim x;
		x.kind=r.kind; x.m=r.m; x.a=r.a; x.b=r.b; x.under=r.under;
		// One after the other on the same qubit, or a factor and a gate, under the same conditions, are one.
		if(all.length&&all[$-1].under==x.under&&x.kind<2&&all[$-1].kind<2&&(x.kind==1||all[$-1].kind==1||x.a==all[$-1].a)){
			auto l=&all[$-1];
			if(l.kind==1){ l.a=x.a; l.kind=x.kind; }
			l.m=qaMul(x.m,l.m);
			return;
		}
		all~=x;
	}
	qaKnown(g,p,q,null,&keep);
	foreach_reverse(ref m;rest){
		void invert(){
			QaPrim[] r;
			foreach_reverse(ref x;all){ auto y=x; if(y.kind<2) y.m=qaDagger(y.m); r~=y; }
			all=r;
		}
		if(m.k==0){ invert(); continue; }
		immutable k=m.e;
		if(all.length==1&&all[0].kind<2){ all[0].m=qaPowerM(all[0].m,k); continue; }
		if(k==rint(k)){
			if(k<0) invert();
			if(all.length==1){ if(!(cast(ulong)abs(k)&1)) all=null; continue; } // (two qubits change places)
			auto once=all;
			if(abs(k)*once.length>1e8) throw new QaCannot("a gate to such a power is too many gates");
			all=null;
			foreach(_;0..cast(ulong)abs(k)) all~=once;
			continue;
		}
		if(all.length==1){
			// The exchange of two qubits, to any power, between two `cx`.
			immutable a=all[0].a, b=all[0].b;
			auto w=all[0].under;
			enum QaM X=[0,0, 1,0, 1,0, 0,0];
			QaPrim c, d;
			c.m=X; c.a=b; c.under=w~a; d.m=qaPowerM(X,k); d.a=a; d.under=w~b;
			all=[c,d,c];
			continue;
		}
		if(all.length) throw new QaCannot("only a gate on one qubit, under any conditions, can be taken to a power that is not an integer");
	}
	foreach(ref x;all){
		auto y=x;
		y.under=under~x.under;
		put(y);
	}
}

// The operations of the table that a program is (see `qaRun`).
enum uint qaMagic=0x31514151;
enum QaT: uint{ gate=1, factor, swap, call, measure, reset, test, jump, end, set, drop, toss }
// As what the table has: a matrix, under conditions or not, a factor on all rows, an exchange of two qubits.
void qaSimple(ref const QaPrim r,scope QaPut put){
	if(!r.under.length||r.kind==0){ put(r); return; }
	QaPrim x;
	if(r.kind==1){
		// A factor under conditions: on one of their qubits, under the others.
		immutable u=r.under[0];
		if(u&qaZero) x.m=[r.m[0],r.m[1], 0,0, 0,0, 1,0]; else x.m=[1,0, 0,0, 0,0, r.m[0],r.m[1]];
		x.a=u&~qaZero; x.under=r.under[1..$];
		put(x);
		return;
	}
	QaPrim y;
	x.m=y.m=[0,0, 1,0, 1,0, 0,0];
	x.a=r.a; x.under=[r.b];
	y.a=r.b; y.under=r.a~r.under;
	put(x); put(y); put(x);
}

EOD";
mixin(qasmShared);

// ---- Numbers ----
// Arithmetic on numbers of a given width, for constants and for the program.
immutable string qasmNumbers=q"EOD
pragma(inline,true){
	long qaS(long x,int w){ return w<=0||w>=64?x:(x<<(64-w))>>(64-w); }
	ulong qaUn(ulong x,int w){ return w<=0||w>=64?x:x&((1UL<<w)-1); }
}
long qaTrunc(double x){ return x>=9223372036854775807.0?(x>=18446744073709551615.0?-1:cast(long)cast(ulong)x):x<=-9223372036854775808.0?long.min:x!=x?0:cast(long)x; }
double qaF(double x,int w){ return w==32?cast(double)cast(float)x:x; }
// An angle of w bits: how many of 2^w parts of a full turn; to the nearest, and to an even number between two.
ulong qaToAngle(double x,int w){
	import std.math : fmod, rint, ldexp;
	if(w<=0||w>64) w=64;
	enum double turn=6.28318530717958647693;
	double part=fmod(x,turn)/turn;
	if(part<0) part+=1;
	immutable y=rint(ldexp(part,w));
	return y>=ldexp(1.0,w)?0:w==64&&y>=9223372036854775808.0?cast(ulong)(y-9223372036854775808.0)+(1UL<<63):cast(ulong)y;
}
double qaRadians(ulong k,int w){ import std.math : ldexp; if(w<=0||w>64) w=64; enum double turn=6.28318530717958647693; return ldexp(cast(double)k,-w)*turn; }
ulong qaAngleTo(ulong k,int from,int to){
	if(from<=0||from>64) from=64;
	if(to<=0||to>64) to=64;
	if(to>=from) return k<<(to-from);
	// (To the nearest, and to an even number between two.)
	immutable d=from-to, half=1UL<<(d-1);
	ulong q=k>>d;
	immutable r=k&((half<<1)-1);
	if(r>half||r==half&&(q&1)) q++;
	return qaUn(q,to);
}
long qaPowI(long a,long b){
	if(b<0) return a==1?1:a==-1?(b&1?-1:1):0;
	long r=1;
	for(;b;b>>=1){ if(b&1) r=cast(long)(cast(ulong)r*cast(ulong)a); a=cast(long)(cast(ulong)a*cast(ulong)a); }
	return r;
}
ulong qaRotl(ulong x,int n,long by){
	if(n<=0) return x;
	by%=n;
	if(by<0) by+=n;
	return by?qaUn(x<<by|x>>(n-by),n):x;
}
ulong qaShl(ulong x,ulong by,int n){ return by>=64?0:qaUn(x<<by,n); }
ulong qaShr(ulong x,ulong by){ return by>=64?0:x>>by; }
long qaSar(long x,ulong by){ return x>>(by>=64?63:by); }

EOD";
mixin(qasmNumbers);

// ---- Types and values ----
enum K: ubyte{ void_, bool_, bit, bits, int_, uint_, float_, angle, duration, array }
struct T{
	K k;
	int w;          // of a number, 0 if the program does not say; of `bits`, how many
	K ek; int ew;   // of an array: what it is of,
	long[] dims;    // and how many of them; -1 where only the running program knows
	bool changes;   // of an array: it can be written
	this(K k,int w=0){ this.k=k; this.w=w; }
	bool opEquals(const T b)const{ return k==b.k&&w==b.w&&(k!=K.array||ek==b.ek&&ew==b.ew&&dims==b.dims); }
	size_t toHash()const nothrow @safe{ return k*64+w; }
	bool whole()const{ return k==K.int_||k==K.uint_; }
	bool truth()const{ return k==K.bool_||k==K.bit; }
	bool number()const{ return whole||truth||k==K.float_; }
	int width()const{ return w?w:64; }
	T elem()const{ return T(ek,ew); }
	string toString()const{
		string of(K k,int w){
			final switch(k){
				case K.void_: return "void"; case K.bool_: return "bool"; case K.bit: return "bit"; case K.bits: return format("bit[%s]",w);
				case K.int_: return w?format("int[%s]",w):"int"; case K.uint_: return w?format("uint[%s]",w):"uint"; case K.float_: return w?format("float[%s]",w):"float";
				case K.angle: return w?format("angle[%s]",w):"angle"; case K.duration: return "duration"; case K.array: return "array";
			}
		}
		return k==K.array?format("array[%s, %-(%s, %)]",of(ek,ew),dims.map!(d=>d<0?"_":d.to!string)):of(k,w);
	}
}
struct V{
	T t;
	Pos at;
	bool known;       // what it is, is known now:
	long i;           // a whole number, a truth value, an angle, up to 64 bits (the first is the lowest)
	double r=0;       // a number with a fraction
	ulong[] w;        // more bits than 64
	string code;      // else D code for it
	const(QaNum)[] num; // or, in the definition of a gate, how it comes from the arguments
}
string dString(string s){
	auto r=appender!string();
	r~='"';
	foreach(dchar c;s) if(c=='"'||c=='\\'){ r~='\\'; r~=c; }else if(c<32||c==127) r~=format("\\x%02x",cast(uint)c); else r~=c;
	r~='"';
	return r[];
}
string dNumber(double x){
	import std.math : isNaN, isInfinity, signbit;
	if(isNaN(x)) return "double.nan";
	if(isInfinity(x)) return x<0?"(-double.infinity)":"double.infinity";
	return signbit(x)?format("(%a)",x):format("%a",x);
}
enum uint none=uint.max;
// A name of the program.
final class Sym{
	enum Is: ubyte{ value, variable, qubits, gate, sub }
	Is k;
	string name;
	Pos at;
	T t;
	V v;              // a value that is known, or that is not to be assigned to
	string d;         // of a variable, where it is in D; of qubits that only the running program knows, their list
	uint mem=none;    // of bits in the memory that the table of gates knows: the first word
	bool known;       // of qubits: which they are,
	uint[] list;      // by their numbers
	long n;           // and how many, -1 if only the running program knows
	bool single;      // a qubit and not a register
	uint gate;
	Sub sub;
	bool fixed;       // is not to be assigned to
	bool outside;     // of the outermost scope
	string[] bitAt;   // of an alias of bits: where they are (as the words and the bit)
	this(Is k,string name,Pos at){ this.k=k; this.name=name; this.at=at; }
}
final class Sub{
	string d;
	Sym[] params;
	bool[] quantum;
	T result;
}
// Qubits that a gate is done to.
struct Q{
	Pos at;
	bool known, single;
	uint[] list;
	long n;
	string code;
}

// Words that are written one after the other.
struct Words{
	uint[] a;
	size_t length;
	private void room(size_t n){ if(length+n>a.length) a.length=max(1024,2*a.length,length+n); }
	void opOpAssign(string op:"~")(uint x){ room(1); a[length++]=x; }
	void opOpAssign(string op:"~")(scope const(uint)[] x){ room(x.length); a[length..length+x.length]=x[]; length+=x.length; }
	ref uint opIndex(size_t k){ return a[k]; }
	uint[] all(){ return a[0..length]; }
}
// What a program becomes.
struct Compiled{
	const(ubyte)[] words;  // the table of its gates (see `qaLoad`)
	string code;           // the main module, for a program that is more than that: null if it is not
	const(uint)[] untold;  // the bits that a measurement of hqir's own goes to
	// (`after`: the module that `vmMatched` in hqir2d.d gives, for a circuit that a program of HQIR became.)
	string matched(string after){ return (code.length?code:"void slqEntry0(){ qaBegin(); qaUntilEnd(&qaWhole); qaShow_(qaShownOf()); }\n")~after; }
	// The module of the program. (`file`: that of the words, for `import`; null: slq2d hands them over, see `slqWords` in slq2d.d.)
	string program(string file,bool json){
		return format("void qaShow_(const(QaShown)[] shown){ qaPrint(shown,%s); }\n",json?"&slqJsonState":"null")
			~(code.length?code:"void slqEntry0(){ if(!qaDraw()){ qaBegin(); qaUntilEnd(&qaWhole); } qaShow_(qaShownOf()); }\n")
			~format("int main(string[] args){ qaLoad(%s); %sreturn slqMain(args,[&slqEntry0]); }\n",file.length?format("cast(immutable(ubyte)[])import(%(%s%))",[file]):"slqWords()",json?"slqJsonStream=true; ":"");
	}
}

final class Translator{
	Parser parser;
	string[string] inputs;
	bool onlyBits; // `--bits`: the qubits are not printed
	private bool[string] usedInputs;
	this(Parser p){ import std.process : environment; parser=p; scopes=[Scope.init]; noTable=environment.get("SLQ2D_QASM_TABLE","")=="0"; }
	private bool two(){ return parser.version_<3; }

	// ---- The table (see `qaRun`) ----
	private Words main_, called;
	private QaM[] matrices;
	private uint[QaM] matrixAt;
	private uint qubits, words;     // how many qubits, and words for bits
	private size_t written;         // of `main_`, what the D code goes through already,
	private uint[] pieces;          // piece by piece: from where to where each is
	// ---- The D code ----
	private Appender!string body_, decls;
	private Appender!string* into;
	private bool inSub, dynamic;    // `dynamic`: there is D code
	private uint counter;
	private uint loops;
	private T result;               // of the subroutine
	private string[] places, lines; // for what fails
	private uint[string] placeAt;
	private QaGate[] gates;
	private bool[] neededGates;
	// ---- Names ----
	private struct Scope{ Sym[string] of; bool closed; } // `closed`: of a gate or a subroutine, which do not see the variables around them
	private Scope[] scopes;
	private bool inGate;
	private Sym[] outputs;          // what is printed, in the order of the program
	private bool anyOutput;
	private uint[uint] hardware;    // the numbers after `$`
	private Sym hardwareSym;

	private void line(string s){ *into~=s; *into~="\n"; }
	private string fresh(string what){ return format("%s%s",what,counter++); }
	private static string plainName(string s){ string r; foreach(dchar c;s) r~=c<128?cast(char)c:'_'; return r; }
	private uint place(Pos at){
		auto p=placeOf(at);
		auto key=p.where~"\t"~p.line~"\t"~p.marks;
		if(auto k=key in placeAt) return *k;
		places~=format("%s\t%s\t%s",p.where,lines.length,p.marks);
		lines~=p.line;
		return placeAt[key]=cast(uint)places.length;
	}
	private void flush(){
		if(main_.length>written){ dynamic=true; line(format("qaPart(%s);",pieces.length/2)); pieces~=[cast(uint)written,cast(uint)main_.length]; written=main_.length; }
	}

	private Sym lookup(string name,Pos at,bool must=true){
		bool closed=false;
		foreach_reverse(k,ref s;scopes){
			if(auto r=name in s.of){
				if(closed&&(r.k==Sym.Is.variable||r.k==Sym.Is.qubits)){
					if(must) fail(at,"`"~name~"` is a variable of the program, which a "~(inGate?"gate":"subroutine")~" does not see");
					return null;
				}
				return *r;
			}
			if(s.closed) closed=true;
		}
		if(must) fail(at,"`"~name~"` is not defined");
		return null;
	}
	private void declare(Sym s){
		s.outside=scopes.length==1;
		if(auto r=s.name in scopes[$-1].of) if(!(r.k==Sym.Is.gate&&s.k==Sym.Is.gate&&r.gate<QaG.defined)) fail(s.at,"`"~s.name~"` is defined twice");
		scopes[$-1].of[s.name]=s;
	}
	private void inScope(scope void delegate() f,bool closed=false){
		scopes~=Scope(null,closed);
		scope(exit) scopes=scopes[0..$-1].dup;
		f();
	}

	// ---- Values ----
	private static V ofInt(long i,Pos at,T t=T(K.int_)){ V v; v.t=t; v.at=at; v.known=true; v.i=i; return v; }
	private static V ofReal(double r,Pos at,T t=T(K.float_)){ V v; v.t=t; v.at=at; v.known=true; v.r=r; return v; }
	private static V ofBool(bool b,Pos at,K k=K.bool_){ V v; v.t=T(k,1); v.at=at; v.known=true; v.i=b; return v; }
	private static V ofCode(string s,T t,Pos at){ V v; v.t=t; v.at=at; v.code=s; return v; }
	private static string dType(T t){
		final switch(t.k){
			case K.void_: return "void";
			case K.bool_, K.bit: return "bool";
			case K.bits: return t.w<=64?"ulong":"ulong[]";
			case K.int_: return "long";
			case K.uint_, K.angle: return "ulong";
			case K.float_, K.duration: return "double";
			case K.array: return format("QaArr!(%s,%s)",dType(t.elem),t.dims.length);
		}
	}
	// D code for a value.
	private string code(V v){
		if(v.num.length) fail(v.at,"this cannot depend on the arguments of a gate");
		if(!v.known) return v.code;
		final switch(v.t.k){
			case K.void_, K.array: assert(0);
			case K.bool_, K.bit: return v.i?"true":"false";
			case K.bits:
				if(v.t.w>64) return format("[%-(0x%xUL,%)UL]",v.w);
				return format("0x%xUL",cast(ulong)v.i);
			case K.int_: return v.i==long.min?"long.min":v.i<0?format("(%sL)",v.i):format("%sL",v.i);
			case K.uint_, K.angle: return format("%sUL",cast(ulong)v.i);
			case K.float_, K.duration: return dNumber(v.r);
		}
	}
	private T resolve(Ty ty){
		int size(int least=1,int most=64){
			if(!ty.size) return 0;
			immutable n=constant(ty.size,"the size of a type");
			if(n<least) fail(ty.size.at,format("a size of %s",n));
			if(n>most) fail(ty.size.at,most==64?format("numbers of more than 64 bits are not supported"):"a register of that size is too large");
			return cast(int)n;
		}
		final switch(ty.k){
			case TK.bit: { if(!ty.size) return T(K.bit,1); return T(K.bits,size(0,1<<24)); }
			case TK.bool_: return T(K.bool_,1);
			case TK.int_: return T(K.int_,size());
			case TK.uint_: return T(K.uint_,size());
			case TK.float_:{
				immutable n=size();
				if(n!=0&&n!=32&&n!=64) fail(ty.at,"of `float`, 32 and 64 bits are supported");
				return T(K.float_,n);
			}
			case TK.angle: return T(K.angle,size());
			case TK.complex: fail(ty.at,"complex numbers are not supported");
			case TK.duration, TK.stretch: return T(K.duration);
			case TK.void_: return T(K.void_);
			case TK.qubit: fail(ty.at,"a qubit is not a value");
			case TK.array:{
				auto e=resolve(ty.of);
				if(e.k==K.array||e.k==K.bits||e.k==K.bit||e.k==K.void_) fail(ty.of.at,"an array of `"~e.toString~"` is not possible");
				T r;
				r.k=K.array; r.ek=e.k; r.ew=e.w; r.changes=!ty.readonly;
				if(ty.rank){
					immutable n=constant(ty.rank,"the number of dimensions");
					if(n<1||n>7) fail(ty.rank.at,"an array has one to seven dimensions");
					r.dims=repeatDims(n);
				}else{
					if(ty.dims.length<1||ty.dims.length>7) fail(ty.at,"an array has one to seven dimensions");
					foreach(d;ty.dims){
						immutable n=constant(d,"the size of an array");
						if(n<0||n>1L<<32) fail(d.at,format("an array of %s elements",n));
						r.dims~=n;
					}
				}
				return r;
			}
		}
	}
	private static long[] repeatDims(long n){ auto r=new long[cast(size_t)n]; r[]=-1; return r; }
	// A whole number that is known now.
	private long constant(E e,string what){
		auto v=expr(e);
		if(v.known&&v.t.k==K.float_&&v.r==qaTrunc(v.r)&&two) return qaTrunc(v.r);
		if(!v.known||!v.t.whole&&!v.t.truth) fail(e.at,what~" has to be a whole number that is known before the program runs");
		return v.i;
	}
	private noreturn mismatch(V v,T to){ fail(v.at,"`"~v.t.toString~"` cannot be converted to `"~to.toString~"`"); }
	// A value as another type. (`asked`: with the name of the type before it, which allows more.)
	private V convert(V v,T t,bool asked=false){
		if(v.t==t&&t.k!=K.array) return v;
		V r; r.t=t; r.at=v.at; r.known=v.known;
		if(v.t.k==K.void_) fail(v.at,"this has no value");
		if(v.t.k==K.array||t.k==K.array){
			if(v.t.k==t.k&&v.t.ek==t.ek&&v.t.ew==t.ew&&v.t.dims.length==t.dims.length){
				foreach(k,d;t.dims) if(d>=0&&v.t.dims[k]>=0&&d!=v.t.dims[k]) mismatch(v,t);
				r=v; r.t=t;
				return r;
			}
			mismatch(v,t);
		}
		if(v.num.length){
			if(t.k!=K.float_) fail(v.at,"this cannot depend on the arguments of a gate");
			r.num=v.num; r.known=false;
			return r;
		}
		immutable c=v.known?"":v.code;
		void whole(){ // to a whole number, from one of that many bits
			if(v.known){ r.i=t.k==K.int_?qaS(v.t.k==K.float_?qaTrunc(v.r):v.i,t.w):cast(long)qaUn(v.t.k==K.float_?qaTrunc(v.r):v.i,t.w); return; }
			auto x=v.t.k==K.float_?"qaTrunc("~c~")":t.k==K.int_?"cast(long)("~c~")":"cast(ulong)("~c~")";
			// (Is it one already?)
			immutable from=v.t.truth?1:v.t.k==K.bits?v.t.w:v.t.width;
			immutable fits=v.t.k!=K.float_&&(t.width==64||(v.t.k==K.int_?t.k==K.int_&&t.width>=from:t.width>=from+(t.k==K.int_?1:0)));
			r.code=fits?x:t.k==K.int_?format("qaS(cast(long)(%s),%s)",x,t.w):format("qaUn(cast(ulong)(%s),%s)",x,t.w);
		}
		final switch(t.k){
			case K.void_, K.array: assert(0);
			case K.bool_, K.bit:
				if(v.t.k==K.duration) mismatch(v,t);
				if(v.t.k==K.bits&&!asked&&v.t.w!=1) mismatch(v,t);
				if(v.known) r.i=v.t.k==K.float_?v.r!=0:v.t.k==K.bits&&v.t.w>64?v.w.any!(x=>x!=0):v.i!=0;
				else if(v.t.truth) r.code=c;
				else r.code=v.t.k==K.bits&&v.t.w>64?"qaAnyBit("~c~")":"(("~c~")!=0)";
				return r;
			case K.int_, K.uint_:
				if(v.t.k==K.angle||v.t.k==K.duration) mismatch(v,t);
				if(v.t.k==K.bits){
					if(v.t.w>64||(t.w&&v.t.w>t.w)) mismatch(v,t);
					if(t.w&&t.w!=v.t.w&&!asked) mismatch(v,t);
				}
				whole();
				return r;
			case K.float_:
				if(v.t.k==K.duration||v.t.k==K.bits) mismatch(v,t);
				if(v.t.k==K.angle){ if(v.known) r.r=qaRadians(v.i,v.t.w); else r.code=format("qaRadians(%s,%s)",c,v.t.w); return r; }
				if(v.known) r.r=qaF(v.t.k==K.float_?v.r:v.t.k==K.uint_?cast(double)cast(ulong)v.i:cast(double)v.i,t.w);
				else{
					auto x=v.t.k==K.float_?c:"cast(double)("~c~")";
					r.code=t.w==32&&!(v.t.k==K.float_&&v.t.w==32)?"qaF("~x~",32)":x;
				}
				return r;
			case K.angle:
				if(v.t.k==K.float_){ if(v.known) r.i=cast(long)qaToAngle(v.r,t.w); else r.code=format("qaToAngle(%s,%s)",c,t.w); return r; }
				if(v.t.k==K.angle){ if(v.known) r.i=cast(long)qaAngleTo(v.i,v.t.w,t.w); else r.code=v.t.width==t.width?c:format("qaAngleTo(%s,%s,%s)",c,v.t.w,t.w); return r; }
				if(v.t.k==K.bits&&v.t.w==t.width){ if(v.known) r.i=v.i; else r.code=c; return r; }
				// (A whole number is one of radians, as `angle a = 0;` has it.)
				if(v.t.whole||v.t.truth) return convert(convert(v,T(K.float_)),t);
				mismatch(v,t);
			case K.bits:
				if(v.t.k==K.bits||v.t.k==K.float_||v.t.k==K.duration) mismatch(v,t); // (of another size)
				if(v.t.truth){ if(!asked&&t.w!=1) mismatch(v,t); }
				else if(t.w>64||v.t.w&&v.t.w!=t.w) mismatch(v,t);
				if(t.w>64){ if(v.known){ r.w=new ulong[(t.w+63)/64]; r.w[0]=v.i; }else r.code=format("qaWide(%s,%s)",c,t.w); return r; }
				if(v.known) r.i=cast(long)(t.w?qaUn(v.i,t.w):0);
				else r.code=t.w?format("qaUn(cast(ulong)(%s),%s)",c,t.w):"0UL";
				return r;
			case K.duration:
				mismatch(v,t);
		}
	}
	private V truth(V v){ if(v.t.k==K.bits&&v.t.w>1||v.t.k==K.array||v.t.k==K.duration) fail(v.at,"expected a truth value, not `"~v.t.toString~"`"); return convert(v,T(K.bool_,1),true); }
	private V real_(V v){
		if(v.t.k==K.float_) return v;
		if(!v.t.number&&v.t.k!=K.angle) fail(v.at,"expected a number, not `"~v.t.toString~"`");
		return convert(v,T(K.float_));
	}
	private static const(QaNum)[] numOf(V v){ return v.known?[QaNum(QaOp.number,v.r)]:v.num; }

	private static T common(T a,T b){
		immutable wa=a.truth?1:a.width, wb=b.truth?1:b.width, w=max(wa,wb);
		if(w<=32) return a.k==K.uint_&&wa==32||b.k==K.uint_&&wb==32?T(K.uint_,32):T(K.int_,32);
		// (Where the program names no width, arithmetic is that of 64 bits with a sign.)
		return a.k==K.uint_&&a.w==w||b.k==K.uint_&&b.w==w?T(K.uint_,w):T(K.int_,w);
	}
	private V unary(string op,V a,Pos at){
		if(op=="!"){
			a=truth(a);
			return a.known?ofBool(!a.i,at):ofCode("(!"~code(a)~")",T(K.bool_,1),at);
		}
		if(op=="~"){
			if(a.t.truth) return a.known?ofBool(!a.i,at,a.t.k):ofCode("(!"~code(a)~")",a.t,at);
			if(a.t.k==K.bits&&a.t.w>64){
				if(!a.known) return ofCode(format("qaNotW(%s,%s)",code(a),a.t.w),a.t,at);
				V r=a; r.at=at; r.w=a.w.map!(x=>~x).array;
				if(a.t.w%64) r.w[$-1]&=(1UL<<a.t.w%64)-1;
				return r;
			}
			if(!a.t.whole&&a.t.k!=K.bits&&a.t.k!=K.angle) fail(at,"`~` of `"~a.t.toString~"`");
			if(a.t.k==K.bits&&a.t.w==0) return a;
			immutable sign=a.t.k==K.int_;
			if(a.known) return ofInt(sign?qaS(~a.i,a.t.w):cast(long)qaUn(~a.i,a.t.w),at,a.t);
			return ofCode(sign?format("qaS(~(%s),%s)",code(a),a.t.w):format("qaUn(~(%s),%s)",code(a),a.t.w),a.t,at);
		}
		if(op=="+"){ if(!a.t.number&&a.t.k!=K.angle&&a.t.k!=K.duration) fail(at,"`+` of `"~a.t.toString~"`"); return a; }
		if(a.t.k==K.angle) return a.known?ofInt(cast(long)qaUn(-a.i,a.t.w),at,a.t):ofCode(format("qaUn(-(%s),%s)",code(a),a.t.w),a.t,at);
		if(a.t.k==K.float_||a.t.k==K.duration){
			if(a.num.length){ V r=a; r.at=at; r.num=a.num~QaNum(QaOp.neg); return r; }
			return a.known?ofReal(-a.r,at,a.t):ofCode("(-"~code(a)~")",a.t,at);
		}
		if(!a.t.number) fail(at,"`-` of `"~a.t.toString~"`");
		return binary("-",ofInt(0,at,T(K.int_,1)),a,at);
	}
	private V compare(string op,V a,V b,Pos at){
		static bool holds(X)(string op,X a,X b){ final switch(op){ case "==": return a==b; case "!=": return a!=b; case "<": return a<b; case ">": return a>b; case "<=": return a<=b; case ">=": return a>=b; } }
		auto t=T(K.bool_,1);
		V both(T c){ a=convert(a,c,true); b=convert(b,c,true); return ofCode(format("(%s%s%s)",code(a),op,code(b)),t,at); }
		// (Bits beside a number are a number.)
		static bool isBits(T t){ return t.k==K.bits; }
		if(isBits(a.t)&&isBits(b.t)){
			if(a.t.w!=b.t.w) fail(at,format("`%s` and `%s` cannot be compared",a.t,b.t));
			if(a.t.w>64){
				if(op!="=="&&op!="!=") fail(at,"registers of more than 64 bits can only be compared for being equal");
				if(a.known&&b.known) return ofBool((a.w==b.w)==(op=="=="),at);
				return ofCode(format("(%s[]%s%s[])",code(a),op,code(b)),t,at);
			}
			if(a.known&&b.known) return ofBool(holds(op,cast(ulong)a.i,cast(ulong)b.i),at);
			return ofCode(format("(%s%s%s)",code(a),op,code(b)),t,at);
		}
		if(isBits(a.t)&&a.t.w>64||isBits(b.t)&&b.t.w>64){
			auto w=isBits(a.t)?a:b, n=isBits(a.t)?b:a;
			if(two&&n.t.k==K.float_&&n.known) n=ofInt(qaTrunc(n.r),n.at,T(K.uint_,64));
			if(op!="=="&&op!="!="||!n.t.whole&&!n.t.truth) fail(at,"registers of more than 64 bits can only be compared for being equal");
			return ofCode(format("(%sqaIsNumber(%s,cast(ulong)(%s)))",op=="!="?"!":"",code(w),code(n)),t,at);
		}
		if(isBits(a.t)){ a=convert(a,T(K.uint_,a.t.w?a.t.w:1),true); }
		if(isBits(b.t)){ b=convert(b,T(K.uint_,b.t.w?b.t.w:1),true); }
		if(a.t.k==K.angle||b.t.k==K.angle){
			auto c=a.t.k!=K.angle?b.t:b.t.k!=K.angle?a.t:a.t.width>=b.t.width?a.t:b.t;
			if(a.t.k==K.duration||b.t.k==K.duration) fail(at,format("`%s` and `%s` cannot be compared",a.t,b.t));
			auto r=both(c);
			return a.known&&b.known?ofBool(holds(op,cast(ulong)a.i,cast(ulong)b.i),at):r;
		}
		if((a.t.k==K.duration)!=(b.t.k==K.duration)||a.t.k==K.array||b.t.k==K.array||a.t.k==K.void_||b.t.k==K.void_) fail(at,format("`%s` and `%s` cannot be compared",a.t,b.t));
		if(a.t.k==K.float_||b.t.k==K.float_||a.t.k==K.duration){
			if(a.num.length||b.num.length) fail(at,"this cannot depend on the arguments of a gate");
			auto r=both(a.t.k==K.duration?a.t:T(K.float_));
			return a.known&&b.known?ofBool(holds(op,a.r,b.r),at):r;
		}
		auto c=common(a.t,b.t);
		auto r=both(c);
		if(a.known&&b.known) return ofBool(c.k==K.uint_?holds(op,cast(ulong)a.i,cast(ulong)b.i):holds(op,a.i,b.i),at);
		return r;
	}
	private V binary(string op,V a,V b,Pos at){
		switch(op){
			case "&&","||":{
				a=truth(a); b=truth(b);
				if(a.known){ if((a.i!=0)==(op=="||")) return ofBool(op=="||",at); b.at=at; return b; }
				return ofCode(format("(%s%s%s)",code(a),op,code(b)),T(K.bool_,1),at);
			}
			case "==","!=","<",">","<=",">=": return compare(op,a,b,at);
			default: break;
		}
		noreturn cannot(){ fail(at,format("`%s` of `%s` and `%s`",op,a.t,b.t)); }
		if(a.t.k==K.array||b.t.k==K.array||a.t.k==K.void_||b.t.k==K.void_) cannot();
		if(op=="<<"||op==">>"){
			if(!b.t.whole&&!b.t.truth) cannot();
			if(b.known&&b.i<0) fail(b.at,"a shift by a negative number");
			auto t=a.t.truth?T(K.uint_,1):a.t;
			if(!t.whole&&t.k!=K.bits&&t.k!=K.angle) cannot();
			if(t.k==K.bits&&t.w>64) return ofCode(format("qaShiftW(%s,%s,%scast(long)(%s))",code(a),t.w,op=="<<"?"":"-",code(b)),t,at);
			a=convert(a,t,true);
			if(t.k==K.bits&&t.w==0) return a;
			immutable sign=t.k==K.int_;
			if(a.known&&b.known){
				immutable by=cast(ulong)b.i;
				if(op=="<<") return ofInt(sign?qaS(cast(long)qaShl(a.i,by,64),t.w):cast(long)qaShl(a.i,by,t.w),at,t);
				return ofInt(sign?qaSar(a.i,by):cast(long)qaShr(a.i,by),at,t);
			}
			auto by="cast(ulong)("~code(b)~")";
			if(op=="<<") return ofCode(sign?format("qaS(cast(long)qaShl(%s,%s,64),%s)",code(a),by,t.w):format("qaShl(%s,%s,%s)",code(a),by,t.w),t,at);
			return ofCode(sign?format("qaSar(%s,%s)",code(a),by):format("qaShr(%s,%s)",code(a),by),t,at);
		}
		if(op=="&"||op=="|"||op=="^"){
			T t;
			if(a.t.truth&&b.t.truth) t=a.t.k==K.bit||b.t.k==K.bit?T(K.bit,1):a.t;
			else if(a.t.k==K.bits&&b.t.k==K.bits){ if(a.t.w!=b.t.w) cannot(); t=a.t; }
			else if(a.t.k==K.bits&&(b.t.whole||b.t.truth)) t=a.t;
			else if(b.t.k==K.bits&&(a.t.whole||a.t.truth)) t=b.t;
			else if(a.t.k==K.angle&&b.t.k==K.angle) t=a.t.width>=b.t.width?a.t:b.t;
			else if((a.t.whole||a.t.truth)&&(b.t.whole||b.t.truth)) t=a.t.w==b.t.w&&a.t.k==b.t.k?a.t:common(a.t,b.t);
			else cannot();
			// (A number beside bits, such as `c & 3`: the bits of the number.)
			V as(V v){
				if(t.k==K.bits&&t.w<=64&&(v.t.whole||v.t.truth)){
					if(v.known) return ofInt(cast(long)qaUn(v.i,t.w),v.at,t);
					return ofCode(format("qaUn(cast(ulong)(%s),%s)",code(v),t.w),t,v.at);
				}
				return convert(v,t,true);
			}
			a=as(a); b=as(b);
			if(t.k==K.bits&&t.w>64) return ofCode(format("qaEach!%s(%s,%s)",dString(op),code(a),code(b)),t,at);
			if(a.known&&b.known) return ofInt(op=="&"?a.i&b.i:op=="|"?a.i|b.i:a.i^b.i,at,t);
			return ofCode(format("%s(%s%s%s)",t.truth?"cast(bool)":"",code(a),op,code(b)),t,at);
		}
		// Arithmetic.
		if(a.t.k==K.duration||b.t.k==K.duration){
			if(a.t.k==K.duration&&b.t.k==K.duration&&(op=="+"||op=="-"||op=="/")){
				auto t=op=="/"?T(K.float_):a.t;
				if(a.known&&b.known) return ofReal(op=="+"?a.r+b.r:op=="-"?a.r-b.r:a.r/b.r,at,t);
				return ofCode(format("(%s%s%s)",code(a),op,code(b)),t,at);
			}
			if(op=="*"&&(a.t.number||b.t.number)||op=="/"&&b.t.number){
				auto x=a.t.k==K.duration?a:real_(a), y=b.t.k==K.duration?b:real_(b);
				if(x.known&&y.known) return ofReal(op=="*"?x.r*y.r:x.r/y.r,at,T(K.duration));
				return ofCode(format("(%s%s%s)",code(x),op,code(y)),T(K.duration),at);
			}
			cannot();
		}
		if(a.t.k==K.bits||b.t.k==K.bits){
			// (Bits beside a number are a number.)
			if(a.t.k==K.bits){ if(a.t.w>64||a.t.w==0) cannot(); a=convert(a,T(K.uint_,a.t.w),true); }
			if(b.t.k==K.bits){ if(b.t.w>64||b.t.w==0) cannot(); b=convert(b,T(K.uint_,b.t.w),true); }
		}
		if(a.t.k==K.angle||b.t.k==K.angle){
			auto t=a.t.k!=K.angle?b.t:b.t.k!=K.angle?a.t:a.t.width>=b.t.width?a.t:b.t;
			V ring(V x,V y,T t){
				if(op=="/"&&y.known&&y.i==0) fail(at,"division by zero");
				if(x.known&&y.known){
					immutable p=cast(ulong)x.i, q=cast(ulong)y.i;
					return ofInt(cast(long)qaUn(op=="+"?p+q:op=="-"?p-q:op=="*"?p*q:p/q,t.w),at,t);
				}
				if(op=="/") return ofCode(format("qaDivU(%s,%s,%s)",code(x),code(y),place(at)),t,at);
				return ofCode(format("qaUn(%s%s%s,%s)",code(x),op,code(y),t.w),t,at);
			}
			if(a.t.k==K.angle&&b.t.k==K.angle){
				if(op=="+"||op=="-") return ring(convert(a,t),convert(b,t),t);
				if(op=="/") return ring(convert(a,t),convert(b,t),T(K.uint_,t.w));
			}else if((op=="+"||op=="-")&&(a.t.number||b.t.number)) return ring(convert(a,t),convert(b,t),t);
			else if((a.t.whole||a.t.truth||b.t.whole||b.t.truth)&&(op=="*"||op=="/"&&a.t.k==K.angle)){
				V count(V v){ return convert(v,T(K.uint_,t.w),true); }
				return ring(a.t.k==K.angle?a:count(a),b.t.k==K.angle?b:count(b),t);
			}
			// (Else in radians.)
			a=real_(a); b=real_(b);
		}
		if(a.t.k==K.float_||b.t.k==K.float_){
			auto t=T(K.float_,(a.t.k!=K.float_||a.t.w==32)&&(b.t.k!=K.float_||b.t.w==32)?32:0);
			a=real_(a); b=real_(b);
			static import std.math;
			if(a.num.length||b.num.length){
				V r; r.t=T(K.float_); r.at=at;
				QaOp o;
				switch(op){ case "+": o=QaOp.add; break; case "-": o=QaOp.sub; break; case "*": o=QaOp.mul; break; case "/": o=QaOp.div; break; case "**": o=QaOp.pow; break; case "%": o=QaOp.mod; break; default: cannot(); }
				r.num=numOf(a)~numOf(b)~QaNum(o);
				return r;
			}
			if(a.known&&b.known){
				double r;
				switch(op){ case "+": r=a.r+b.r; break; case "-": r=a.r-b.r; break; case "*": r=a.r*b.r; break; case "/": r=a.r/b.r; break; case "**": r=std.math.pow(a.r,b.r); break; case "%": r=std.math.fmod(a.r,b.r); break; default: cannot(); }
				if(op=="/"&&b.r==0) fail(at,"division by zero");
				return ofReal(qaF(r,t.w),at,t);
			}
			auto c=op=="**"?format("slqPowF(%s,%s)",code(a),code(b)):op=="%"?format("slqModF(%s,%s)",code(a),code(b)):format("(%s%s%s)",code(a),op,code(b));
			c=c.replace("slqPowF","qaPowF").replace("slqModF","qaModF");
			return ofCode(t.w==32?"qaF("~c~",32)":c,t,at);
		}
		auto t=common(a.t,b.t);
		a=convert(a,t,true); b=convert(b,t,true);
		immutable sign=t.k==K.int_;
		if((op=="/"||op=="%")&&b.known&&b.i==0) fail(at,"division by zero");
		if(a.known&&b.known){
			long r;
			switch(op){
				case "+": r=cast(long)(cast(ulong)a.i+cast(ulong)b.i); break;
				case "-": r=cast(long)(cast(ulong)a.i-cast(ulong)b.i); break;
				case "*": r=cast(long)(cast(ulong)a.i*cast(ulong)b.i); break;
				case "/": r=sign?(b.i==-1?cast(long)(0-cast(ulong)a.i):a.i/b.i):cast(long)(cast(ulong)a.i/cast(ulong)b.i); break;
				case "%": r=sign?(b.i==-1?0:a.i%b.i):cast(long)(cast(ulong)a.i%cast(ulong)b.i); break;
				case "**":
					// (2 ** -1, as an angle or a power of a gate has it.)
					if(sign&&b.i<0){ static import std.math; return ofReal(std.math.pow(cast(double)a.i,cast(double)b.i),at); }
					r=qaPowI(a.i,b.i);
					break;
				default: cannot();
			}
			return ofInt(sign?qaS(r,t.w):cast(long)qaUn(r,t.w),at,t);
		}
		string c;
		switch(op){
			case "+","-","*": c=format("(%s%s%s)",code(a),op,code(b)); break;
			case "/","%": c=format("%s%s(%s,%s,%s)",op=="/"?"qaDiv":"qaMod",sign?"S":"U",code(a),code(b),place(at)); break;
			case "**": c=sign?format("qaPowI(%s,%s)",code(a),code(b)):format("cast(ulong)qaPowI(cast(long)(%s),cast(long)(%s))",code(a),code(b)); break;
			default: cannot();
		}
		if(t.width<64) c=sign?format("qaS(%s,%s)",c,t.w):format("qaUn(%s,%s)",c,t.w);
		return ofCode(c,t,at);
	}
	private V call(E e){
		static import std.math;
		immutable name=e.s;
		if(auto s=lookup(name,e.at,false)){
			if(s.k==Sym.Is.sub) return invoke(s,e.a,e.at);
			if(s.k!=Sym.Is.value) fail(e.at,s.k==Sym.Is.gate?"`"~name~"` is a gate, which has no value":"`"~name~"` is not a function");
		}
		void count(size_t n){ if(e.a.length!=n) fail(e.at,format("`%s` takes %s argument%s, not %s",name,n,n==1?"":"s",e.a.length)); }
		V of(QaOp o,string d,double function(double) f,bool least=false,bool most=false){
			count(1);
			auto a=real_(expr(e.a[0]));
			if(a.num.length){ V r; r.t=T(K.float_); r.at=e.at; r.num=a.num~QaNum(o); return r; }
			if(a.known) return ofReal(f(a.r),e.at);
			return ofCode(d~"("~code(a)~")",T(K.float_),e.at);
		}
		switch(name){
			case "sin": return of(QaOp.sin,"qaSin",(double x)=>qaCis(x).im);
			case "cos": return of(QaOp.cos,"qaCos",(double x)=>qaCis(x).re);
			case "tan": return of(QaOp.tan,"qaTan",(double x)=>std.math.tan(x));
			case "exp": return of(QaOp.exp,"qaExp",(double x)=>std.math.exp(x));
			case "sqrt": return of(QaOp.sqrt,"qaSqrt",(double x)=>std.math.sqrt(x));
			case "arcsin","asin": return of(QaOp.asin,"qaAsin",(double x)=>std.math.asin(x));
			case "arccos","acos": return of(QaOp.acos,"qaAcos",(double x)=>std.math.acos(x));
			case "arctan","atan": return of(QaOp.atan,"qaAtan",(double x)=>std.math.atan(x));
			case "ln": if(two) goto case "log"; break;
			case "log": return of(QaOp.log,"qaLog",(double x)=>std.math.log(x));
			default: break;
		}
		if(!two) switch(name){
			case "ceiling": return of(QaOp.ceil,"qaCeil",(double x)=>std.math.ceil(x));
			case "floor": return of(QaOp.floor,"qaFloor",(double x)=>std.math.floor(x));
			case "mod":{
				count(2);
				return binary("%",expr(e.a[0]),expr(e.a[1]),e.at);
			}
			case "popcount":{
				count(1);
				auto a=expr(e.a[0]);
				if(!a.t.truth&&a.t.k!=K.bits&&!a.t.whole&&a.t.k!=K.angle) fail(e.at,"`popcount` of `"~a.t.toString~"`");
				import core.bitop : popcnt;
				auto t=T(K.uint_);
				if(a.t.k==K.bits&&a.t.w>64) return a.known?ofInt(a.w.map!(x=>popcnt(x)).sum,e.at,t):ofCode("qaCountW("~code(a)~")",t,e.at);
				if(a.known) return ofInt(popcnt(qaUn(a.i,a.t.w)),e.at,t);
				return ofCode(format("qaCount(qaUn(cast(ulong)(%s),%s))",code(a),a.t.truth?1:a.t.w),t,e.at);
			}
			case "rotl","rotr":{
				count(2);
				auto a=expr(e.a[0]), by=expr(e.a[1]);
				if(a.t.k!=K.bits&&a.t.k!=K.uint_&&a.t.k!=K.angle||!by.t.whole&&!by.t.truth) fail(e.at,format("`%s` of `%s` and `%s`",name,a.t,by.t));
				if(by.t.k!=K.int_) by=convert(by,T(K.int_,64),true);
				if(name=="rotr") by=unary("-",by,by.at);
				if(a.t.k==K.bits&&a.t.w>64) return ofCode(format("qaRotW(%s,%s,%s)",code(a),a.t.w,code(by)),a.t,e.at);
				immutable n=a.t.k==K.bits?a.t.w:a.t.width;
				if(a.known&&by.known) return ofInt(cast(long)qaRotl(a.i,n,by.i),e.at,a.t);
				return ofCode(format("qaRotl(%s,%s,%s)",code(a),n,code(by)),a.t,e.at);
			}
			case "sizeof":{
				if(e.a.length!=1&&e.a.length!=2) count(2);
				auto a=expr(e.a[0]);
				if(a.t.k!=K.array) fail(e.at,"`sizeof` is of an array, not of `"~a.t.toString~"`");
				immutable d=e.a.length==2?constant(e.a[1],"the dimension"):0;
				if(d<0||d>=a.t.dims.length) fail(e.a[$-1].at,format("an array of %s dimensions",a.t.dims.length));
				auto t=T(K.uint_);
				return a.t.dims[cast(size_t)d]>=0?ofInt(a.t.dims[cast(size_t)d],e.at,t):ofCode(format("cast(ulong)%s.n[%s]",code(a),d),t,e.at);
			}
			case "real","imag": fail(e.at,"complex numbers are not supported");
			default: break;
		}
		fail(e.at,"`"~name~"` is not defined");
	}
	// The bits of a value that an index names.
	private long[] indices(E ix,long n,out bool single,out bool known,out string dynamic){
		known=true;
		long one(V v){
			if(v.known&&v.t.k==K.float_&&two&&v.r==qaTrunc(v.r)) v=ofInt(qaTrunc(v.r),v.at);
			if(!v.t.whole&&!v.t.truth) fail(v.at,"an index is a whole number, not `"~v.t.toString~"`");
			if(!v.known){ known=false; return 0; }
			long i=v.i;
			if(i<0&&!two&&n>=0) i+=n;
			if(n>=0&&(i<0||i>=n)) fail(v.at,n==0?"an index into nothing":format("the index %s is out of range: there %s %s",v.i,n==1?"is only":"are",n==1?"0":format("0 to %s",n-1)));
			return i;
		}
		if(ix.k==EK.set){ long[] r; foreach(x;ix.a) r~=one(expr(x)); if(!r.length) fail(ix.at,"an index without a value"); return r; }
		if(ix.k==EK.range){
			auto step=ix.a[1]?expr(ix.a[1]):ofInt(1,ix.at);
			if(step.known&&step.i==0) fail(ix.a[1].at,"a range with the step 0");
			if(!step.known){ known=false; return null; }
			if(n<0&&(!ix.a[0]||!ix.a[2])){ known=false; return null; }
			immutable a=ix.a[0]?one(expr(ix.a[0])):step.i>0?0:n-1, b=ix.a[2]?one(expr(ix.a[2])):step.i>0?n-1:0;
			if(!known) return null;
			long[] r;
			for(long i=a;step.i>0?i<=b:i>=b;i+=step.i) r~=i;
			if(!r.length) fail(ix.at,"a range without a number");
			return r;
		}
		single=true;
		auto v=expr(ix);
		immutable i=one(v);
		if(!known){ dynamic=code(v); return null; }
		return [i];
	}
	private V bitsOf(V v,E ix,Pos at){
		if(!v.t.whole&&v.t.k!=K.bits&&v.t.k!=K.angle) fail(at,"`"~v.t.toString~"` has no parts");
		immutable n=v.t.k==K.bits?v.t.w:v.t.width;
		bool single, known; string dynamic;
		auto which=indices(ix,n,single,known,dynamic);
		immutable wide=v.t.k==K.bits&&n>64;
		if(!known){
			if(!single) fail(ix.at,"which bits these are has to be known before the program runs");
			return ofCode(format("qaBit(%s,%s,%s,%s)",wide?code(v):"cast(ulong)("~code(v)~")",dynamic,n,place(ix.at)),T(K.bit,1),at);
		}
		auto t=single?T(K.bit,1):T(K.bits,cast(int)which.length);
		if(v.known){
			auto r=new ulong[max(1,(which.length+63)/64)];
			foreach(j,i;which) if((wide?v.w[cast(size_t)i/64]:cast(ulong)v.i)>>(i%64)&1) r[j/64]|=1UL<<(j%64);
			V x; x.t=t; x.at=at; x.known=true; x.i=cast(long)r[0]; if(t.w>64) x.w=r;
			return x;
		}
		auto c=wide?code(v):"cast(ulong)("~code(v)~")";
		if(single) return ofCode(wide?format("cast(bool)(%s[%s]>>%s&1)",c,which[0]/64,which[0]%64):format("cast(bool)(%s>>%s&1)",c,which[0]),t,at);
		bool row=true;
		foreach(j,i;which) if(i!=which[0]+cast(long)j) row=false;
		if(row&&!wide&&t.w<=64) return ofCode(format("qaUn(%s>>%s,%s)",c,which[0],t.w),t,at);
		return ofCode(format("%s([%-(%s,%)],%s)",t.w<=64?"qaTake":"qaTakeW",which,wide?c:"["~c~"]"),t,at);
	}
	private V indexed(E e){
		auto base=e.a[0];
		if(base.k==EK.name) if(auto s=lookup(base.s,base.at,false)){
			if(s.k==Sym.Is.qubits) fail(e.at,"a qubit is not a value: `measure` gives one");
			if(s.bitAt.length){
				// (An alias: each of its bits is where it is.)
				auto v=ofCode(aliasValue(s),T(K.bits,cast(int)s.bitAt.length),base.at);
				return bitsOf(v,e.a[1],e.at);
			}
		}
		auto v=expr(base);
		foreach(k,ix;e.a[1..$]){
			if(v.t.k!=K.array){
				if(e.a.length-k>2) fail(e.at,"more indices than there are dimensions");
				return bitsOf(v,ix,e.at);
			}
			v=part(v,ix,k?cut:0,e.at);
			if(v.t.k!=K.array) cut=0;
		}
		cut=0;
		return v;
	}
	private size_t cut; // of an index with several numbers: how many dimensions stay, before the next one
	// A part of an array: `at` says which dimension the index is for.
	private V part(V v,E ix,size_t at,Pos where){
		if(at==0) cut=0;
		if(at>=v.t.dims.length) fail(where,"more indices than there are dimensions");
		if(ix.k==EK.set) fail(ix.at,"an array takes a number or a range as an index");
		immutable n=v.t.dims[at];
		bool single, known; string dynamic;
		auto t=v.t;
		if(ix.k==EK.range){
			auto which=indices(ix,n,single,known,dynamic);
			t.dims=t.dims.dup;
			t.dims[at]=known?cast(long)which.length:-1;
			cut++;
			string num(E x,string other){ if(!x) return other; auto y=expr(x); return "cast(long)("~code(y)~")"; }
			return ofCode(format("%s.cut(%s,%s,%s,%s,%s)",code(v),at,num(ix.a[0],"long.min"),num(ix.a[1],"1L"),num(ix.a[2],"long.min"),place(ix.at)),t,where);
		}
		auto which=indices(ix,n,single,known,dynamic);
		auto c=known?format("%sL",which[0]):"cast(long)("~dynamic~")";
		if(t.dims.length==1) return ofCode(format("%s.el(%s,%s)",code(v),c,place(ix.at)),t.elem,where);
		t.dims=t.dims[0..at]~t.dims[at+1..$];
		return ofCode(format("%s.fix!%s(%s,%s)",code(v),at,c,place(ix.at)),t,where);
	}
	private static string aliasValue(Sym s){
		// (Each as `word\tbit`.)
		string[] r;
		foreach(k,b;s.bitAt){ auto w=b.split('\t'); r~=format("(%s>>%s&1)<<%s",w[0],w[1],k%64); }
		if(s.bitAt.length<=64) return "("~r.join("|")~")";
		string[] words;
		foreach(k;0..(r.length+63)/64) words~=r[k*64..min($,k*64+64)].join("|");
		return "["~words.join(",")~"]";
	}
	V expr(E e){
		final switch(e.k){
			case EK.integer:{
				if(two) return ofReal(e.r,e.at);
				if(e.big) fail(e.at,"numbers of more than 64 bits are not supported");
				return ofInt(cast(long)e.i,e.at,e.i>long.max?T(K.uint_,64):T(K.int_));
			}
			case EK.real_: return ofReal(e.r,e.at);
			case EK.bool_: return ofBool(e.b,e.at);
			case EK.bits:{
				// (The first character is the highest bit.)
				V v; v.t=T(K.bits,cast(int)e.s.length); v.at=e.at; v.known=true;
				auto w=new ulong[(e.s.length+63)/64];
				foreach(k,c;e.s){ immutable j=e.s.length-1-k; if(c=='1') w[j/64]|=1UL<<(j%64); }
				v.i=cast(long)w[0];
				if(e.s.length>64) v.w=w;
				return v;
			}
			case EK.name:{
				if(auto s=lookup(e.s,e.at,false)){
					final switch(s.k){
						case Sym.Is.value: { auto v=s.v; v.at=e.at; return v; }
						case Sym.Is.variable: { if(s.bitAt.length) return ofCode(aliasValue(s),T(K.bits,cast(int)s.bitAt.length),e.at); return ofCode(s.d,s.t,e.at); }
						case Sym.Is.qubits: fail(e.at,"a qubit is not a value: `measure` gives one");
						case Sym.Is.gate, Sym.Is.sub: fail(e.at,"`"~e.s~"` is not a value");
					}
				}
				switch(e.s){
					case "pi": return ofReal(3.14159265358979323846,e.at);
					case "π","tau","τ","euler","ℇ": if(two) break; return ofReal(e.s=="π"?3.14159265358979323846:e.s=="tau"||e.s=="τ"?6.28318530717958647693:2.71828182845904523536,e.at);
					default: break;
				}
				lookup(e.s,e.at);
				assert(0);
			}
			case EK.unary: return unary(e.s,expr(e.a[0]),e.at);
			case EK.binary: return binary(e.s,expr(e.a[0]),expr(e.a[1]),e.at);
			case EK.call: return call(e);
			case EK.cast_:{
				auto t=resolve(e.type);
				if(t.k==K.array||t.k==K.void_) fail(e.at,"a value cannot be converted to `"~t.toString~"`");
				auto v=convert(expr(e.a[0]),t,true);
				v.at=e.at;
				return v;
			}
			case EK.index: return indexed(e);
			case EK.measure: return measured(e);
			case EK.hardware: fail(e.at,"a qubit is not a value: `measure` gives one");
			case EK.concat:{
				// Bits beside each other, or arrays.
				V[] all;
				foreach(x;e.a) all~=expr(x);
				if(all[0].t.k==K.array){
					auto t=all[0].t;
					t.dims=t.dims.dup;
					foreach(x;all[1..$]){
						if(x.t.k!=K.array||x.t.ek!=t.ek||x.t.ew!=t.ew||x.t.dims[1..$]!=t.dims[1..$]) fail(x.at,format("`%s` beside `%s`",x.t,t));
						t.dims[0]=t.dims[0]<0||x.t.dims[0]<0?-1:t.dims[0]+x.t.dims[0];
					}
					return ofCode(format("qaBeside(%-(%s,%))",all.map!(x=>code(x))),t,e.at);
				}
				int n=0;
				foreach(ref x;all){ if(x.t.truth) x=convert(x,T(K.bits,1),true); if(x.t.k!=K.bits) fail(x.at,"`++` is of registers and arrays, not of `"~x.t.toString~"`"); n+=x.t.w; }
				return ofCode(format("qaJoin%s([%-(%s,%)],[%-(%s,%)])",n<=64?"":"W",all.map!(x=>x.t.w<=64?"["~code(x)~"]":code(x)),all.map!(x=>x.t.w)),T(K.bits,n),e.at);
			}
			case EK.time:{
				double u;
				switch(e.s){ case "dt","ns": u=1e-9; break; case "us","µs","μs": u=1e-6; break; case "ms": u=1e-3; break; default: u=1; }
				return ofReal(e.r*u,e.at,T(K.duration));
			}
			case EK.quantumCall:{
				auto s=lookup(e.s,e.at);
				if(s.k!=Sym.Is.sub) fail(e.at,"`"~e.s~"` is not a subroutine");
				return invoke(s,e.a,e.at);
			}
			case EK.list, EK.set, EK.range: fail(e.at,"expected a value");
		}
	}

	// ---- Qubits ----
	private uint newQubits(long n,Pos at){
		if(n>1<<24||qubits+n>1<<24) fail(at,"too many qubits");
		immutable r=qubits;
		qubits+=cast(uint)n;
		return r;
	}
	private Q quantum(E e){
		Q r; r.at=e.at;
		switch(e.k){
			case EK.hardware:{
				immutable k=to!uint(e.s);
				if(inGate) fail(e.at,"a gate does not see the qubits around it");
				if(k !in hardware){
					hardware[k]=newQubits(1,e.at);
					if(!hardwareSym){ hardwareSym=new Sym(Sym.Is.qubits,"$",e.at); outputs~=hardwareSym; }
				}
				r.known=r.single=true; r.list=[hardware[k]]; r.n=1;
				return r;
			}
			case EK.name:{
				auto s=lookup(e.s,e.at);
				if(s.k!=Sym.Is.qubits) fail(e.at,"`"~e.s~"` is not a qubit");
				r.known=s.known; r.single=s.single; r.list=s.list; r.n=s.n; r.code=s.d;
				return r;
			}
			case EK.index:{
				auto b=quantum(e.a[0]);
				if(inGate) fail(e.at,"the qubits of a gate have no parts");
				if(b.single) fail(e.at,"a qubit has no parts");
				if(e.a.length>2) fail(e.at,"a register has one index");
				bool single, known; string dynamic;
				auto ix=e.a[1];
				auto which=indices(ix,b.n,single,known,dynamic);
				r.single=single;
				if(known&&b.known){
					r.known=true;
					foreach(i;which) r.list~=b.list[cast(size_t)i];
					if(which.length>1){ auto o=r.list.dup.sort; foreach(k;1..o.length) if(o[k]==o[k-1]) fail(ix.at,"the same qubit twice"); }
					r.n=r.list.length;
					return r;
				}
				auto base=qcode(b);
				if(single){ r.n=1; r.code=format("qaPick(%s,%s,%s)",base,known?format("%sL",which[0]):"cast(long)("~dynamic~")",place(ix.at)); return r; }
				if(known){ r.n=which.length; r.code=format("qaPickAll(%s,[%(%s,%)],%s)",base,which,place(ix.at)); return r; }
				if(ix.k==EK.set){ r.n=ix.a.length; r.code=format("qaPickAll(%s,[%-(cast(long)(%s)%|,%)],%s)",base,ix.a.map!(x=>code(expr(x))),place(ix.at)); return r; }
				string num(E x,string other){ return x?"cast(long)("~code(expr(x))~")":other; }
				r.n=-1;
				r.code=format("qaPickRange(%s,%s,%s,%s,%s)",base,num(ix.a[0],"long.min"),num(ix.a[1],"1L"),num(ix.a[2],"long.min"),place(ix.at));
				return r;
			}
			case EK.concat:{
				r.known=true;
				string[] parts;
				foreach(x;e.a){
					auto q=quantum(x);
					if(!q.known) r.known=false;
					if(q.n<0||r.n<0) r.n=-1; else r.n+=q.n;
					r.list~=q.list;
					parts~=qcode(q);
				}
				if(!r.known){ r.list=null; r.code="qaTogether("~parts.join(",")~")"; return r; }
				auto o=r.list.dup.sort;
				foreach(k;1..o.length) if(o[k]==o[k-1]) fail(e.at,"the same qubit twice");
				return r;
			}
			default: fail(e.at,"expected a qubit or a register");
		}
	}
	private string[] lists;
	private uint[string] listAt;
	private string qcode(Q q){
		if(!q.known) return q.code;
		auto t=format("[%(%su,%)%s]",q.list,q.list.length?"u":"");
		if(auto k=t in listAt) return format("qaL%s",*k);
		immutable k=cast(uint)lists.length;
		lists~=t;
		listAt[t]=k;
		return format("qaL%s",k);
	}
	private V measured(E e){
		auto q=quantum(e.a[0]);
		if(inGate) fail(e.at,"a gate cannot measure");
		dynamicNow();
		string own(string code){ return uncomputes(measuring)?"qaNotTold("~code~")":code; }
		if(q.single) return ofCode(own("qaMeasureOne("~qcode(q)~")"),T(K.bit,1),e.at);
		if(q.n<0) fail(e.a[0].at,"how many qubits are measured has to be known before the program runs");
		return ofCode(own(format("qaMeasure%s(%s)",q.n<=64?"":"W",qcode(q))),T(K.bits,cast(int)q.n),e.at);
	}
	// What hqir measures to uncompute a qubit goes into a variable of this name: that is no outcome of the program.
	private static bool uncomputes(E target){
		while(target&&target.k==EK.index&&target.a.length) target=target.a[0];
		return target&&target.k==EK.name&&target.s.startsWith("mbu");
	}
	private E measuring;       // what the measurement is given to that is being translated
	private uint[] untold;     // the bits that such outcomes go to
	private void dynamicNow(){ dynamic=true; }

	// ---- The table ----
	private uint matrix(ref const QaM m){
		if(auto k=m in matrixAt) return *k;
		immutable k=cast(uint)matrices.length;
		matrices~=m;
		return matrixAt[m]=k;
	}
	private void put(ref Words at,ref const QaPrim r){
		qaSimple(r,(ref const QaPrim x){
			if(x.kind==2){ at~=[QaT.swap,x.a,x.b]; return; }
			immutable m=matrix(x.m);
			if(x.kind==1){ at~=[QaT.factor,m]; return; }
			at~=[QaT.gate|cast(uint)x.under.length<<8,m,x.a];
			at~=x.under;
		});
	}
	private struct Called{ uint from, to; QaPrim[] few; bool isFew; }
	private Called[string] calledAt;
	private void apply(uint g,const(QaUse)[] mods,const(double)[] p,const(uint)[] on,Pos at){
		try{
			if(g<QaG.defined&&!mods.length){ qaKnown(g,p,on,null,(ref const QaPrim r){ put(main_,r); }); return; }
			// A gate that the program defines: the same table for each time that it is done with these arguments.
			auto key=cast(string)((cast(const(ubyte)[])[g]).idup~cast(const(ubyte)[])p.idup);
			foreach(ref m;mods) key~=format("\0%s %s %a",m.k,m.n,m.e);
			auto c=key in calledAt;
			if(!c){
				Called r;
				auto own=iota(cast(uint)on.length).array;
				QaPrim[] all;
				qaApply(g,mods,p,own,null,(ref const QaPrim x){
					if(all.length>=1<<26) throw new QaCannot("the gate is too many gates");
					QaPrim y; y.kind=x.kind; y.m=x.m; y.a=x.a; y.b=x.b; y.under=x.under; all~=y;
				});
				if(all.length<=4){ r.isFew=true; r.few=all; }
				else{ r.from=cast(uint)called.length; foreach(ref x;all) put(called,x); r.to=cast(uint)called.length; }
				calledAt[key]=r;
				c=key in calledAt;
			}
			if(c.isFew){
				foreach(ref x;c.few){
					QaPrim y; y.kind=x.kind; y.m=x.m;
					if(x.kind!=1) y.a=on[x.a];
					if(x.kind==2) y.b=on[x.b];
					y.under=x.under.map!(u=>on[u&~qaZero]|(u&qaZero)).array;
					put(main_,y);
				}
				return;
			}
			main_~=[QaT.call|cast(uint)on.length<<8,c.from,c.to];
			main_~=on;
		}catch(QaCannot e) fail(at,e.msg);
	}

	// ---- Gates ----
	private struct Library{ uint two=none, three=none; ubyte params, qubits; }
	private static immutable Library[string] library;
	shared static this(){
		Library[string] l;
		void put(string name,uint a,uint b,int params,int qubits){ l[name]=Library(a,b,cast(ubyte)params,cast(ubyte)qubits); }
		with(QaG){
			foreach(n,g;["x":x,"y":y,"z":z,"h":h,"s":s,"sdg":sdg,"t":t,"tdg":tdg,"id":id]) put(n,g,g,0,1);
			foreach(n,g;["rx":rx,"ry":ry,"p":p,"u1":p]) put(n,g,g,1,1);
			foreach(n,g;["cx":cx,"cy":cy,"cz":cz,"swap":swap]) put(n,g,g,0,2);
			put("ch",ch2,ch,0,2);
			foreach(n,g;["crx":crx,"cry":cry,"crz":crz,"cp":cp]) put(n,g,g,1,2);
			foreach(n,g;["ccx":ccx,"cswap":cswap]) put(n,g,g,0,3);
			put("sx",sx2,sx,0,1); put("sxdg",sxdg2,none,0,1); put("rz",p,rz,1,1); put("u0",id,none,1,1);
			put("u",U2,none,3,1); put("u3",U2,u3of3,3,1); put("u2",u2of2,u2of3,2,1);
			put("cu1",cp,none,1,2); put("cu3",cu3,none,3,2); put("cu",cu,cu,4,2); put("csx",csx,none,0,2);
			put("rxx",rxx2,none,1,2); put("rzz",rzz2,none,1,2);
			put("rccx",rccx,none,0,3); put("rc3x",rc3x,none,0,4); put("c3x",c3x,none,0,4); put("c3sqrtx",c3sx,none,0,4); put("c4x",c4x,none,0,5);
			put("CX",none,cx,0,2); put("phase",none,p,1,1); put("cphase",none,cp,1,2);
		}
		library=cast(immutable)l;
	}
	private struct Which{ uint g; uint params, qubits; Sym sub; }
	private Which gateOf(S s){
		if(s.k==SK.gphase) return Which(QaG.factor,1,0);
		if(auto x=lookup(s.name,s.at,false)){
			if(x.k==Sym.Is.gate&&opaque_[x.gate-QaG.defined]) fail(s.at,"nothing says what the gate `"~s.name~"` does: it is `opaque`");
			if(x.k==Sym.Is.gate) return Which(x.gate,gates[x.gate-QaG.defined].params,gates[x.gate-QaG.defined].qubits);
			if(x.k==Sym.Is.sub&&!s.mods.length) return Which(none,0,0,x);
			fail(s.at,"`"~s.name~"` is not a gate");
		}
		if(s.name=="U") return Which(two?QaG.U2:QaG.U3,3,1);
		if(s.name=="CX"&&two) return Which(QaG.cx,0,2);
		if(auto l=s.name in library){
			immutable g=two?l.two:l.three;
			immutable lib=two?"qelib1.inc":"stdgates.inc";
			if(g!=none){
				if(lib !in parser.std) fail(s.at,"the gate `"~s.name~"` is not defined: `include \""~lib~"\";` has it");
				return Which(g,l.params,l.qubits);
			}
		}
		fail(s.at,"the gate `"~s.name~"` is not defined");
	}
	private void gate(S s){
		auto w=gateOf(s);
		if(w.sub){ // (A subroutine, written like a gate: `f(x) q;`)
			auto v=invoke(w.sub,s.e~s.on,s.at);
			flush();
			line(code(v)~";");
			return;
		}
		if(s.e.length!=w.params) fail(s.at,format("`%s` takes %s argument%s, not %s",s.k==SK.gphase?"gphase":s.name,w.params,w.params==1?"":"s",s.e.length));
		uint more=0;
		QaUse[] mods;
		V[] powers;
		bool known=true;
		foreach(ref m;s.mods){
			if(m.k==MK.ctrl||m.k==MK.negctrl){
				immutable n=m.e?constant(m.e,"the number of conditions"):1;
				if(n<1||n>1<<20) fail(m.at,format("%s conditions",n));
				mods~=QaUse(m.k==MK.ctrl?2:3,cast(uint)n);
				powers~=V.init;
				more+=cast(uint)n;
			}else if(m.k==MK.inv){ mods~=QaUse(0); powers~=V.init; }
			else{
				auto v=real_(expr(m.e));
				if(v.num.length||!v.known) known=false;
				mods~=QaUse(1,0,v.known?v.r:0);
				powers~=v;
			}
		}
		V[] args;
		foreach(e;s.e){ auto v=real_(expr(e)); if(!v.known) known=false; args~=v; }
		Q[] on;
		foreach(e;s.on){ auto q=quantum(e); if(!q.known) known=false; on~=q; }
		if(on.length!=w.qubits+more) fail(s.at,format("`%s` is done to %s qubit%s%s, not to %s",s.k==SK.gphase?"gphase":s.name,w.qubits,w.qubits==1?"":"s",more?format(" under %s condition%s",more,more==1?"":"s"):"",on.length));
		// On registers it is done to the first qubits, then to the second ones, …
		long n=-1;
		foreach(ref q;on) if(!q.single&&q.n>=0){ if(n>=0&&n!=q.n) fail(q.at,format("registers of %s and of %s qubits in one gate",n,q.n)); n=q.n; }
		if(inGate){
			auto b=QaStmt(w.g);
			foreach(k,ref m;mods) b.mods~=QaMod(m.k,m.n,m.k==1?numOf(powers[k]):null);
			foreach(ref a;args) b.args~=numOf(a);
			auto o=on.map!(q=>q.list[0]).array;
			distinct(o,s.at);
			b.on=o;
			gateBody~=b;
			return;
		}
		if(known){
			foreach(j;0..n<0?1:cast(size_t)n){
				auto o=on.map!(q=>q.single?q.list[0]:q.list[j]).array;
				distinct(o,s.at);
				apply(w.g,mods,args.map!(a=>a.r).array,o,s.at);
			}
			return;
		}
		need(w.g);
		string[] ms;
		foreach(k,ref m;mods) ms~=format("QaUse(%s,%s,%s)",m.k,m.n,m.k==1?code(powers[k]):"0");
		flush();
		line(format("qaCall(%s,[%-(%s,%)],[%-(%s,%)],[%-(%s,%)],%s);",w.g,ms,args.map!(a=>code(a)),on.map!(q=>format("QaOn(%s,%s)",qcode(q),q.single)),place(s.at)));
	}
	private void distinct(uint[] on,Pos at){
		if(on.length<2) return;
		if(on.length<=8){ foreach(i,a;on) foreach(b;on[i+1..$]) if(a==b) fail(at,"the same qubit twice in one gate"); return; }
		auto o=on.dup.sort;
		foreach(k;1..o.length) if(o[k]==o[k-1]) fail(at,"the same qubit twice in one gate");
	}
	private QaStmt[] gateBody;
	// The gates that the running program has to know.
	private void need(uint g){
		if(g<QaG.defined) return;
		immutable k=g-QaG.defined;
		if(neededGates.length<gates.length) neededGates.length=gates.length;
		if(neededGates[k]) return;
		neededGates[k]=true;
		foreach(ref s;gates[k].body) need(s.gate);
	}
	private void define(S s){
		if(scopes.length!=1) fail(s.at,"a gate is defined outside of all blocks");
		inGate=true;
		gateBody=null;
		scope(exit){ inGate=false; gateBody=null; }
		uint[] own;
		inScope({
			foreach(k,ref x;s.params){
				auto y=new Sym(Sym.Is.value,x.name,x.at);
				y.v.t=y.t=T(K.float_); y.v.num=[QaNum(QaOp.argument,k)];
				declare(y);
			}
			foreach(k,ref x;s.qubits){
				auto y=new Sym(Sym.Is.qubits,x.name,x.at);
				y.known=y.single=true; y.list=[cast(uint)k]; y.n=1;
				declare(y);
			}
			foreach(x;s.body) inGateBody(x);
		},true);
		auto y=new Sym(Sym.Is.gate,s.name,s.at);
		y.gate=cast(uint)(QaG.defined+gates.length);
		gates~=QaGate(s.name,cast(uint)s.params.length,cast(uint)s.qubits.length,gateBody);
		opaque_~=s.output;
		qaGates=gates; // (for `qaKnown`)
		declare(y);
	}
	private bool[] opaque_; // of the gates: nothing says what it does
	private void inGateBody(S s){
		switch(s.k){
			case SK.gate, SK.gphase:
				gate(s);
				return;
			case SK.block: inScope({ foreach(x;s.body) inGateBody(x); }); return;
			case SK.constant: constant_(s); return;
			case SK.for_: overKnown(s,(){ foreach(x;s.body) inGateBody(x); }); return;
			case SK.alias_: alias_(s); return;
			default: fail(s.at,"the definition of a gate has only gates in it");
		}
	}
	// Goes through a loop whose numbers are known.
	private void overKnown(S s,scope void delegate() round){
		auto t=resolve(s.type);
		void with_(V v){
			inScope({
				auto y=new Sym(Sym.Is.value,s.name,s.at);
				y.v=convert(v,t); y.t=t;
				declare(y);
				round();
			});
		}
		auto e=s.e[0];
		if(e.k==EK.set){ foreach(x;e.a){ auto v=expr(x); if(!v.known) fail(x.at,"this has to be known before the program runs"); with_(v); } return; }
		if(e.k==EK.range){
			long a, b, d; T rt;
			bounds(e,a,d,b,rt);
			for(long i=a;d>0?i<=b:i>=b;){ with_(ofInt(i,e.at,rt)); if(d>0?i>long.max-d:i<long.min-d) break; i+=d; }
			return;
		}
		auto v=expr(e);
		if(!v.known||v.t.k!=K.bits) fail(e.at,"this has to be known before the program runs");
		foreach(j;0..v.t.w) with_(ofBool((v.t.w>64?v.w[j/64]:cast(ulong)v.i)>>(j%64)&1,e.at,K.bit));
	}
	private void bounds(E e,out long a,out long d,out long b,out T t){
		if(!e.a[0]||!e.a[2]) fail(e.at,"a loop needs the first and the last number");
		auto x=expr(e.a[0]), z=expr(e.a[2]), y=e.a[1]?expr(e.a[1]):ofInt(1,e.at);
		foreach(v;[x,z,y]) if(!v.known||!v.t.whole&&!v.t.truth) fail(v.at,v.known?"expected a whole number":"this has to be known before the program runs");
		if(y.i==0) fail(e.a[1].at,"a range with the step 0");
		a=x.i; b=z.i; d=y.i;
		t=x.t==z.t?x.t:common(x.t,z.t);
	}

	// ---- What can go into the table ----
	private bool steady(E e){
		if(!e) return true;
		final switch(e.k){
			case EK.integer, EK.real_, EK.bool_, EK.bits, EK.time, EK.hardware: return true;
			case EK.name:
				if(auto s=lookup(e.s,e.at,false)) return s.k==Sym.Is.value?s.v.known:s.k==Sym.Is.qubits?s.known:false;
				return true;
			case EK.call:
				if(auto s=lookup(e.s,e.at,false)) return false;
				return e.a.all!(x=>steady(x));
			case EK.unary, EK.binary, EK.index, EK.range, EK.set, EK.list, EK.concat: return e.a.all!(x=>steady(x));
			case EK.cast_: return e.a.all!(x=>steady(x))&&(!e.type||steady(e.type.size));
			case EK.measure, EK.quantumCall: return false;
		}
	}
	// Bits of the memory of the table, known ones: where they are, by word and bit.
	private bool knownBits(E e,out uint[] at,out bool single){
		if(e.k==EK.name){
			auto s=lookup(e.s,e.at,false);
			if(!s||s.k!=Sym.Is.variable||s.mem==none) return false;
			single=s.t.k==K.bit;
			foreach(k;0..single?1:s.t.w) at~=s.mem*64+k;
			return true;
		}
		if(e.k!=EK.index||e.a.length!=2||!steady(e.a[1])) return false;
		uint[] all; bool one;
		if(!knownBits(e.a[0],all,one)||one) return false;
		bool known; string dynamic;
		auto which=indices(e.a[1],all.length,single,known,dynamic);
		if(!known) return false;
		foreach(i;which) at~=all[cast(size_t)i];
		return true;
	}
	// Whether a statement can, all of it; `rounds` counts what it is then.
	private enum ulong mostRounds=1<<22;
	private bool noTable;   // for tests: everything is D code
	private bool flat(S s,ref ulong rounds){
		if(++rounds>mostRounds) return false;
		if(inSub||noTable) return false;
		switch(s.k){
			case SK.gate, SK.gphase:
				if(s.k==SK.gate) if(auto x=lookup(s.name,s.at,false)) if(x.k==Sym.Is.sub) return false;
				return s.mods.all!(m=>steady(m.e))&&s.e.all!(x=>steady(x))&&s.on.all!(x=>steady(x));
			case SK.reset: return steady(s.on[0]);
			case SK.end: return true;
			case SK.constant, SK.alias_: return s.e.all!(x=>steady(x));
			case SK.block:
				bool r=true;
				inScope({ r=flatAll(s.body,rounds); });
				return r;
			case SK.measure:{
				if(!steady(s.on[0])) return false;
				if(!s.e.length) return true;
				uint[] at; bool single;
				return knownBits(s.e[0],at,single);
			}
			case SK.assign:{
				if(s.name!="="||!steady(s.e[1].k==EK.measure?s.e[1].a[0]:s.e[1])||s.e[1].k==EK.list) return false;
				uint[] at; bool single;
				return knownBits(s.e[0],at,single);
			}
			case SK.if_:{
				Test[] tests;
				if(!flatTest(s.e[0],false,tests)) return false;
				bool r=true;
				inScope({ r=flatAll(s.body,rounds); });
				if(r&&s.hasOther) inScope({ r=flatAll(s.other,rounds); });
				return r;
			}
			case SK.for_:{
				if(!steady(s.e[0])||s.e[0].k==EK.name||s.e[0].k==EK.index) return false;
				ulong n;
				if(s.e[0].k==EK.set) n=s.e[0].a.length;
				else if(s.e[0].k==EK.range){
					long a, b, d; T t;
					bounds(s.e[0],a,d,b,t);
					n=d>0?(a<=b?(cast(ulong)b-cast(ulong)a)/cast(ulong)d+1:0):(a>=b?(cast(ulong)a-cast(ulong)b)/(0-cast(ulong)d)+1:0);
				}else return false;
				if(n==0) return true;
				if(n>mostRounds) return false;
				// (Whether a round can does not depend on the number, which is known in all of them.)
				ulong one=0;
				bool r=true;
				inScope({
					auto y=new Sym(Sym.Is.value,s.name,s.at);
					y.v=ofInt(0,s.at); y.t=y.v.t;
					if(s.e[0].k==EK.range){ long a, b, d; T t; bounds(s.e[0],a,d,b,t); y.v.i=a; }
					else y.v=expr(s.e[0].a[0]);
					declare(y);
					r=flatAll(s.body,one);
				});
				if(!r||one>mostRounds/n) return false;
				rounds+=one*n;
				return rounds<=mostRounds;
			}
			default: return false;
		}
	}
	private bool flatAll(S[] body,ref ulong rounds){
		foreach(s;body){
			if(!flat(s,rounds)) return false;
			// (What a block names is known in the rest of it.)
			if(s.k==SK.constant) constant_(s);
			else if(s.k==SK.alias_) alias_(s);
		}
		return true;
	}
	// A condition on bits of the memory: words of it that have, or have not, these bits.
	private struct Test{ uint word; ulong mask, value; bool not; }
	private bool flatTest(E e,bool not,ref Test[] r){
		if(e.k==EK.unary&&e.s=="!") return flatTest(e.a[0],!not,r);
		if(e.k==EK.binary&&(e.s=="&&"&&!not||e.s=="||"&&not)) return flatTest(e.a[0],not,r)&&flatTest(e.a[1],not,r);
		uint[] at; bool single;
		bool add(uint[] at,scope bool delegate(size_t) one,bool not){
			// (Bits that lie in one word are one test; more than one word only if all of them have to hold.)
			size_t k=0;
			Test[] all;
			while(k<at.length){
				Test t; t.word=at[k]/64; t.not=not;
				for(;k<at.length&&at[k]/64==t.word;k++){ immutable b=1UL<<at[k]%64; t.mask|=b; if(one(k)) t.value|=b; }
				all~=t;
			}
			if(not&&all.length>1) return false;
			r~=all;
			return true;
		}
		static E stripped(E e){
			// (`int(c)`, `uint[3](c)`: the number that the bits are.)
			return e.k==EK.cast_&&(e.type.k==TK.uint_||e.type.k==TK.int_&&!e.type.size)?e.a[0]:e;
		}
		if(knownBits(e,at,single)) return (single||at.length==1)&&add(at,(k)=>true,not);
		if(e.k==EK.binary&&(e.s=="=="||e.s=="!=")){
			foreach(side;0..2){
				auto x=stripped(e.a[side]), y=e.a[1-side];
				at=null;
				if(!knownBits(x,at,single)||!steady(y)) continue;
				if(x !is e.a[side]&&e.a[side].type.size&&expr(e.a[side].type.size).i<at.length) continue;
				auto v=expr(y);
				if(!v.known) continue;
				if(two&&v.t.k==K.float_&&v.r==qaTrunc(v.r)) v=ofInt(qaTrunc(v.r),v.at,T(K.uint_,64));
				if(!v.t.whole&&!v.t.truth&&v.t.k!=K.bits) continue;
				if(v.t.k==K.bits&&v.t.w!=at.length) continue;
				// (A number that the bits cannot be.)
				immutable never=v.t.k!=K.bits&&(v.i<0&&v.t.k!=K.uint_||at.length<64&&cast(ulong)v.i>>at.length);
				immutable differs=not!=(e.s=="!=");
				if(never){ r~=Test(0,0,1,differs); return true; }
				bool bit(size_t k){ return v.t.k==K.bits&&v.t.w>64?(v.w[k/64]>>(k%64)&1)!=0:k<64&&(cast(ulong)v.i>>k&1); }
				return add(at,&bit,differs);
			}
		}
		if(steady(e)&&e.k!=EK.name){ auto v=expr(e); if(v.known&&v.t.k!=K.bits&&v.t.k!=K.duration){ if(!truth(v).i!=not) r~=Test(0,0,1,false); return true; } }
		return false;
	}
	private void setBits(E left,V v){
		uint[] at; bool single;
		knownBits(left,at,single);
		v=convert(v,single?T(K.bit,1):T(K.bits,cast(int)at.length));
		for(size_t k=0;k<at.length;){
			immutable w=at[k]/64;
			ulong mask, value;
			for(;k<at.length&&at[k]/64==w;k++){ immutable b=1UL<<at[k]%64; mask|=b; if((v.t.k==K.bits&&v.t.w>64?v.w[k/64]>>(k%64):cast(ulong)v.i>>k)&1) value|=b; }
			main_~=[QaT.set,w,cast(uint)mask,cast(uint)(mask>>32),cast(uint)value,cast(uint)(value>>32)];
		}
	}
	private void putAll(S[] body){ foreach(s;body) putFlat(s); }
	private void putFlat(S s){
		switch(s.k){
			case SK.gate, SK.gphase: gate(s); return;
			case SK.block: inScope({ putAll(s.body); }); return;
			case SK.constant: constant_(s); return;
			case SK.alias_: alias_(s); return;
			case SK.end: main_~=QaT.end; return;
			case SK.reset:{
				auto q=quantum(s.on[0]);
				main_~=QaT.reset|cast(uint)q.list.length<<8;
				main_~=q.list;
				return;
			}
			case SK.assign: if(s.e[1].k!=EK.measure){ setBits(s.e[0],expr(s.e[1])); return; } goto case;
			case SK.measure:{
				auto q=quantum(s.k==SK.measure?s.on[0]:s.e[1].a[0]);
				uint[] at; bool single;
				if(s.k==SK.assign||s.e.length){
					knownBits(s.e[0],at,single);
					if(at.length!=q.list.length||single!=q.single&&!(at.length==1)) fail(s.at,format("%s %s measured into %s",q.list.length,q.list.length==1?"qubit is":"qubits are",at.length==1?"one bit":format("%s bits",at.length)));
				}else at=new uint[q.list.length], at[]=none;
				if(s.e.length&&uncomputes(s.e[0])) untold~=at;
				main_~=QaT.measure|cast(uint)q.list.length<<8;
				main_~=q.list;
				main_~=at;
				return;
			}
			case SK.if_:{
				Test[] tests;
				flatTest(s.e[0],false,tests);
				size_t[] ends;
				foreach(ref t;tests){
					main_~=[QaT.test|(t.not?256:0),t.word,cast(uint)t.mask,cast(uint)(t.mask>>32),cast(uint)t.value,cast(uint)(t.value>>32),0];
					ends~=main_.length;
				}
				inScope({ putAll(s.body); });
				size_t over=0;
				if(s.hasOther){ main_~=[QaT.jump,0]; over=main_.length; }
				foreach(k;ends) main_[k-1]=cast(uint)(main_.length-k);
				if(s.hasOther){ inScope({ putAll(s.other); }); main_[over-1]=cast(uint)(main_.length-over); }
				return;
			}
			case SK.for_: overKnown(s,{ putAll(s.body); }); return;
			default: assert(0);
		}
	}

	// ---- Long lists of gates ----
	// Most programs are lists of gates with known arguments on single qubits of registers. Those are read here, without a
	// tree for each. What is anything else, or wrong, is left for the parser.
	private struct Quick{ uint g; uint params, qubits; double[4] p=0; const(uint)[] words; } // (the words of the arguments that came last)
	private struct QuickKey{ uint g; double[4] p; }
	private Quick*[string] quicks;
	private const(uint)[][QuickKey] quickWords;
	private double[string] quickValues;
	private bool quickly(ref Lexer l){
		if(noTable||scopes.length!=1) return false;
		auto s=l.of.text;
		size_t i=l.i, done=i;
		bool some=false;
		static bool letter(char c){ return c>='a'&&c<='z'||c>='A'&&c<='Z'||c=='_'; }
		static bool digit(char c){ return c>='0'&&c<='9'; }
		void blank(){ while(i<s.length&&(s[i]==' '||s[i]=='\t')) i++; }
		string regName; Sym reg;
		scope(exit) if(some){ l.i=done; l.before=";"; l.kind=TT.op; }
		for(;;){
			while(i<s.length&&(s[i]==' '||s[i]=='\t'||s[i]=='\n'||s[i]=='\r')) i++;
			if(i+1<s.length&&s[i]=='/'&&s[i+1]=='/'){ while(i<s.length&&s[i]!='\n') i++; continue; }
			if(i>=s.length||!letter(s[i])) return some;
			immutable from=i;
			while(i<s.length&&(letter(s[i])||digit(s[i]))) i++;
			if(i>=s.length||s[i]>=128) return some;
			auto name=s[from..i];
			auto f=name in quicks;
			if(!f){
				auto x=new Quick(none);
				quicks[name]=x;
				f=name in quicks;
				if(!Parser.keyword(name)&&name!="opaque"){
					uint g=none, params, qubits;
					if(auto y=lookup(name,Pos.init,false)){ if(y.k==Sym.Is.gate&&!opaque_[y.gate-QaG.defined]){ g=y.gate; params=gates[g-QaG.defined].params; qubits=gates[g-QaG.defined].qubits; } }
					else if(name=="U"){ g=two?QaG.U2:QaG.U3; params=3; qubits=1; }
					else if(name=="CX"&&two){ g=QaG.cx; qubits=2; }
					else if(auto y=name in library){ g=two?y.two:y.three; params=y.params; qubits=y.qubits; if((two?"qelib1.inc":"stdgates.inc") !in parser.std) g=none; }
					if(g!=none&&params<=4&&qubits>=1&&qubits<=8) *x=Quick(g,params,qubits);
				}
			}
			auto q=*f;
			if(q.g==none) return some;
			blank();
			double[4] p=0;
			if(q.params){
				if(i>=s.length||s[i]!='(') return some;
				i++;
				foreach(k;0..q.params){
					blank();
					immutable a=i;
					int depth=0;
					bool plain=true;
					for(;i<s.length;i++){
						immutable c=s[i];
						if(depth==0&&(c==','||c==')')) break;
						if(c=='(') depth++; else if(c==')') depth--;
						else if(c=='\n'||c==';'||c=='"'||c=='/'&&i+1<s.length&&(s[i+1]=='/'||s[i+1]=='*')) return some;
						if(!digit(c)&&c!='.'&&c!='-') plain=false;
					}
					if(i>=s.length||(s[i]==',')!=(k+1<q.params)) return some;
					auto t=s[a..i];
					i++;
					while(t.length&&t[$-1]==' ') t=t[0..$-1];
					if(!number(t,plain,p[k])) return some;
				}
			}else if(i<s.length&&s[i]=='(') return some;
			uint[8] on=void;
			foreach(k;0..q.qubits){
				blank();
				immutable a=i;
				while(i<s.length&&(letter(s[i])||digit(s[i]))) i++;
				if(i==a||i>=s.length) return some;
				auto r=s[a..i];
				blank();
				if(i>=s.length||s[i]!='[') return some;
				i++;
				if(r!=regName){
					auto y=lookup(r,Pos.init,false);
					if(!y||y.k!=Sym.Is.qubits||!y.known||y.single) return some;
					regName=r; reg=y;
				}
				size_t n=0; immutable b=i;
				while(i<s.length&&digit(s[i])&&i-b<9) n=n*10+(s[i++]-'0');
				if(i==b||i>=s.length||s[i]!=']'||n>=reg.list.length) return some;
				i++;
				blank();
				if(i>=s.length||s[i]!=(k+1<q.qubits?',':';')) return some;
				i++;
				on[k]=reg.list[n];
				foreach(j;0..k) if(on[j]==on[k]) return some;
			}
			if(!q.words||q.p[0..q.params]!=p[0..q.params]){
				auto w=QuickKey(q.g,p) in quickWords;
				if(!w){
					immutable was=main_.length;
					static immutable uint[8] own=[0,1,2,3,4,5,6,7];
					try apply(q.g,null,p[0..q.params],own[0..q.qubits],Pos.init);
					catch(QasmError){ main_.length=was; return some; }
					quickWords[QuickKey(q.g,p)]=main_.all[was..$].dup;
					main_.length=was;
					w=QuickKey(q.g,p) in quickWords;
				}
				q.p=p; q.words=*w;
				if(!q.words.length) q.words=[QaT.factor,uint.max]; // (nothing)
			}
			auto w=q.words;
			for(size_t k=0;k<w.length;){
				immutable n=w[k]>>8;
				switch(w[k]&255){
					case QaT.gate:{
						main_.room(3+n);
						auto to=main_.a.ptr+main_.length;
						to[0]=w[k]; to[1]=w[k+1];
						foreach(j;2..3+n) to[j]=on[w[k+j]&~qaZero]|(w[k+j]&qaZero);
						main_.length+=3+n;
						k+=3+n;
						break;
					}
					case QaT.factor: if(w[k+1]!=uint.max) main_~=w[k..k+2]; k+=2; break;
					case QaT.swap: main_~=QaT.swap; main_~=on[w[k+1]]; main_~=on[w[k+2]]; k+=3; break;
					case QaT.call: main_~=w[k..k+3]; foreach(x;w[k+3..k+3+n]) main_~=on[x]; k+=3+n; break;
					default: assert(0);
				}
			}
			some=true;
			done=i;
		}
	}
	// What an argument is: a number, or an expression that is known (which is looked at once).
	private bool number(string t,bool plain,ref double r){
		if(plain&&t.length&&t.length<=18){
			// (Up to 17 digits, with a point: exact, as a whole number of up to 2^53 divided by a power of ten that is a double.)
			static immutable double[19] ten=[1.0,1e1,1e2,1e3,1e4,1e5,1e6,1e7,1e8,1e9,1e10,1e11,1e12,1e13,1e14,1e15,1e16,1e17,1e18];
			size_t i=0; bool minus=false, point=false; ulong n=0; int after=0, digits=0;
			if(t[0]=='-'){ minus=true; i++; }
			for(;i<t.length;i++){
				if(t[i]=='.'){ if(point) break; point=true; continue; }
				if(t[i]=='-') break;
				n=n*10+(t[i]-'0'); digits++;
				if(point) after++;
			}
			if(i==t.length&&digits&&n<=1UL<<53){ r=cast(double)n/ten[after]; if(minus) r=-r; return true; }
		}
		if(auto v=t in quickValues){ r=*v; return true; }
		try{
			auto p=new Parser(new Source("",t),"");
			p.version_=parser.version_;
			auto e=p.expression();
			if(p.cur.t!=TT.eof||!steady(e)) return false;
			auto v=real_(expr(e));
			if(!v.known) return false;
			r=v.r;
		}catch(QasmError) return false;
		if(quickValues.length<1<<20) quickValues[t]=r;
		return true;
	}

	// ---- Statements ----
	private void constant_(S s){
		auto t=resolve(s.type);
		if(t.k==K.array) fail(s.at,"an array cannot be `const`");
		auto v=expr(s.e[0]);
		if(!v.known) fail(s.e[0].at,"a constant has to be known before the program runs");
		auto y=new Sym(Sym.Is.value,s.name,s.at);
		y.v=convert(v,t); y.t=t;
		declare(y);
	}
	private void alias_(S s){
		auto e=s.e[0];
		// (Of bits, or of qubits.)
		E first=e;
		while(first.k==EK.index||first.k==EK.concat) first=first.a[0];
		if(first.k==EK.name){
			auto x=lookup(first.s,first.at);
			if(x.k==Sym.Is.variable){
				string[] at=aliased(e);
				auto y=new Sym(Sym.Is.variable,s.name,s.at);
				y.bitAt=at; y.t=T(K.bits,cast(int)at.length);
				declareAgain(y);
				return;
			}
		}
		auto q=quantum(e);
		auto y=new Sym(Sym.Is.qubits,s.name,s.at);
		y.known=q.known; y.list=q.list; y.n=q.n; y.single=q.single;
		if(!q.known){
			y.d=fresh("q_");
			flush();
			dynamicNow();
			line(format("const(uint)[] %s=%s;",y.d,q.code));
		}
		declareAgain(y);
	}
	// (An alias can be named anew, as `let io = bp[1];` in a loop does.)
	private void declareAgain(Sym y){
		if(auto r=y.name in scopes[$-1].of) if(r.k==y.k&&!outputs.canFind(*r)) scopes[$-1].of.remove(y.name);
		declare(y);
	}
	private string[] aliased(E e){
		if(e.k==EK.concat){ string[] r; foreach(x;e.a) r~=aliased(x); return r; }
		if(e.k==EK.index){
			auto all=aliased(e.a[0]);
			bool single, known; string dynamic;
			auto which=indices(e.a[1],all.length,single,known,dynamic);
			if(!known) fail(e.at,"which bits these are has to be known before the program runs");
			string[] r;
			foreach(i;which) r~=all[cast(size_t)i];
			return r;
		}
		if(e.k!=EK.name) fail(e.at,"an alias is of a register");
		auto s=lookup(e.s,e.at);
		if(s.k!=Sym.Is.variable||s.t.k!=K.bits&&s.t.k!=K.bit) fail(e.at,"an alias is of a register");
		if(s.bitAt.length) return s.bitAt;
		if(s.mem==none&&s.t.k==K.bit) fail(e.at,"an alias of one bit is not supported here");
		string[] r;
		foreach(k;0..s.t.w) r~=s.mem!=none?format("qaMem[%s]\t%s",s.mem+k/64,k%64):s.t.w<=64?format("%s\t%s",s.d,k):format("%s[%s]\t%s",s.d,k/64,k%64);
		return r;
	}
	// A new variable.
	private Sym variable(string name,Pos at,T t){
		auto y=new Sym(Sym.Is.variable,name,at);
		y.t=t;
		immutable top=scopes.length==1&&!inSub;
		if(top&&(t.k==K.bits||t.k==K.bit)){
			// In the memory that the table knows.
			y.mem=words;
			immutable n=max(1,(t.w+63)/64);
			words+=cast(uint)n;
			y.d=t.k==K.bit?format("qaBits[%s]",y.mem):t.w<=64?format("qaMem[%s]",y.mem):format("qaMem[%s..%s]",y.mem,y.mem+n);
			return y;
		}
		y.d=fresh("v_"~plainName(name)~"_");
		string init="";
		if(t.k==K.bits&&t.w>64) init=format("=new ulong[%s]",(t.w+63)/64);
		else if(t.k==K.array) init=format("=%s.make([%(%s,%)])",dType(t),t.dims);
		else if(t.k==K.float_||t.k==K.duration) init="=0";
		if(top){
			decls~=format("__gshared %s %s;\n",dType(t),y.d);
			dynamicNow();
			flush();
			line(format("%s%s;",y.d,init.length?init:format("=%s.init",dType(t))));
		}else{
			dynamicNow();
			flush();
			line(format("%s %s%s;",dType(t),y.d,init));
		}
		return y;
	}
	private void store(Sym y,V v){
		flush();
		if(y.t.k==K.array) line(format("%s.set(%s,%s);",y.d,code(v),place(v.at)));
		else if(y.t.k==K.bits&&y.t.w>64) line(format("qaCopy(%s,%s);",y.d,code(v)));
		else line(format("%s=%s;",y.d,code(v)));
	}
	// The values of a list, `{{1, 2}, {3, 4}}`, one after the other.
	private void listed(E e,T t,const(long)[] dims,ref string[] r){
		if(!dims.length){ r~=code(convert(expr(e),t.elem)); return; }
		if(e.k!=EK.list){
			auto v=expr(e);
			T want=t; want.dims=dims.dup;
			convert(v,want);
			long n=1;
			foreach(d;dims) n*=d;
			auto x=fresh("a_");
			line(format("auto %s=%s;",x,code(v)));
			foreach(k;0..n) r~=format("%s.nth(%s)",x,k);
			return;
		}
		if(e.a.length!=dims[0]) fail(e.at,format("%s values, where the array has %s",e.a.length,dims[0]));
		foreach(x;e.a) listed(x,t,dims[1..$],r);
	}
	private void lower(S s){
		ulong rounds=0;
		if(flat(s,rounds)){
			// (A program that needs D code goes through the table where it stands.)
			putFlat(s);
			return;
		}
		switch(s.k){
			case SK.gate, SK.gphase: gate(s); return;
			case SK.qubits:{
				if(scopes.length!=1) fail(s.at,"qubits are declared outside of all blocks");
				immutable n=s.type.size?constant(s.type.size,"the size of a register"):1;
				if(n<0) fail(s.type.size.at,format("a register of %s qubits",n));
				auto y=new Sym(Sym.Is.qubits,s.name,s.at);
				immutable from=newQubits(n,s.at);
				y.known=true; y.single=!s.type.size; y.n=n;
				y.list=iota(from,cast(uint)(from+n)).array;
				declare(y);
				outputs~=y;
				return;
			}
			case SK.declare, SK.io:{
				auto t=resolve(s.type);
				if(t.k==K.void_) fail(s.at,"a variable of the type `void`");
				immutable top=scopes.length==1&&!inSub;
				if(t.k==K.array&&!top) fail(s.at,"arrays are declared outside of all blocks");
				if(t.k==K.array&&t.dims.canFind(-1)) fail(s.at,"an array needs its sizes");
				if(s.k==SK.io){
					if(!top) fail(s.at,"inputs and outputs are declared outside of all blocks");
					if(!s.output){
						auto y=new Sym(Sym.Is.value,s.name,s.at);
						y.v=input(s.name,t,s.at); y.t=t; y.fixed=true;
						declare(y);
						return;
					}
				}
				// (The value first: it does not see the variable.)
				if(s.e.length&&s.e[0].k==EK.measure&&top&&t.k!=K.array&&(t.k==K.bit||t.k==K.bits)&&steady(s.e[0].a[0])){
					auto y=variable(s.name,s.at,t);
					declare(y);
					outputs~=y;
					auto m=new S(SK.measure,s.e[0].at);
					m.on=[s.e[0].a[0]]; m.e=[new E(EK.name,s.at,s.name)];
					putFlat(m);
					return;
				}
				if(s.e.length&&top&&(t.k==K.bit||t.k==K.bits)&&steady(s.e[0])){
					auto v=expr(s.e[0]);
					auto y=variable(s.name,s.at,t);
					declare(y);
					outputs~=y;
					setBits(new E(EK.name,s.at,s.name),v);
					return;
				}
				V v;
				string[] all;
				if(s.e.length){
					if(t.k==K.array&&s.e[0].k==EK.list) listed(s.e[0],t,t.dims,all);
					else v=convert(expr(s.e[0]),t);
				}
				// (Bits with a value that is known: the table has no statement for it.)
				auto y=variable(s.name,s.at,t);
				if(s.k==SK.io){ y.fixed=false; anyOutput=true; outputNames[s.name]=true; }
				if(all.length){ flush(); line(format("%s.fill([%-(%s,%)]);",y.d,all)); }
				else if(s.e.length){ dynamicNow(); store(y,v); }
				declare(y);
				if(top) outputs~=y;
				return;
			}
			case SK.constant: constant_(s); return;
			case SK.alias_: alias_(s); return;
			case SK.assign:
				if(s.e.length>1&&s.e[1].k==EK.measure) measuring=s.e[0];
				scope(exit) measuring=null;
				assign(s);
				return;
			case SK.expression:{
				auto v=expr(s.e[0]);
				if(v.known) return;
				dynamicNow();
				flush();
				line((v.t.k==K.void_?"":"cast(void)")~code(v)~";");
				return;
			}
			case SK.measure:{
				auto m=new E(EK.measure,s.at,null,[s.on[0]]);
				if(s.e.length){
					measuring=s.e[0];
					scope(exit) measuring=null;
					store(s.e[0],expr(m),s.at);
					return;
				}
				auto v=expr(m);
				flush();
				line("cast(void)"~code(v)~";");
				return;
			}
			case SK.reset:{
				auto q=quantum(s.on[0]);
				dynamicNow();
				flush();
				line("qaReset("~qcode(q)~");");
				return;
			}
			case SK.block:
				flush();
				line("{");
				inScope({ block(s.body); });
				line("}");
				return;
			case SK.if_:{
				auto c=truth(expr(s.e[0]));
				dynamicNow();
				flush();
				line("if("~code(c)~"){");
				inScope({ block(s.body); });
				if(s.hasOther){ line("}else{"); inScope({ block(s.other); }); }
				line("}");
				return;
			}
			case SK.while_:{
				auto c=truth(expr(s.e[0]));
				dynamicNow();
				flush();
				line("while("~code(c)~"){");
				loops++;
				inScope({ block(s.body); });
				loops--;
				line("}");
				return;
			}
			case SK.for_: loop(s); return;
			case SK.switch_:{
				auto c=expr(s.e[0]);
				if(!c.t.whole) fail(s.e[0].at,"`switch` looks at a whole number, not at `"~c.t.toString~"`");
				if(!s.cases.length) fail(s.at,"a `switch` without a `case`");
				dynamicNow();
				flush();
				auto x=fresh("s_");
				line(format("{ immutable %s=%s;",x,code(c)));
				bool[long] had;
				foreach(k,of;s.cases){
					string[] tests;
					foreach(e;of){
						auto v=expr(e);
						if(!v.known||!v.t.whole) fail(e.at,"a `case` has whole numbers that are known before the program runs");
						if(v.i in had) fail(e.at,format("the case %s twice",v.i));
						had[v.i]=true;
						tests~=code(compare("==",ofCode(x,c.t,c.at),v,e.at));
					}
					line((k?"else ":"")~"if("~(tests.length?tests.join("||"):"false")~"){");
					inScope({ block(s.bodies[k]); });
					line("}");
				}
				if(s.hasOther){ line("else{"); inScope({ block(s.other); }); line("}"); }
				line("}");
				return;
			}
			case SK.break_, SK.continue_:
				if(!loops) fail(s.at,"outside of a loop");
				flush();
				line(s.k==SK.break_?"break;":"continue;");
				return;
			case SK.return_:{
				if(!inSub) fail(s.at,"`return` outside of a subroutine");
				if(!s.e.length){ if(result.k!=K.void_) fail(s.at,"expected a value of the type `"~result.toString~"`"); flush(); line("return;"); return; }
				auto v=expr(s.e[0]);
				if(result.k==K.void_) fail(s.e[0].at,"the subroutine has no result");
				v=convert(v,result);
				flush();
				line("return "~code(v)~";");
				return;
			}
			case SK.end: flush(); dynamicNow(); line("qaEnd();"); return;
			case SK.defineGate: define(s); return;
			case SK.defineSub: subroutine(s); return;
			default: assert(0);
		}
	}
	private bool[string] outputNames;
	private void block(S[] body){
		flush();
		foreach(s;body) lower(s);
		flush();
	}
	private void loop(S s){
		auto t=resolve(s.type);
		if(t.k==K.array) fail(s.type.at,"the variable of a loop cannot be an array");
		auto e=s.e[0];
		dynamicNow();
		void round(string head,V v){
			flush();
			line(head);
			loops++;
			inScope({
				auto y=variable(s.name,s.at,t);
				store(y,convert(v,t));
				declare(y);
				inScope({ block(s.body); });
			});
			loops--;
			line("}");
		}
		auto k=fresh("k_");
		if(e.k==EK.set){
			// (Of the type of the variable, which each can be converted to.)
			string[] all;
			foreach(x;e.a) all~=code(convert(expr(x),t));
			if(!all.length) return;
			round(format("foreach(%s;[%-(%s,%)]){",k,all),ofCode(k,t,e.at));
			return;
		}
		if(e.k==EK.range){
			if(!e.a[0]||!e.a[2]) fail(e.at,"a loop needs the first and the last number");
			auto a=expr(e.a[0]), b=expr(e.a[2]), d=e.a[1]?expr(e.a[1]):ofInt(1,e.at);
			foreach(v;[a,b,d]) if(!v.t.whole&&!v.t.truth) fail(v.at,"expected a whole number, not `"~v.t.toString~"`");
			if(d.known&&d.i==0) fail(d.at,"a range with the step 0");
			auto of=a.t==b.t?a.t:common(a.t,b.t);
			auto r=fresh("r_");
			flush();
			line(format("{ immutable %s=QaRange(cast(long)(%s),cast(long)(%s),cast(long)(%s),%s);",r,code(convert(a,of,true)),code(d),code(convert(b,of,true)),place(e.at)));
			round(format("foreach(%s;0..%s.rounds){",k,r),ofCode(format("cast(%s)%s.at(%s)",dType(of),r,k),of,e.at));
			line("}");
			return;
		}
		auto v=expr(e);
		if(v.t.k==K.bits){
			auto x=fresh("b_");
			flush();
			line(format("{ auto %s=%s;",x,v.t.w>64?code(v)~".dup":code(v)));
			round(format("foreach(%s;0..%s){",k,v.t.w),ofCode(v.t.w>64?format("cast(bool)(%s[%s/64]>>(%s%%64)&1)",x,k,k):format("cast(bool)(%s>>%s&1)",x,k),T(K.bit,1),e.at));
			line("}");
			return;
		}
		if(v.t.k==K.array&&v.t.dims.length==1){
			auto x=fresh("b_");
			flush();
			line(format("{ auto %s=%s;",x,code(v)));
			round(format("foreach(%s;0..%s.n[0]){",k,x),ofCode(format("%s.el(%s,0)",x,k),v.t.elem,e.at));
			line("}");
			return;
		}
		fail(e.at,"a loop goes over a range, a set, a register or an array of one dimension, not over `"~v.t.toString~"`");
	}

	// ---- Assignments ----
	private void assign(S s){
		auto left=s.e[0];
		if(s.name=="="){
			if(s.e[1].k==EK.list){
				auto a=left.k==EK.name||left.k==EK.index?expr(left):V.init;
				if(a.t.k!=K.array) fail(s.e[1].at,"a list is for an array");
				string[] all;
				flush();
				listed(s.e[1],a.t,a.t.dims,all);
				line(format("%s.fill([%-(%s,%)]);",code(a),all));
				return;
			}
			store(once(left),expr(s.e[1]),s.at);
			return;
		}
		// `a[f()] += x;`: what the index is, is computed once.
		left=once(left);
		auto old=expr(left);
		auto v=binary(s.name[0..$-1],old,expr(s.e[1]),s.at);
		store(left,v,s.at);
	}
	private E once(E e){
		if(e.k!=EK.index) return e;
		static bool simple(E e){ return !e||e.k!=EK.call&&e.k!=EK.measure&&e.k!=EK.quantumCall&&e.a.all!(x=>simple(x)); }
		auto r=new E(EK.index,e.at,null,[once(e.a[0])]);
		foreach(x;e.a[1..$]){
			if(simple(x)){ r.a~=x; continue; }
			E one(E x){
				if(simple(x)) return x;
				auto v=expr(x);
				auto y=new Sym(Sym.Is.value,fresh("."),x.at);
				auto d=fresh("i_");
				flush();
				line(format("immutable %s=%s;",d,code(v)));
				y.t=v.t; y.v=ofCode(d,v.t,x.at);
				declare(y);
				return new E(EK.name,x.at,y.name);
			}
			if(x.k==EK.range||x.k==EK.set){ auto y=new E(x.k,x.at); foreach(z;x.a) y.a~=z?one(z):null; r.a~=y; }
			else r.a~=one(x);
		}
		return r;
	}
	private void store(E left,V v,Pos at){
		dynamicNow();
		if(left.k!=EK.name&&left.k!=EK.index) fail(left.at,"this cannot be assigned to");
		// The variable, and the indices.
		E first=left;
		while(first.k==EK.index) first=first.a[0];
		if(first.k!=EK.name) fail(left.at,"this cannot be assigned to");
		auto s=lookup(first.s,first.at);
		if(s.k==Sym.Is.qubits) fail(left.at,"a qubit cannot be assigned to");
		if(s.k!=Sym.Is.variable||s.fixed) fail(left.at,"`"~first.s~"` cannot be assigned to");
		if(s.t.k==K.array&&!s.t.changes) fail(left.at,"`"~first.s~"` is `readonly`");
		if(s.bitAt.length){
			// (An alias of bits: each goes where it is.)
			auto all=aliased(left);
			V x=left.k==EK.index&&all.length==1&&v.t.truth?convert(v,T(K.bits,1),true):v;
			x=convert(x,T(K.bits,cast(int)all.length));
			auto d=fresh("b_");
			flush();
			line(format("{ immutable %s=%s;",d,code(x)));
			foreach(k,b;all){ auto w=b.split('\t'); line(format("%s=%s&~(1UL<<%s)|(%s>>%s&1)<<%s;",w[0],w[0],w[1],all.length>64?format("%s[%s]",d,k/64):d,k%64,w[1])); }
			line("}");
			return;
		}
		if(left.k==EK.name){ store(s,convert(v,s.t)); return; }
		// An element or a part of an array, or bits of a number or a register.
		auto base=left.a[0];
		auto b=base.k==EK.name?ofCode(s.d,s.t,base.at):expr(base);
		V to_=b;
		cut=0;
		foreach(k,ix;left.a[1..$]){
			if(to_.t.k==K.array){ to_=part(to_,ix,k?cut:0,left.at); continue; }
			if(left.a.length-k>2) fail(left.at,"more indices than there are dimensions");
			bitsInto(to_,ix,v,at);
			cut=0;
			return;
		}
		cut=0;
		flush();
		if(to_.t.k==K.array) line(format("%s.set(%s,%s);",code(to_),code(convert(v,to_.t)),place(at)));
		else line(format("%s=%s;",code(to_),code(convert(v,to_.t))));
	}
	// Bits of what is at a place in D.
	private void bitsInto(V b,E ix,V v,Pos at){
		if(!b.t.whole&&b.t.k!=K.bits&&b.t.k!=K.angle) fail(ix.at,"`"~b.t.toString~"` has no parts");
		immutable n=b.t.k==K.bits?b.t.w:b.t.width;
		immutable wide=b.t.k==K.bits&&n>64;
		bool single, known; string dynamic;
		auto which=indices(ix,n,single,known,dynamic);
		auto d=code(b);
		auto w=wide?d:"cast(ulong)("~d~")";
		string back(string c){ return b.t.k==K.int_?format("%s=qaS(cast(long)%s,%s);",d,c,b.t.w):format("%s=%s;",d,c); }
		flush();
		if(single){
			auto x=code(convert(v,T(K.bit,1)));
			auto i=known?format("%sL",which[0]):"cast(long)("~dynamic~")";
			if(wide) line(format("qaSetW(%s,%s,%s,%s,%s);",d,i,x,n,place(ix.at)));
			else line(back(format("qaWith(%s,%s,%s,%s,%s)",w,i,x,n,place(ix.at))));
			return;
		}
		if(!known) fail(ix.at,"which bits these are has to be known before the program runs");
		auto t=T(K.bits,cast(int)which.length);
		auto x=code(convert(v,t));
		auto xs=t.w<=64?"["~x~"]":x;
		if(wide) line(format("qaSetAllW(%s,[%(%s,%)],%s);",d,which,xs));
		else line(back(format("qaWithAll(%s,[%(%s,%)],%s)",w,which,xs)));
	}

	// ---- Subroutines ----
	private void subroutine(S s){
		if(scopes.length!=1) fail(s.at,"a subroutine is defined outside of all blocks");
		flush();
		dynamicNow();
		auto f=new Sub;
		f.d=fresh("f_"~plainName(s.name)~"_");
		f.result=s.type.k==TK.void_?T(K.void_):resolve(s.type);
		if(f.result.k==K.array) fail(s.type.at,"a subroutine cannot give an array");
		auto y=new Sym(Sym.Is.sub,s.name,s.at);
		y.sub=f;
		string[] ps, copies;
		foreach(ref p;s.params){
			Sym x;
			if(p.type.k==TK.qubit){
				x=new Sym(Sym.Is.qubits,p.name,p.at);
				x.single=!p.type.size;
				x.n=p.type.size?constant(p.type.size,"the size of a register"):1;
				x.d=fresh("q_");
				ps~="const(uint)[] "~x.d;
			}else{
				x=new Sym(Sym.Is.variable,p.name,p.at);
				x.t=resolve(p.type);
				if(x.t.k==K.array&&!p.type.readonly&&!p.type.mutable) fail(p.type.at,"an array that a subroutine takes is `readonly` or `mutable`");
				x.d=fresh("p_"~plainName(p.name)~"_");
				ps~=dType(x.t)~" "~x.d;
				if(x.t.k==K.bits&&x.t.w>64) copies~=format("%s=%s.dup;",x.d,x.d);
			}
			f.params~=x; f.quantum~=x.k==Sym.Is.qubits;
		}
		declare(y); // (it can call itself)
		auto outer=into;
		auto own=appender!string();
		into=&own;
		inSub=true;
		result=f.result;
		immutable l=loops;
		loops=0;
		scope(exit){ into=outer; inSub=false; loops=l; }
		if(f.quantum.count(true)>1){
			ps="uint at_"~ps;
			copies=format("qaApart(at_,%-(%s,%));",f.params.filter!(x=>x.k==Sym.Is.qubits).map!(x=>x.d))~copies;
		}
		line(format("%s %s(%-(%s,%)){",dType(f.result),f.d,ps));
		foreach(c;copies) line(c);
		inScope({
			foreach(x;f.params) declare(x);
			inScope({ block(s.body); });
		},true);
		if(f.result.k!=K.void_) line(format("slqFail(\"the subroutine `%s` ends without a result\",%s);",plainName(s.name),place(s.at)));
		line("}");
		decls~=own[];
	}
	private V invoke(Sym s,E[] args,Pos at){
		if(inGate) fail(at,"a gate cannot call a subroutine");
		auto f=s.sub;
		if(args.length!=f.params.length) fail(at,format("`%s` takes %s argument%s, not %s",s.name,f.params.length,f.params.length==1?"":"s",args.length));
		// (With the qubits behind the parentheses, as `f(x) q`, they come last, wherever the subroutine has them.)
		bool isQuantum(E e){
			E x=e;
			while(x.k==EK.index||x.k==EK.concat) x=x.a[0];
			if(x.k==EK.hardware) return true;
			if(x.k!=EK.name) return false;
			auto y=lookup(x.s,x.at,false);
			return y&&y.k==Sym.Is.qubits;
		}
		E[] classical, quantumOnes;
		foreach(e;args) if(isQuantum(e)) quantumOnes~=e; else classical~=e;
		string[] cs;
		uint[] seen;
		foreach(k,p;f.params){
			if(f.quantum[k]){
				if(!quantumOnes.length) fail(at,"`"~s.name~"` takes a qubit for `"~p.name~"`");
				auto q=quantum(quantumOnes[0]);
				if(q.single!=p.single&&!(q.n==1&&p.n==1)) fail(quantumOnes[0].at,p.single?"expected one qubit":"expected a register");
				quantumOnes=quantumOnes[1..$];
				if(q.n>=0&&q.n!=p.n) fail(q.at,format("expected %s qubits, not %s",p.n,q.n));
				auto c=qcode(q);
				if(q.n<0) c=format("qaOfSize(%s,%s,%s)",c,p.n,place(q.at));
				if(q.known) seen~=q.list;
				cs~=c;
			}else{
				if(!classical.length) fail(at,"`"~s.name~"` takes a value for `"~p.name~"`");
				auto v=expr(classical[0]);
				if(p.t.k==K.array){
					if(p.t.changes&&v.t.k==K.array&&!v.t.changes) fail(v.at,"`"~s.name~"` changes the array, which is `readonly`");
					cs~=code(convert(v,p.t))~(p.t.dims.any!(d=>d>=0)&&v.t.dims.canFind(-1)?format(".ofSize([%(%s,%)],%s)",p.t.dims,place(v.at)):"");
				}else cs~=code(convert(v,p.t));
				classical=classical[1..$];
			}
		}
		auto o=seen.dup.sort;
		foreach(k;1..o.length) if(o[k]==o[k-1]) fail(at,"the same qubit twice in one call");
		dynamicNow();
		if(f.quantum.count(true)>1) cs=place(at).to!string~cs; // (it looks whether they are different qubits)
		return ofCode(format("%s(%-(%s,%))",f.d,cs),f.result,at);
	}

	// ---- Inputs ----
	private V input(string name,T t,Pos at){
		auto x=name in inputs;
		if(!x) fail(at,"the input `"~name~"` has no value: `--run="~name~"=…` gives it one");
		usedInputs[name]=true;
		auto p=new Parser(new Source("--run",*x),"--run");
		p.version_=3;
		auto e=p.expression();
		if(p.cur.t!=TT.eof) fail(p.cur.at,"expected the end of the value");
		if(!steady(e)) fail(e.at,"the value of an input has to be known");
		return convert(expr(e),t);
	}

	// ---- The whole ----
	Compiled translate(){
		into=&body_;
		parser.quickly=&quickly;
		while(auto s=parser.statement()){ lower(s); quicks=null; }
		foreach(k,_;inputs) if(k !in usedInputs) throw new Exception("error: the program has no input `"~k~"`");
		Compiled r;
		// What is printed: the registers in the order of the program, and of the other variables the outputs, if there are any.
		Sym[] shown;
		foreach(s;outputs) if(s.k==Sym.Is.qubits?!onlyBits:!anyOutput||s.name in outputNames) shown~=s;
		uint[] show;
		string[] shows;
		foreach(s;shown){
			if(s is hardwareSym){ s.list=hardware.keys.sort.map!(k=>hardware[k]).array; s.n=s.list.length; }
			if(s.k==Sym.Is.qubits){
				show~=[0u|(s.single?256:0),cast(uint)s.n]; show~=s.list;
				shows~=format("QaShown(0,%s,[%(%s,%)])",s.single,s.list);
			}else if(s.mem!=none){
				show~=[1u|(s.t.k==K.bit?256:0),cast(uint)s.t.w,s.mem];
				shows~=format("QaShown(1,%s,null,%s,%s)",s.t.k==K.bit,s.t.w,s.mem);
			}else{
				dynamicNow();
				auto x=s.t.k==K.angle?ofCode(format("qaRadians(%s,%s)",s.d,s.t.w),T(K.float_),s.at):ofCode(s.d,s.t,s.at);
				if(s.t.k==K.array&&s.t.ek==K.angle) shows~=format("QaShown(2,false,null,0,0,qaText(%s,%s),qaJson(%s,%s))",s.d,s.t.ew?s.t.ew:64,s.d,s.t.ew?s.t.ew:64);
				else shows~=format("QaShown(2,false,null,0,0,qaText(%s),qaJson(%s))",x.code,x.code);
			}
		}
		r.untold=untold;
		if(!dynamic){ pieces=[0,cast(uint)main_.length]; r.words=blob(show,cast(uint)shown.length); return r; }
		flush();
		r.words=blob(show,cast(uint)shown.length);
		string gatesCode;
		if(neededGates.any){
			string num(const(QaNum)[] c){ return format("[%-(%s,%)]",c.map!(x=>format("QaNum(QaOp.%s,%s)",x.op,dNumber(x.v)))); }
			string[] all;
			foreach(k,ref g;gates){
				if(k>=neededGates.length||!neededGates[k]){ all~="QaGate.init"; continue; }
				string[] st;
				foreach(ref s;g.body) st~=format("QaStmt(%s,[%-(%s,%)],[%-(%s,%)],[%(%s,%)])",s.gate,s.mods.map!(m=>format("QaMod(%s,%s,%s)",m.k,m.n,m.e.length?num(m.e):"null")),s.args.map!(a=>num(a)),s.on);
				all~=format("QaGate(%s,%s,%s,[%-(%s,\n%)])",dString(g.name),g.params,g.qubits,st);
			}
			gatesCode=format("shared static this(){ qaGates=[\n%-(%s,\n%)]; }\n",all);
		}
		string ls;
		foreach(k,l;lists) ls~=format("immutable uint[] qaL%s=%s;\n",k,l);
		r.code=ls~gatesCode~decls[]~"void qaProgram(){\n"~body_[]~"}\nvoid slqEntry0(){ qaBegin(); qaUntilEnd(&qaProgram); qaShow_(["~shows.join(",")~"]); }\n"
			~(places.length?"shared static this(){ slqPlaces="~dString(places.join("\n"))~"; slqLines="~dString(lines.join("\n"))~"; }\n":"");
		return r;
	}
	private const(ubyte)[] blob(uint[] show,uint shown){
		// (The last one: 1 if all of the program is this and its qubits are not printed, and 2 if it is all of the program.)
		uint[] r=[qaMagic,qubits,words,cast(uint)matrices.length,cast(uint)main_.length,cast(uint)called.length,shown,cast(uint)show.length,cast(uint)pieces.length,(!dynamic&&onlyBits?1:0)|(dynamic?0:2)];
		auto a=appender!(ubyte[])();
		a.put(cast(ubyte[])r);
		a.put(cast(ubyte[])matrices);
		a.put(cast(ubyte[])main_.all);
		a.put(cast(ubyte[])called.all);
		a.put(cast(ubyte[])show);
		a.put(cast(ubyte[])pieces);
		return a[];
	}
}

// ---- The runtime ----
// ---- What waits, also in a program of Silq ----
// The part of the runtime that keeps gates back in a state of any size: that of every program (see `qLateGate` in slq2d.d).
immutable string qasmWaits=qasmMatrices~q"EOD
// ---- Gates that wait ----
// The qubits are bits of columns, 64 to one. Which one a qubit is changes when two of them change places, and `X` on
// a qubit, under no condition, only says that it is the other way round in there: neither touches the state.
__gshared Col[] qaWords;
__gshared uint[] qaAt;
__gshared ulong[] qaNot;
__gshared uint qaQubits;
__gshared const(QaM)[] qaMatrices; // those of the table of a program of OpenQASM
__gshared bool qaStateless; // nothing is done to the state (see `hqFollow` in hqir2d.d)
// Says what a qubit is found to be: `same`: it is `v` in all rows, or in all but some that the arithmetic leaves; else it is 1 with
// this probability. (Null: chance says it.)
__gshared bool function(bool same,bool v,double one) qaNext;
// Gates wait in two places, as in qblaze: a gate on one qubit, with those on the same qubit before it, as one matrix for
// the qubit (`qaPend`), and what changes each row by itself, `X` and factors under conditions, in a list (`qaQueue`). What
// stands in the list comes before the matrices. So a gate under conditions has to get past the matrices of its qubits: it
// changes on the way, and often into one that can wait in the list as well, as `cx` on a qubit that waits for `H` becomes
// `cz`. If it does not, the matrix that is in its way is done to the rows, which is what can make their number grow. So
// they are not more than they have to be, and what two gates undo is never done. The list is done in one pass over the rows.
// A full state is better off with the gates in the order of the program (see `qOwe`): there they go right on.
struct QaCond{ uint w; ulong mask, value; }
struct QaWait{
	ulong flip;          // of word `w`, or 0 for a factor
	double re=1, im=0;
	uint w;
	uint first, n;       // its conditions
	uint before;         // the step that changed the same qubit before this one, plus 1, or 0
	ubyte check;         // no row may be where they hold (see `qaNone`)
	bool gone;           // something undid it
	uint where;          // of a check: where the program is, see `qaWhereNow`
	QaWide wide;         // something else that it does
	ulong time;          // when it came into the list
}
// A step that does more than `X` or a factor, as a sum of two words of qubits.
abstract class QaWide{
	uint[] before;          // the steps that changed what it changes before it did, plus 1
	QaCond[] reads, writes; // the bits that it asks for, beside its conditions, and those that it changes,
	abstract const(uint)[] changed()const; // by their places
	// To `n` rows, where `on` is not 0 (and all ones).
	abstract void rows(ref const QaRoom words,size_t n,const(ulong)* on);
	// The same with a plane for each qubit (see `QaPlane`), where `on` is 1: `turned` says which one each is, before.
	abstract void turned(const(uint)[] place);
	abstract void planes(QaPlane* p,QaPlane on);
	abstract void planes(ulong* p,ulong on);
	// Whether the two, one right after the other, leave everything as it was: whether that is so if what they ask for beside
	// what they change is the same, and whether it is.
	bool inverse(const QaWide other)const{ return false; }
	bool undoes(const QaWide other)const{ return false; }
	// For `qaChanges`: whether it only turns qubits around, by what it asks for, and a number for what it does, by those of the
	// qubits that it asks for (without those that it changes, unless it only turns them around).
	abstract bool flips()const;
	abstract ulong told(const(ulong)[] numbers)const;
}
__gshared uint qaChecks; // so many of the list are checks
// What is left to be done at the end of the list, to qubits that nothing in it asks for after that, by words: those that have to
// be 0, where a row that has another value goes and counts as an error (`qaMust`) or only goes (`qaMay`), and those that become
// 0, as other qubits say what they were (`qaLose`).
__gshared ulong[] qaMust, qaMay, qaLose;
__gshared bool qaEnds;
__gshared void function() qaDone; // what is to be done when a list is
// Where the program is, as a number that grows: a program of HQIR can say it. It is kept for each check of the list, and for
// each qubit that has to be 0 at the end of it, by places. If some row does not pass, the least of those that it does not pass
// (`qaBadAt`) says where the program has failed, which is found out only when the list is done (`qaFailedAt`, 0: here).
__gshared uint function() qaWhereNow;
__gshared uint[] qaEndWhere;
shared uint qaBadAt;
__gshared uint qaFailedAt;
// (`fails`: whether a row, of the `n` that the thread is at, does not pass. One with next to no amplitude is what the arithmetic
// has left of one that should not be there: it says nothing.)
size_t qaRowsAt;
pragma(inline,false) void qaBad(uint where,size_t n,scope bool delegate(size_t) fails){
	import core.atomic : atomicLoad, cas;
	if(!where||where>=atomicLoad(qaBadAt)) return;
	foreach(i;0..n) if(fails(i)&&qProb(qaRowsAt+i)>1e-20){
		for(;;){ immutable was=atomicLoad(qaBadAt); if(was<=where||cas(&qaBadAt,was,where)) return; }
	}
}
// Whether something of the list or at its end makes a qubit 0 like that. There it is as good as undoing what it was made by. But
// until it is done, rows that differ in nothing else are not the pairs that a gate like `H` needs.
__gshared bool qaLoses;
enum uint qaMost=2048;
__gshared QaWait[] qaQueue; // (made when there is the first: the collector looks through what a program has from the start again and again)
__gshared uint qaQueued;
__gshared QaCond[] qaConds;
__gshared uint qaCondsUsed;
__gshared ulong[] qaReads, qaWrites;       // the qubits that the list asks for, and those that it changes,
__gshared ushort[] qaReadBy;               // and how many steps ask for each, by places;
__gshared uint[] qaLast;                   // the last step that changes each, plus 1; and when one that asks for it came last
__gshared ulong[] qaAskedAt;               // (or one that is gone)
__gshared uint qaGoneSteps, qaFactorsIn;       // how many steps of the list are gone, and how many are factors
// Programs compute something into qubits that are 0, ask for it, and compute it out of them again. So of a qubit that is the
// same in all rows, and that one step of the list changes, it is known what it holds after that: whether the conditions of
// that step held. What asks for it later in the list asks for those instead. So the step that puts the qubit back is
// the one that changed it again, with nothing in between that needs it, and both are gone.
// 0: as in the rows, 1: `was`, or the opposite where these conditions hold, 2: something else, 3: `was`, or anything where they hold.
// (As long as none of the qubits that these ask for has changed after `time`: see `qaTold`.)
struct QaDef{ ubyte state; bool was; uint first, n; ulong time; }
__gshared QaDef[] qaDefs;                  // of the qubits, by their places,
__gshared ushort[] qaCounts;               // and how many steps change each
__gshared ulong[] qaTime;                  // when each was changed last, and
__gshared ulong qaNow;                     // how many changes there were
__gshared ulong[] qaMaskOf, qaValueOf;     // (room for conditions, by words: 0 but where one is looked at)
__gshared uint[] qaTouched;                // (and which words those are)
__gshared QaM[] qaPend;                    // of the qubits, by their places
__gshared ubyte[] qaHas;                   // 0: nothing waits, 1: a matrix that only gives factors, 2: another one
__gshared bool qaDirect;                   // for tests: nothing waits here
__gshared ulong[] qaFixed;                 // the bits of the words that are the same in all rows, as far as that is known
private enum QaM qaX=[0,0, 1,0, 1,0, 0,0], qaOneM=[1,0, 0,0, 0,0, 1,0];
// Room for another word.
void qaGrow(Col c){
	immutable w=qaWords.length, n=64*(w+1);
	qaWords~=c;
	qaNot~=0; qaReads~=0; qaWrites~=0; qaMaskOf~=0; qaValueOf~=0; qaFixed~=ulong.max; qaMust~=0; qaMay~=0; qaLose~=0; qaFill~=0;
	if(qaDefs.length<n){
		immutable m=2*n;
		qaDefs.length=m; qaTime.length=m; qaCounts.length=m; qaReadBy.length=m; qaLast.length=m; qaAskedAt.length=m; qaPend.length=m; qaHas.length=m;
		qaTurner.length=m; qaAsker.length=m; qaTurns.length=m; qaAsks.length=m; qaGone.length=m; qaWanted.length=m; qaUsed.length=m;
	}
	if(qaConds.length<8*(w+1)+8192) qaConds.length=16*(w+1)+8192;
	qaQubits=cast(uint)n;
}
void qaWaitNothing(){
	import core.stdc.stdlib : getenv, atoi;
	auto e=getenv("SLQ_QASM_WAIT");
	qaDirect=e !is null&&e[0]=='0';
	if(auto m=getenv("SLQ_QASM_MOVES")) qaMovesFrom=atoi(m); // (for tests: 1 for every list)
	immutable w=qaWords.length;
	qaQueued=0; qaCondsUsed=0; qaChecks=0; qaLoses=qaEnds=false;
	qaMust=new ulong[w]; qaMay=new ulong[w]; qaLose=new ulong[w];
	if(qaConds.length<64*w+8192) qaConds=new QaCond[64*w+8192];
	qaReads=new ulong[w]; qaWrites=new ulong[w]; qaReadBy=new ushort[64*w]; qaLast=new uint[64*w]; qaAskedAt=new ulong[64*w];
	qaGoneSteps=qaFactorsIn=0;
	qaMaskOf=new ulong[w]; qaValueOf=new ulong[w]; qaTouched=new uint[4*w+16];
	qaDefs=new QaDef[64*w]; qaCounts=new ushort[64*w]; qaTime=new ulong[64*w]; qaNow=0;
	qaPend=new QaM[64*w]; qaFill=new ulong[w];
	qaHas=new ubyte[64*w];
	qaFixed=new ulong[w]; qaFixed[]=ulong.max;
	qaFewest=1; qaPasses=qaLooked=qaMissed=0; qaPause=8; qaFine=qaTurnedRows=0; qaTrial=0; qaTrials=1; qaUsed=new uint[64*w];
	e=getenv("SLQ_QASM_LATE");
	qaLazy=!qaDirect&&(e?e[0]!='0':qaQubits>10); // (`1`: also for few qubits)
	qaLateMost=cast(uint)(qaQubits>1<<9?1<<20:qaQubits*(4*qaQubits+64));
	qaTurner=new uint[64*w]; qaAsker=new uint[64*w]; qaTurns=new uint[64*w]; qaAsks=new uint[64*w]; qaGone=new bool[64*w]; qaWanted=new uint[64*w];
	qaLates=qaLateCondsUsed=qaLateBeforeUsed=qaLateLinksUsed=qaIdles=qaLateLeft=0;
	qaTried=false;
}
pragma(inline,true) bool qaNothing(double re,double im){ return re==0&&im==0; }
pragma(inline,true) bool qaDiag(ref const QaM m){ return m[2]==0&&m[3]==0&&m[4]==0&&m[5]==0; }
pragma(inline,true) bool qaAnti(ref const QaM m){ return m[0]==0&&m[1]==0&&m[6]==0&&m[7]==0; }
pragma(inline,true) bool qaOther(uint at){ return (qaNot[at>>6]>>(at&63)&1)!=0; }
// The matrix as the rows have it, where the qubit is the other way round.
pragma(inline,true) QaM qaTurned(ref const QaM m){ return [m[6],m[7], m[4],m[5], m[2],m[3], m[0],m[1]]; }
bool qaFullNow(){ return qOwed||qDense||qFull||qN>=qFullFrom&&!qNotFull&&qFindFull(); }
// Whether that qubit is one of those that a full state has every value of. `X` on another one, under conditions on
// those, leaves a state that is not full any more.
bool qaInFull(uint at){
	import core.bitop : bsr;
	auto c=qaWords[at>>6]; immutable one=1UL<<(at&63);
	foreach(k;0..bsr(qN)+qFullNews) if(qFullCol[k] is c&&(qFullFlip[k]&one)) return true;
	return false;
}
// What the first row has for a word. (One that is the same in all rows need not have a column: see `hpGrow`.)
__gshared ulong[] qaFill; // what the words without a column are
pragma(inline,true) ulong qaFirst(size_t w){ auto c=qaWords[w]; return c.isLive?cast(ulong)qFirstRow()[c.slot]:qaFill[w]; }
// Such a word gets its column.
void qaReal(size_t w){
	auto c=qaWords[w];
	if(c.isLive) return;
	qNeed(c,null);
	auto v=c.v;
	immutable fill=cast(long)qaFill[w];
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) v[i]=fill; });
	c.live=true;
}
// A gate on one qubit, at the place `at`, after what waits for it.
void qaOne(uint at,ref const QaM g){
	QaM m=qaOther(at)?qaTurned(g):g;
	if(qaHas[at]) m=qaMul(m,qaPend[at]);
	qaWaits(at,m);
	if(qaDirect) qaPendOut(at);
}
void qaWaits(uint at,QaM m){
	if(qaAnti(m)){
		// `X` after a factor for either value: the qubit is the other way round.
		m=[m[4],m[5], 0,0, 0,0, m[2],m[3]];
		qaNot[at>>6]^=1UL<<(at&63);
	}
	qaPend[at]=m;
	qaHas[at]=m==qaOneM?0:qaDiag(m)?1:2;
}
// What waits for a qubit is done, or goes into the list.
void qaPendOut(uint at){
	immutable has=qaHas[at], w=at>>6, one=1UL<<(at&63);
	if(!has) return;
	QaM m=qaPend[at];
	qaHas[at]=0;
	// (A factor goes into the list, in a full state only if it has to come after it: see `qaUnder`.)
	if(has==1&&!qaDirect&&(qaWrites[w]&one||!qaFullNow())){ qaFactors(m,at,null); return; }
	enum double half=0.70710678118654752440;
	static immutable QaM xh=[half,0, -half,0, half,0, half,0];
	if(m==xh){ m=qH; qaNot[w]^=one; } // (`X` after `H`: only `H` touches the rows)
	if(((has==2?qaReads[w]:0)|qaWrites[w])&one||has==2&&qaLoses) qaQueueOut();
	if(has==2) qaFixed[w]&=~one;
	qaReal(w);
	qaPasses++;
	qGateIf(qaWords[w],at&63,one,false,m);
}
// The conditions of a gate, as they are for the rows: one for each word. `c`: places, with the highest bit set where it
// has to be 0. They go into `qaConds`, behind what is there.
uint qaAsk(const(uint)[] c){
	immutable from=qaCondsUsed;
	uint n=0;
	foreach(u;c){
		immutable at=u&~qaZero, one=1UL<<(at&63);
		uint k=0;
		while(k<n&&qaConds[from+k].w!=at>>6) k++;
		if(k==n){ qaConds[from+k]=QaCond(at>>6,0,0); n++; }
		auto x=&qaConds[from+k];
		x.mask|=one;
		if(((u&qaZero)==0)!=qaOther(at)) x.value|=one;
	}
	return n;
}
bool qaSame(ref const QaWait a,ref const QaWait b){
	if(a.n!=b.n) return false;
	foreach(k;0..a.n) if(qaConds[a.first+k]!=qaConds[b.first+k]) return false;
	return true;
}
// Whether a changes what b asks for. (With what is known about qubits a step can also ask for the qubit that it changes: one
// that another qubit holds as well can be made 0 that way. Such a step does not undo itself.)
bool qaDecides(ref const QaWait a,ref const QaWait b){
	bool asks(uint w,ulong bits){
		foreach(k;0..b.n) if(qaConds[b.first+k].w==w&&(qaConds[b.first+k].mask&bits)) return true;
		if(b.wide !is null) foreach(ref r;b.wide.reads) if(r.w==w&&(r.mask&bits)) return true;
		return false;
	}
	if(a.flip) return asks(a.w,a.flip);
	if(a.wide !is null) foreach(ref r;a.wide.writes) if(asks(r.w,r.mask)) return true;
	return false;
}
// Whether two of the list can change places.
bool qaCommute(ref const QaWait a,ref const QaWait b){ return !qaDecides(a,b)&&!qaDecides(b,a); }
// The conditions of a step, asked of the rows as they were before the list as far as that is known, in its place in
// `qaConds`. Says 0 if they never hold.
bool qaKnownNow(ref QaWait x){
	import core.bitop : bsf;
	auto from=&qaConds[0]+x.first;
	bool needed=false;
	foreach(k;0..x.n) if(from[k].mask&(qaWrites[from[k].w]|qaFixed[from[k].w])){ needed=true; break; }
	if(!needed){ qaInOrder(from[0..x.n]); return true; }
	uint touched=0;
	bool never=false, more=false;
	void ask(size_t w,ulong mask,ulong value){
		immutable fixed=mask&qaFixed[w]&~qaWrites[w];
		if(fixed){
			if((qaFirst(w)^value)&fixed){ never=true; return; }
			mask&=~fixed; value&=~fixed;
			if(!mask) return;
		}
		if(!qaMaskOf[w]){
			if(touched==qaTouched.length) qaTouched.length*=2;
			qaTouched[touched++]=cast(uint)w;
		}else if((qaValueOf[w]^value)&(qaMaskOf[w]&mask)) never=true;
		qaMaskOf[w]|=mask; qaValueOf[w]|=value;
		if(mask&qaWrites[w]) more=true;
	}
	scope(exit) foreach(w;qaTouched[0..touched]) qaMaskOf[w]=qaValueOf[w]=0;
	foreach(k;0..x.n) ask(from[k].w,from[k].mask,from[k].value);
	// Those that the list changed: with what each is told by, and with the others that hold as well.
	while(more&&!never){
		more=false;
		for(uint t=0;t<touched;t++){
			immutable w=qaTouched[t];
			for(ulong left=qaMaskOf[w]&qaWrites[w];left;left&=left-1){
				immutable one=left&-left;
				auto d=&qaDefs[w*64+bsf(left)];
				if(!(d.state&1)||!qaTold(*d)) continue;
				immutable holds=((qaValueOf[w]&one)!=0)!=d.was;
				void gone(){ qaMaskOf[w]&=~one; qaValueOf[w]&=~one; more=true; }
				if(d.state==3){
					if(holds) foreach(ref e;qaConds[d.first..d.first+d.n]) if((qaValueOf[e.w]^e.value)&(qaMaskOf[e.w]&e.mask)) never=true;
				}else if(holds){
					gone();
					foreach(ref e;qaConds[d.first..d.first+d.n]) ask(e.w,e.mask,e.value);
				}else{
					// (One of its conditions does not hold. If all but one do, that one.)
					size_t other=size_t.max;
					ulong which=0;
					bool against=false;
					foreach(k;d.first..d.first+d.n){
						auto e=&qaConds[k];
						if((qaValueOf[e.w]^e.value)&(qaMaskOf[e.w]&e.mask)){ against=true; break; }
						immutable rest=e.mask&~qaMaskOf[e.w];
						if(!rest) continue;
						which=other==size_t.max?rest:0;
						other=k;
					}
					if(against) gone();
					else if(other==size_t.max) never=true;
					else if(which&&!(which&(which-1))){ gone(); auto e=&qaConds[other]; ask(e.w,which,(e.value^which)&which); }
				}
				if(never) return false;
			}
		}
	}
	if(never) return false;
	x.n=0;
	foreach(w;qaTouched[0..touched]) if(auto m=qaMaskOf[w]){ from[x.n++]=QaCond(w,m,qaValueOf[w]); qaMaskOf[w]=0; }
	qaInOrder(from[0..x.n]);
	return true;
}
// Conditions are in the order of their words, so that the same ones look the same.
void qaInOrder(QaCond[] c){
	foreach(k;1..c.length){
		auto x=c[k];
		size_t j=k;
		while(j&&c[j-1].w>x.w){ c[j]=c[j-1]; j--; }
		c[j]=x;
	}
}
// Whether the qubits that the conditions of a definition ask for are what they were when it was made. (Its own step can have changed one
// of them.)
bool qaTold(ref const QaDef d){
	import core.bitop : bsf;
	foreach(ref e;qaConds[d.first..d.first+d.n]) for(ulong left=e.mask;left;left&=left-1) if(qaTime[e.w*64+bsf(left)]>=d.time) return false;
	return true;
}
// Room for another step.
void qaRoom(){
	bool full(){ return qaQueued==qaMost||qaCondsUsed+2*qaWords.length>qaConds.length; }
	if(!qaQueue.length) qaQueue=new QaWait[](qaMost);
	if(full()&&qaGoneSteps>=qaMost/4) qaCompact();
	if(full()) qaQueueOut();
}
// A step comes into the list.
void qaComes(ref QaWait x){
	import core.bitop : bsf;
	x.time=++qaNow;
	qaCondsUsed+=x.n;
	immutable id=qaQueued+1; // (its number, plus 1)
	void asks(size_t w,ulong mask){
		qaReads[w]|=mask;
		for(ulong left=mask;left;left&=left-1){ immutable at=w*64+bsf(left); qaReadBy[at]++; qaAskedAt[at]=x.time; }
	}
	foreach(ref c;qaConds[x.first..x.first+x.n]) asks(c.w,c.mask);
	if(x.flip){
		immutable at=x.w*64+bsf(x.flip);
		x.before=qaLast[at];
		qaQueue[qaQueued++]=x;
		qaIsChanged(at,id);
	}else if(x.wide !is null){
		foreach(ref c;x.wide.reads) asks(c.w,c.mask);
		auto changed=x.wide.changed;
		x.wide.before=new uint[changed.length];
		foreach(j,at;changed) x.wide.before[j]=qaLast[at];
		qaQueue[qaQueued++]=x;
		foreach(at;changed) qaIsChanged(at,id);
	}else{ qaQueue[qaQueued++]=x; if(!x.check) qaFactorsIn++; }
}
void qaIsChanged(uint at,uint id){
	qaCounts[at]++;
	qaLast[at]=id;
	qaTime[at]=qaQueue[id-1].time;
	qaWrites[at>>6]|=1UL<<(at&63);
	qaDefine(at);
}
// What is known of a qubit by the steps that change it.
void qaDefine(uint at){
	auto d=&qaDefs[at];
	immutable w=at>>6, one=1UL<<(at&63), n=qaCounts[at];
	if(n!=1||!(qaFixed[w]&one)){ d.state=n?2:0; return; }
	auto x=&qaQueue[qaLast[at]-1];
	d.state=x.wide is null?1:3;
	d.was=(qaFirst(w)&one)!=0;
	d.first=x.first; d.n=x.n; d.time=x.time;
}
// Which step changed a qubit before step k did.
ref uint qaBefore(uint k,uint at){
	auto x=&qaQueue[k];
	if(x.wide is null) return x.before;
	foreach(j,a;x.wide.changed) if(a==at) return x.wide.before[j];
	assert(0);
}
// Step k goes: something undid it, or nothing needs what it does.
void qaGoes(uint k){
	import core.bitop : bsf;
	auto x=&qaQueue[k];
	void asks(size_t w,ulong mask){
		for(ulong left=mask;left;left&=left-1) if(!--qaReadBy[w*64+bsf(left)]) qaReads[w]&=~(left&-left);
	}
	foreach(ref c;qaConds[x.first..x.first+x.n]) asks(c.w,c.mask);
	void change(uint at){
		uint* link=&qaLast[at];
		while(*link!=k+1) link=&qaBefore(*link-1,at);
		*link=qaBefore(k,at);
		immutable last=qaLast[at];
		if(!--qaCounts[at]) qaWrites[at>>6]&=~(1UL<<(at&63));
		qaTime[at]=last?qaQueue[last-1].time:0;
		qaDefine(at);
	}
	if(x.flip) change(cast(uint)(x.w*64+bsf(x.flip)));
	else if(x.wide !is null){
		foreach(ref c;x.wide.reads) asks(c.w,c.mask);
		foreach(at;x.wide.changed) change(at);
	}else if(x.check) qaChecks--; else qaFactorsIn--;
	x.gone=true;
	qaGoneSteps++;
	if(k+1!=qaQueued) return;
	while(qaQueued&&qaQueue[qaQueued-1].gone){ qaQueued--; qaGoneSteps--; }
	qaCondsUsed=qaQueued?qaQueue[qaQueued-1].first+qaQueue[qaQueued-1].n:0;
}
// Those that are gone leave the list.
void qaCompact(){
	import core.bitop : bsf;
	__gshared uint[] to;
	if(!to.length) to=new uint[](qaMost+1);
	uint n=0, used=0;
	foreach(k;0..qaQueued){
		auto x=qaQueue[k];
		if(x.gone) continue;
		foreach(j;0..x.n) qaConds[used+j]=qaConds[x.first+j];
		x.first=used; used+=x.n;
		x.before=to[x.before];
		if(x.wide !is null) foreach(ref b;x.wide.before) b=to[b];
		qaQueue[n++]=x;
		to[k+1]=n;
	}
	qaQueued=n; qaCondsUsed=used; qaGoneSteps=0;
	foreach(w,written;qaWrites) for(ulong left=written;left;left&=left-1){
		immutable at=cast(uint)(w*64+bsf(left));
		qaLast[at]=to[qaLast[at]];
		if(qaDefs[at].state&1) qaDefs[at].first=qaQueue[qaLast[at]-1].first;
	}
}
// Whether a step after the one with the number k-1 asks for a qubit.
bool qaAskedSince(uint at,uint k){
	if(!qaReadBy[at]||qaAskedAt[at]<=qaQueue[k-1].time) return false;
	if(qaQueued-k>256) return true;
	immutable w=at>>6, one=1UL<<(at&63);
	foreach_reverse(j;k..qaQueued){
		auto x=&qaQueue[j];
		if(x.gone) continue;
		foreach(ref c;qaConds[x.first..x.first+x.n]) if(c.w==w&&(c.mask&one)) return true;
		if(x.wide !is null) foreach(ref c;x.wide.reads) if(c.w==w&&(c.mask&one)) return true;
	}
	return false;
}
// When something that conditions ask for changed last.
ulong qaSince(const(QaCond)[] c){
	import core.bitop : bsf;
	ulong r=0;
	foreach(ref e;c) for(ulong left=e.mask&qaWrites[e.w];left;left&=left-1){ immutable t=qaTime[e.w*64+bsf(left)]; if(t>r) r=t; }
	return r;
}
// Something that is done to each row by itself: `X` at the place `flip`, or a factor, under conditions.
void qaPut(uint flip,double re,double im,const(uint)[] c){
	if(qaStateless) return;
	void always(){
		if(flip==uint.max){ immutable f=Amp(re,im); qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f); }
		else{ immutable QaM was=qaHas[flip]?qaPend[flip]:qaOneM, x=qaX; qaWaits(flip,qaMul(was,x)); }
	}
	if(!c.length){ always(); return; }
	qaRoom();
	QaWait x;
	x.first=qaCondsUsed;
	x.n=qaAsk(c);
	if(!qaDirect&&!qaKnownNow(x)) return;
	if(!x.n){ always(); return; }
	// (One under the same conditions undoes it, if nothing between them is in the way.)
	if(flip!=uint.max){
		x.w=flip>>6; x.flip=1UL<<(flip&63);
		if(qaCounts[flip]&&!asksItself(x)){
			immutable since=qaSince(qaConds[x.first..x.first+x.n]);
			for(uint k=qaLast[flip];k;){
				auto y=&qaQueue[k-1];
				if(y.time<=since) break;
				if(y.wide !is null){ if(y.wide.changed.length!=1) break; k=y.wide.before[0]; continue; }
				if(qaSame(*y,x)){ if(qaAskedSince(flip,k)) break; qaGoes(k-1); return; }
				k=y.before;
			}
		}
	}else{
		x.re=re; x.im=im;
		if(qaFactorsIn) foreach_reverse(k;qaQueued>24?qaQueued-24:0..qaQueued){
			auto y=&qaQueue[k];
			if(y.gone) continue;
			if(!y.flip&&!y.check&&y.wide is null&&qaSame(*y,x)){
				immutable f=qTimes(Amp(y.re,y.im),Amp(re,im));
				y.re=f.re; y.im=f.im;
				import std.math : abs;
				if(abs(f.re-1)<=1e-15&&abs(f.im)<=1e-15) qaGoes(k);
				return;
			}
			if(!qaCommute(*y,x)) break;
		}
	}
	qaComes(x);
}
// A step of another kind, under conditions, after what waits for the qubits that it changes. (`make` gets the conditions, as they
// are for the rows: see `qaMeans`.)
void qaPutWide(const(uint)[] c,scope QaWide delegate(ref const QaWait) make){
	if(qaStateless) return;
	foreach(u;c) if(qaHas[u&~qaZero]==2) qaPendOut(u&~qaZero);
	qaRoom();
	QaWait x;
	x.first=qaCondsUsed;
	x.n=qaAsk(c);
	if(!qaDirect&&!qaKnownNow(x)) return;
	auto wide=x.wide=make(x);
	// (The last one that changed the same, under the same conditions, is what it takes back.)
	auto changed=wide.changed;
	immutable k=qaLast[changed[0]];
	if(k&&!asksItself(x)&&qaTakesBack(x,k)) qaGoes(k-1);
	else qaComes(x);
	if(qaDirect) qaQueueOut();
}
bool qaTakesBack(ref const QaWait x,uint k){
	auto y=&qaQueue[k-1];
	if(y.wide is null||!qaSame(*y,x)||!x.wide.undoes(y.wide)) return false;
	foreach(at;x.wide.changed) if(qaLast[at]!=k||qaAskedSince(at,k)) return false;
	return qaSince(qaConds[x.first..x.first+x.n])<y.time&&qaSince(x.wide.reads)<=y.time;
}
// What a qubit is for a step at the end of the list, where the conditions of the step hold, as the rows have it: a place, or
// nothing (`uint.max`), and whether it is the opposite of that (or 1). A qubit that was the same in all rows, and is a copy
// of another one now, is that one: so the copy goes, when it is taken back, and never gets to the rows.
struct QaMeans{ uint at; bool other; }
QaMeans qaMeans(uint at,ref const QaWait x){
	immutable w=at>>6, one=1UL<<(at&63);
	bool v;
	if(qaKnows(at,v)) return QaMeans(uint.max,v);
	immutable no=qaOther(at);
	if(qaDirect||!(qaWrites[w]&one)) return QaMeans(at,no);
	auto d=&qaDefs[at];
	if(d.state!=1||!qaTold(*d)) return QaMeans(at,no);
	// (It is `was`, or the opposite where these hold.)
	uint only=uint.max; bool sense=false;
	foreach(j;0..d.n){
		auto e=qaConds[d.first+j];
		ulong left=e.mask;
		foreach(k;0..x.n){
			auto c=&qaConds[x.first+k];
			if(c.w!=e.w) continue;
			if((c.value^e.value)&(c.mask&e.mask)) return QaMeans(uint.max,d.was!=no); // (they never do, there)
			left&=~c.mask;
		}
		if(!left) continue;
		if(only!=uint.max||left&(left-1)) return QaMeans(at,no);
		import core.bitop : bsf;
		only=e.w*64+bsf(left); sense=(e.value&left)!=0;
	}
	if(only==uint.max) return QaMeans(uint.max,d.was==no);
	// (As the row has it: was^(bit==sense).)
	return QaMeans(only,(d.was==sense)!=no);
}
// Whether a step asks, in its conditions, for something that it changes.
bool asksItself(ref const QaWait x){
	foreach(k;0..x.n){
		auto c=&qaConds[x.first+k];
		if(x.flip&&c.w==x.w&&(c.mask&x.flip)) return true;
		if(x.wide !is null) foreach(ref r;x.wide.writes) if(r.w==c.w&&(r.mask&c.mask)) return true;
	}
	return false;
}
// No row may be where these conditions hold. Those that are go, and if that `counts`, what they weigh adds to the error of the
// run, and more than 1e-8 of it is a bad forget.
void qaNone(const(uint)[] c,bool counts){
	if(qaStateless) return;
	foreach(u;c) if(qaHas[u&~qaZero]==2) qaPendOut(u&~qaZero);
	qaRoom();
	QaWait x;
	x.check=counts?1:2;
	x.first=qaCondsUsed;
	x.n=qaAsk(c);
	if(!qaKnownNow(x)) return;
	if(counts&&x.n&&qaWhereNow !is null) x.where=qaWhereNow();
	if(!x.n){
		// (All rows are.)
		if(qaChecks) qaQueueOut();
		if(counts) slqFail("bad forget");
		return;
	}
	qaComes(x);
	qaChecks++;
	if(qaDirect) qaQueueOut();
}
__gshared double qaError=0;
enum qaErrorBound=1e-8;
// The rows with a mark go.
void qaRowsGo(const(ubyte)[] marks){
	immutable n=qN;
	auto gone=new bool[n];
	double lost=0, total=0;
	bool any=false;
	foreach(i;0..n){
		immutable p=qProb(i);
		total+=p;
		if(marks[i]){ gone[i]=true; any=true; if(marks[i]&1) lost+=p; }
	}
	if(!any) return;
	if(lost>0&&total>0){
		qaError+=lost/total*(1-qaError);
		if(qaError>qaErrorBound){
			import core.atomic : atomicLoad;
			immutable at=atomicLoad(qaBadAt);
			qaFailedAt=at==uint.max?0:at;
			slqFail("bad forget");
		}
	}
	qLeave(gone);
}
// A matrix that only gives factors, under conditions: one for all, and one where the qubit is 1.
void qaFactors(ref const QaM m,uint at,const(uint)[] c){
	if(m[0]!=1||m[1]!=0) qaPut(uint.max,m[0],m[1],c);
	immutable d=qaOver(Amp(m[6],m[7]),Amp(m[0],m[1]));
	if(d.re==1&&d.im==0) return;
	uint[16] room=void;
	auto all=c.length<16?room[0..c.length+1]:new uint[c.length+1];
	all[0..$-1]=c[];
	all[$-1]=qaOther(at)?at|qaZero:at; // (where the row has a 1)
	qaPut(uint.max,d.re,d.im,all);
}
pragma(inline,true) Amp qaOver(Amp a,Amp b){ return b.re==1&&b.im==0?a:qTimes(a,Amp(b.re,-b.im)); }
// `X` with factors, inside of what waits for the qubit, which gets a part of them.
void qaFlips(ref const QaM m,uint at,const(uint)[] c){
	immutable QaM was=qaHas[at]?qaPend[at]:qaOneM;
	if(!c.length){ qaWaits(at,qaMul(was,m)); return; }
	Amp u=Amp(m[2],m[3]), v=Amp(m[4],m[5]), g=u, d=Amp(1,0);
	if(u!=v){
		import std.math : atan2;
		// g²=u·v, and u=g·d.
		immutable q=qTimes(u,v), h=qaCis(atan2(q.im,q.re)/2);
		g=Amp(h.re,h.im);
		d=qaOver(u,g);
	}
	if(g.re!=1||g.im!=0) qaPut(uint.max,g.re,g.im,c);
	if(d.re!=1||d.im!=0){
		QaM t=[1,0, 0,0, 0,0, d.re,d.im];
		qaFactors(t,at,null);
		t[7]=-t[7];
		qaWaits(at,qaMul(was,t));
	}
	qaPut(at,1,0,c);
}
// A factor where some qubits are what they have to be. (`inside`: one whose waiting matrix has been taken into account.)
void qaFactorWhere(const(uint)[] c,double re,double im,uint inside){
	// Of the qubits that wait for something else than factors, one can be what the others are conditions for.
	uint keep=uint.max;
	uint others=0;
	QaM kept;
	foreach(u;c){
		immutable at=u&~qaZero;
		if(at==inside||qaHas[at]!=2) continue;
		if(keep==uint.max){
			immutable on=((u&qaZero)==0)!=qaOther(at);
			QaM f=on?[1,0, 0,0, 0,0, re,im]:[re,im, 0,0, 0,0, 1,0];
			immutable back=qaDagger(qaPend[at]);
			f=qaMul(f,qaPend[at]);
			f=qaMul(back,f);
			if(qaAnti(f)||qaDiag(f)){ keep=at; kept=f; continue; }
		}
		others++;
	}
	if(others) foreach(u;c){ immutable at=u&~qaZero; if(at!=inside&&at!=keep&&qaHas[at]==2) qaPendOut(at); }
	if(keep==uint.max){ qaPut(uint.max,re,im,c); return; }
	uint[16] room=void;
	uint[] rest=c.length<=16?room[0..c.length-1]:new uint[c.length-1];
	size_t n=0;
	foreach(u;c) if((u&~qaZero)!=keep) rest[n++]=u;
	if(qaDiag(kept)) qaFactors(kept,keep,rest); else qaFlips(kept,keep,rest);
}
// A gate under conditions, at places.
void qaUnder(ref const QaM g,uint at,const(uint)[] c){
	bool full(){ return qaDirect||qaFullNow()&&(qaDiag(g)||qaInFull(at)); }
	// (Whether it has to come after the list. If it does, and changes each row by itself, it goes into the list: that can hold
	// something that is computed, asked for, and put back later.)
	bool after(){
		if(!qaQueued) return false;
		if(qaCondsUsed+2*qaWords.length>qaConds.length) return true;
		if(((qaDiag(g)?0:qaReads[at>>6])|qaWrites[at>>6])>>(at&63)&1) return true;
		foreach(u;c) if(qaWrites[(u&~qaZero)>>6]>>(u&63)&1) return true;
		return false;
	}
	if(full()&&(qaDirect||!(qaDiag(g)||qaAnti(g))||!after())){
		if(after()) qaQueueOut();
		if(full()){ // (still, after what the list did)
			if(qaHas[at]) qaPendOut(at);
			foreach(u;c) if(qaHas[u&~qaZero]==2) qaPendOut(u&~qaZero);
			if(after()) qaQueueOut();
			qaToRows(g,at,c);
			return;
		}
	}
	for(;;){
		immutable QaM m=qaOther(at)?qaTurned(g):g;
		QaM u=m;
		if(qaHas[at]){ immutable back=qaDagger(qaPend[at]); u=qaMul(m,qaPend[at]); u=qaMul(back,u); }
		if(qaDiag(u)){
			// Factors: where the conditions hold, and where the qubit is 1 as well.
			if(u[0]!=1||u[1]!=0) qaFactorWhere(c,u[0],u[1],uint.max);
			// (That can have done to the rows what waited for one of the others, not for this one.)
			immutable d=qaOver(Amp(u[6],u[7]),Amp(u[0],u[1]));
			if(d.re!=1||d.im!=0){
				uint[16] room=void;
				auto all=c.length<16?room[0..c.length+1]:new uint[c.length+1];
				all[0..$-1]=c[];
				all[$-1]=qaOther(at)?at|qaZero:at;
				qaFactorWhere(all,d.re,d.im,at);
			}
			return;
		}
		if(qaAnti(u)){
			bool done=false;
			foreach(x;c) if(qaHas[x&~qaZero]==2){ qaPendOut(x&~qaZero); done=true; }
			if(done&&qaFullNow()&&qaInFull(at)){ qaUnder(g,at,c); return; }
			qaFlips(u,at,c);
			return;
		}
		if(qaHas[at]==2&&(qaDiag(m)||qaAnti(m))){ qaPendOut(at); if(qaFullNow()&&(qaDiag(g)||qaInFull(at))){ qaUnder(g,at,c); return; } continue; }
		// One that can make rows of rows.
		if(qaHas[at]) qaPendOut(at);
		foreach(x;c) if(qaHas[x&~qaZero]==2) qaPendOut(x&~qaZero);
		qaQueueOut();
		qaToRows(g,at,c);
		return;
	}
}
void qaToRows(ref const QaM g,uint at,const(uint)[] c){
	immutable QaM m=qaOther(at)?qaTurned(g):g;
	qaPasses++;
	if(qaLoses&&!qaDiag(m)) qaQueueOut();
	immutable from=qaCondsUsed, n=qaAsk(c);
	QIf[8] room;
	auto when=n<=8?room[0..n]:new QIf[n];
	qaReal(at>>6);
	foreach(k;0..n) qaReal(qaConds[from+k].w);
	foreach(k;0..n) when[k]=QIf(qaWords[qaConds[from+k].w],qaConds[from+k].mask,qaConds[from+k].value);
	if(!qaDiag(m)) qaFixed[at>>6]&=~(1UL<<(at&63));
	qGateIf(qaWords[at>>6],at&63,1UL<<(at&63),false,m,when);
}
// What the list changes for good (`qaWrites`). Each qubit has a number that says what it is, as a function of what the rows
// have before the list. `X` where a qubit is 1 adds (`^`) the number of that one; where more conditions hold, a number that is
// made of all of theirs. So what is done to a qubit twice goes away, whatever else is done to it and whatever asks for it
// in between, as long as the conditions are the same functions then. (Of a sum there is no such number: the last one that a word
// of qubits got, if it is what they still have, goes when the same is taken away. That two functions have the same number by
// chance happens once in 2^64 times.)
__gshared ulong[] qaNumbers; // of the qubits, by their places
enum ulong qaTrue=0x9E37_79B9_7F4A_7C15; // of what always holds; and 0 of what never does
pragma(inline,true) ulong qaMix(ulong x){ x^=x>>30; x*=0xBF58_476D_1CE4_E5B9; x^=x>>27; x*=0x94D0_49BB_1331_11EB; return x^x>>31; }
pragma(inline,true) ulong qaNumberAt(size_t at){ return qaMix((at+1)*qaTrue); }
// Of whether conditions hold, in a list.
ulong qaHolding(const(QaCond)[] c){
	import core.bitop : bsf;
	ulong[8] all=void;
	ulong sum=0;
	size_t n=0;
	foreach(ref e;c) next: for(ulong left=e.mask;left;left&=left-1){
		immutable x=qaNumbers[e.w*64+bsf(left)]^(e.value&left&-left?0:qaTrue);
		if(x==qaTrue) continue;
		if(!x) return 0;
		foreach(y;all[0..n<$?n:$]){ if(y==x) continue next; if((y^x)==qaTrue) return 0; }
		if(n<all.length) all[n]=x;
		n++;
		sum+=qaMix(x);
	}
	return n==0?qaTrue:n==1?all[0]:qaMix(sum+n);
}
void qaChanges(QaWait[] list){
	import core.bitop : bsf;
	__gshared ulong[] asked, gave;
	__gshared uint[] kept;
	if(!kept.length){ asked=new ulong[](qaMost); gave=new ulong[](qaMost); kept=new uint[](qaMost); }
	__gshared ulong[] was; // (the numbers that qubits had before a sum changed them)
	size_t top=0;
	if(qaNumbers.length<64*qaWords.length){
		immutable had=qaNumbers.length;
		qaNumbers.length=64*qaWords.length;
		foreach(at;had..qaNumbers.length) qaNumbers[at]=qaNumberAt(at);
	}
	foreach(k,ref x;list){
		if(!x.flip&&x.wide is null) continue;
		immutable holds=qaHolding(qaConds[x.first..x.first+x.n]);
		if(!holds) continue;
		if(x.flip){ qaNumbers[x.w*64+bsf(x.flip)]^=holds; continue; }
		auto changed=x.wide.changed;
		immutable h=qaMix(x.wide.told(qaNumbers)^qaMix(holds));
		if(x.wide.flips){ foreach(j,at;changed) qaNumbers[at]^=qaMix(h+j*qaTrue); continue; }
		immutable last=qaLast[changed[0]];
		bool undone=last&&asked[last-1]==h&&x.wide.inverse(list[last-1].wide);
		if(undone) foreach(j,at;changed) if(qaLast[at]!=last||qaNumbers[at]!=qaMix(gave[last-1]+j*qaTrue)){ undone=false; break; }
		if(undone){
			foreach(j,at;changed){ qaNumbers[at]=was[kept[last-1]+j]; qaLast[at]=list[last-1].wide.before[j]; }
			continue;
		}
		if(was.length<top+changed.length) was.length=2*(top+changed.length);
		asked[k]=h; kept[k]=cast(uint)top;
		ulong g=h;
		foreach(j,at;changed){
			g=qaMix(g+qaNumbers[at]);
			was[top++]=qaNumbers[at];
			x.wide.before[j]=qaLast[at]; qaLast[at]=cast(uint)k+1;
		}
		gave[k]=g;
		foreach(j,at;changed) qaNumbers[at]=qaMix(g+j*qaTrue);
	}
	foreach(w,ref x;qaWrites) for(ulong left=x;left;left&=left-1){
		immutable at=w*64+bsf(left), before=qaNumberAt(at);
		if(qaNumbers[at]==before) x&=~(left&-left);
		qaNumbers[at]=before; qaLast[at]=0;
	}
}
// The steps that only make what is lost at the end of the list go.
QaWait[] qaNeeded(QaWait[] list){
	auto dead=qaLose.dup; // (of each word, the qubits that nothing after this step asks for)
	auto stays=new bool[list.length];
	foreach_reverse(k,ref x;list){
		bool idle=x.flip||x.wide !is null;
		if(x.flip&&(x.flip&~dead[x.w])) idle=false;
		if(x.wide !is null) foreach(ref y;x.wide.writes) if(y.mask&~dead[y.w]) idle=false;
		if(idle) continue;
		stays[k]=true;
		foreach(ref c;qaConds[x.first..x.first+x.n]) dead[c.w]&=~c.mask;
		if(x.wide !is null) foreach(ref y;x.wide.reads) dead[y.w]&=~y.mask;
	}
	size_t n=0;
	foreach(k,s;stays) if(s){ if(n!=k) list[n]=list[k]; n++; }
	return list[0..n];
}
// Those `X` that change qubits of one word under the same conditions are one step.
QaWait[] qaTogether(QaWait[] list){
	size_t n=0;
	outer: foreach(k,ref x;list){
		if(x.flip) foreach_reverse(j;n>12?n-12:0..n){
			auto y=&list[j];
			if(y.flip&&y.w==x.w&&qaSame(*y,x)&&!qaDecides(*y,x)){ y.flip^=x.flip; continue outer; }
			if(!qaCommute(*y,x)) break;
		}
		if(n!=k) list[n]=x;
		n++;
	}
	return list[0..n];
}
bool qaAny(const(ulong)[] a){ foreach(x;a) if(x) return true; return false; }
// The list is done.
void qaQueueOut(){
	import core.bitop : bsf;
	if(!qaQueued&&!qaEnds) return;
	qaPasses++;
	if(qaGoneSteps){ uint n=0; foreach(k;0..qaQueued) if(!qaQueue[k].gone){ if(n!=k) qaQueue[n]=qaQueue[k]; n++; } qaQueued=n; }
	auto list=qaQueue[0..qaQueued];
	foreach(k,x;qaReads) for(ulong left=x;left;left&=left-1) qaReadBy[k*64+bsf(left)]=0;
	foreach(k,x;qaWrites) for(ulong left=x;left;left&=left-1){ immutable at=k*64+bsf(left); qaDefs[at].state=0; qaCounts[at]=0; qaLast[at]=0; }
	if(qaLoses) list=qaNeeded(list);
	if(!qaDirect&&(qN>=64||qChecking)) qaChanges(list); // (for few rows it does not pay)
	if(qChecking){ qaStays0.length=qaWords.length; qaStays0[]=0; }
	if(qaEnds){
		// (What was 0 in all rows, and is 0 at the end, is as it was. If the list does not change it at all, it need not be looked at.)
		foreach(k;0..qaWords.length) if(auto all=qaMust[k]|qaMay[k]|qaLose[k]){
			immutable zero=all&qaFixed[k]&~(qaFirst(k)^qaNot[k]), idle=zero&~qaWrites[k];
			qaMust[k]&=~idle; qaMay[k]&=~idle; qaLose[k]&=~idle;
			qaWrites[k]&=~zero;
			if(qChecking) qaStays0[k]=zero;
			if(!qaWrites[k]&&!(qaLose[k]&~zero)) qaLose[k]=0; // (nothing of the word is written)
		}
		qaEnds=qaAny(qaMust)||qaAny(qaMay)||qaAny(qaLose);
	}
	immutable writes=qaAny(qaWrites);
	bool restores=false; // it does something to qubits, and undoes it
	if(!writes) foreach(ref x;list) if(x.flip||x.wide !is null){ restores=true; break; }
	foreach(k,x;qaWrites) qaFixed[k]&=~x;
	static ulong[] kept;
	if(kept.length<qaWrites.length) kept=new ulong[2*qaWrites.length];
	auto written=kept[0..qaWrites.length]; // (what the list changes for good)
	written[]=qaWrites[];
	qaWritten=written;
	qaReads[]=0; qaWrites[]=0;
	immutable checks=qaChecks||qaEnds&&(qaAny(qaMust)||qaAny(qaMay));
	immutable ends=qaEnds;
	qaQueued=0; qaCondsUsed=0; qaChecks=0; qaLoses=false; qaGoneSteps=qaFactorsIn=0;
	scope(exit){
		if(ends){ qaMust[]=0; qaMay[]=0; qaLose[]=0; qaEnds=false; }
		if(qaDone !is null) qaDone();
	}
	if(!list.length&&!ends) return;
	bool full=!checks&&!ends&&(qaDirect||qaFullNow());
	if(full&&restores){
		// It changes nothing but factors, though it needs the qubits for that: it can wait with the gates of a full state.
		auto h=new QaHeld;
		h.list=list.dup;
		uint n=0;
		foreach(ref x;list) n+=x.n;
		h.conds=new QaCond[n];
		n=0;
		foreach(ref x;h.list){ h.conds[n..n+x.n]=qaConds[x.first..x.first+x.n]; x.first=n; n+=x.n; }
		h.words=qaWordsOf(h.list,h.conds);
		h.cols=qaWords.dup; h.fill=qaFill.dup;
		h.turned=qaTurnedList(h.list,h.conds,h.words,qN,0,true);
		if(qChecking) h.stays0=qaStays0.dup;
		if(qOweRows(&h.rows)) return;
		full=false;
	}
	// What changes qubits for good moves the rows of a full state, as a rule (see `qMoved`). (A few times `X` wait as gates do.)
	if(writes&&!qaDirect&&qMayWait()){
		uint flips=0;
		bool wide=ends||checks;
		foreach(ref x;list){ if(x.flip) flips++; if(x.wide !is null||x.flip&&asksItself(x)) wide=true; }
		if(wide||flips>=qaMovesFrom){
			auto h=new QaHeld;
			Col[] cols;
			bool there=true;
			ulong which=0;
			foreach(k;0..qaWords.length) if(written[k]||ends&&qaLose[k]){
				if(!qaWords[k].isLive){ there=false; break; }
				cols~=qaWords[k]; h.changed~=cast(uint)k;
				which=qaMix(which^written[k]^k);
			}
			if(there&&(!qaMisses[which&63]||qaMisses[which&63]==qWentWell)){
				h.list=list; h.conds=qaConds; h.words=qaWordsOf(list,qaConds); h.cols=qaWords; h.fill=qaFill;
				h.turned=qaTurnedList(list,qaConds,h.words,qN,h.changed.length);
				if(qChecking) h.stays0=qaStays0;
			}
			if(there&&qMoved(qaMisses[which&63],&h.rows,cols)) return;
			full=full&&qaFullNow();
		}
	}
	// (For gates one by one: nothing but `X` and factors, each under conditions on other qubits.)
	if(full) foreach(ref x;list) if(x.wide !is null||x.flip&&asksItself(x)){ full=false; break; }
	if(full&&writes&&!qaDirect){ foreach(ref x;list) for(ulong left=x.flip;left;left&=left-1) if(!qaInFull(x.w*64+bsf(left))){ full=false; break; } }
	if(full){
		for(size_t i=0;i<list.length;i++){
			auto x=list[i];
			QIf[8] room;
			auto when=x.n<=8?room[0..x.n]:new QIf[x.n];
			if(x.flip) qaReal(x.w);
			foreach(ref c;qaConds[x.first..x.first+x.n]) qaReal(c.w);
			foreach(k;0..x.n) when[k]=QIf(qaWords[qaConds[x.first+k].w],qaConds[x.first+k].mask,qaConds[x.first+k].value);
			// (`X` and a factor under the same conditions are one matrix.)
			bool same=false;
			if(i+1<list.length){
				auto y=&list[i+1];
				if((x.flip==0)!=(y.flip==0)&&!((x.flip|y.flip)&((x.flip|y.flip)-1))&&qaSame(x,*y)&&!qaDecides(x,*y)&&!qaDecides(*y,x)) same=true;
			}
			if(same){
				auto y=&list[++i];
				if(y.flip){ x.flip=y.flip; x.w=y.w; }else{ x.re=y.re; x.im=y.im; }
				immutable double[8] m=[0.0,0, x.re,x.im, x.re,x.im, 0,0];
				qGateIf(qaWords[x.w],bsf(x.flip),x.flip,false,m,when);
			}else if(x.flip) for(ulong left=x.flip;left;left&=left-1) qGateIf(qaWords[x.w],bsf(left),left&-left,false,qX,when);
			else{
				// (A factor on one of the bits that are asked for, under the others.)
				immutable one=when[0].mask&-when[0].mask;
				immutable on=(when[0].value&one)!=0;
				auto c=when[0].c;
				when[0].mask^=one; when[0].value&=~one;
				immutable double[8] m=on?[1.0,0, 0,0, 0,0, x.re,x.im]:[x.re,x.im, 0,0, 0,0, 1.0,0];
				qGateIf(c,bsf(one),one,false,m,when[0].mask?when:when[1..$]);
			}
		}
		return;
	}
	qProfile("gates without pairing");
	qNarrowNow();
	uint[] changed;
	foreach(k;0..qaWords.length) if(written[k]||ends&&qaLose[k]) changed~=cast(uint)k;
	auto words=qaWordsOf(list,qaConds);
	if(qN>=64&&!qaTurnedPays(list,words.used.length+changed.length,qN)) list=qaTogether(list);
	if(checks) qPlain();
	// (Those without a column get one if they are changed for good.)
	foreach(k;changed) if(qaWords[k].isLive) qNeed(qaWords[k],null); else qaReal(k);
	if(!changed.length){ qReal(); qWrites=false; }
	immutable n=qN;
	qCount(n,n);
	ubyte[] marks;
	if(checks){ import core.atomic : atomicStore; marks=new ubyte[n]; atomicStore(qaBadAt,uint.max); }
	auto turned=qaTurnedList(list,qaConds,words,n,changed.length);
	immutable most=turned?turned.most:words.most;
	qChunks(n,(lo,hi){ for(size_t x=lo;x<hi;x+=most) qaRowsOf(list,turned,words,changed,x,x+most<hi?most:hi-x,checks?marks.ptr+x:null); });
	qProfile(null);
	if(checks) qaRowsGo(marks);
}
// The words that a list asks for or changes, and those at the end of it: they are what is taken from the rows, so many rows
// at a time that all of them are at hand in the processor's first cache.
struct QaWords{ uint[] used, place; size_t most; } // (`place`: of a word, which of those it is)
QaWords qaWordsOf(const(QaWait)[] list,const(QaCond)[] conds){
	auto uses=new bool[qaWords.length];
	foreach(ref x;list){
		foreach(ref c;conds[x.first..x.first+x.n]) uses[c.w]=true;
		if(x.flip) uses[x.w]=true;
		if(x.wide !is null){ foreach(ref y;x.wide.reads) uses[y.w]=true; foreach(ref y;x.wide.writes) uses[y.w]=true; }
	}
	if(qaEnds) foreach(k,ref x;uses) if(qaMust[k]|qaMay[k]|qaLose[k]) x=true;
	QaWords r;
	r.place=new uint[uses.length];
	foreach(k,x;uses) if(x){ r.place[k]=cast(uint)r.used.length; r.used~=cast(uint)k; }
	r.most=qMost;
	while(r.most>64&&r.most*r.used.length>4096) r.most/=2;
	return r;
}
// Where they are, for some rows, in a thread.
struct QaRoom{
	ulong* p; const(uint)[] place; size_t most;
	pragma(inline,true) ulong* opIndex(size_t w)const{ return cast(ulong*)p+place[w]*most; }
}
QaRoom qaRoomFor(ref QaWords words){
	static ulong* room; static size_t have; // (of the thread)
	immutable n=words.used.length*words.most;
	if(have<n){
		import core.stdc.stdlib : malloc, free;
		static void* block;
		free(block);
		block=malloc(2*n*8+64);
		room=cast(ulong*)((cast(size_t)block+63)&~size_t(63)); have=2*n;
	}
	return QaRoom(room,words.place,words.most);
}
// A list that waits in a full state.
__gshared uint qaMovesFrom=64; // so many `X` under conditions, at least, if there is nothing else that gates cannot do
__gshared ubyte[64] qaMisses;
final class QaHeld{
	QaWait[] list; QaCond[] conds; QaWords words; QaTurned turned;
	Col[] cols; ulong[] fill; // (of the words, as they are now: where a program of Silq makes gates wait, a word can have another column by the time that this is done)
	uint[] changed; // the words that it changes for good, where it does not wait but moves the rows (and no row is to go at the end of it)
	const(ulong)[] stays0; // (see `qaCheckKept`)
	void check(uint k,size_t x,const(ulong)* now,size_t n){
		align(64) ulong[qMost] was=void;
		qTakeWord(cast(long*)was.ptr,cols[k],x,n);
		if(changed.length){ qaCheckKept(k,was.ptr,now,n); return; }
		foreach(i;0..n) if((was[i]^now[i])&~stays0[k]) slqFail("SLQ_CHECK: a list that waits in a full state changes more than factors");
	}
	void rows(size_t lo,size_t hi){
		align(64) double[qMost] ra=void, ia=void;
		auto room=qaRoomFor(words);
		immutable most=turned?turned.most:words.most;
		ubyte[qMost] marked=void;
		auto marks=changed.length?marked.ptr:null;
		if(marks) marked[]=0;
		scope(success) if(marks){ ubyte any=0; foreach(m;marked) any|=m; if(any) qMovesHere.outside|=1; }
		for(size_t x=lo;x<hi;x+=most){
			immutable n=x+most<hi?most:hi-x;
			double* re=ra.ptr, im=ia.ptr;
			if(turned){
				align(64) ulong[qMost] t=void;
				auto planes=qaPlaneRoom(words.used.length);
				foreach(k;words.used){
					auto c=cols[k];
					if(!c.isLive){ turned.fill(planes,k,fill[k]); continue; }
					qTakeWord(cast(long*)t.ptr,c,x,n);
					turned.load(planes,k,t.ptr,1,n);
				}
				qTakeAmps(re,im,x,n);
				turned.run(planes,re,im,n,marks);
				qGiveAmps(re,im,x,n);
				foreach(k;words.used){
					bool back=false;
					foreach(j;changed) if(j==k) back=true;
					if(!back&&!qChecking||!cols[k].isLive) continue;
					turned.store(planes,k,t.ptr,1,n);
					if(back) qGiveBack(cast(long*)t.ptr,cols[k],x,n);
					if(qChecking) check(k,x,t.ptr,n);
				}
				continue;
			}
			foreach(k;words.used){ auto c=cols[k]; if(c.isLive) qTakeWord(cast(long*)room[k],c,x,n); else room[k][0..n]=fill[k]; }
			qTakeAmps(re,im,x,n);
			qaSteps(list,conds,room,re,im,n,marks);
			if(marks&&qaEnds) foreach(k;words.used) qaEndOf(k,room[k],n,marks);
			qGiveAmps(re,im,x,n);
			foreach(k;changed) qGiveBack(cast(long*)room[k],cols[k],x,n);
			if(qChecking) foreach(k;words.used) if(cols[k].isLive) check(k,x,room[k],n);
		}
	}
}
// A list, done to up to `qMost` rows, whose words and amplitudes are arrays, so that the processor takes several rows at once.
void qaSteps(QaWait[] list,const(QaCond)[] conds,ref const QaRoom words,double* re,double* im,size_t n,ubyte* marks=null){
	enum ulong sign=1UL<<63;
	align(64) ulong[qMost] on=void;
	foreach(ref x;list){
		auto c=x.n?&conds[x.first]:null;
		if(x.flip&&x.n&&x.n<=4){
			// (The word that changes first among those that are asked for: the compiler has to know that they are apart.)
			QaCond[4] d=void;
			d[0..x.n]=c[0..x.n];
			auto u=words[x.w];
			bool own=false;
			foreach(k;0..x.n) if(d[k].w==x.w){ immutable t=d[0]; d[0]=d[k]; d[k]=t; own=true; }
			static foreach(N;1..5) if(x.n==N){ if(own) qaFlipRows!(N,true)(u,x.flip,d.ptr,words,n); else qaFlipRows!(N,false)(u,x.flip,d.ptr,words,n); }
			continue;
		}
		if(x.n==1&&!x.flip&&!x.check&&x.wide is null&&x.im==0&&x.re==-1){
			auto t=words[c.w];
			immutable mask=c.mask, value=c.value;
			foreach(i;0..n){ immutable s=(t[i]&mask)==value?sign:0; *cast(ulong*)&re[i]^=s; *cast(ulong*)&im[i]^=s; }
			continue;
		}
		if(!x.n) on[0..n]=ulong.max;
		foreach(k;0..x.n){
			auto t=words[c[k].w]; immutable mask=c[k].mask, value=c[k].value;
			if(!k) foreach(i;0..n) on[i]=(t[i]&mask)==value?ulong.max:0;
			else foreach(i;0..n) on[i]&=(t[i]&mask)==value?ulong.max:0;
		}
		if(x.flip){ auto u=words[x.w]; immutable flip=x.flip; foreach(i;0..n) u[i]^=on[i]&flip; continue; }
		if(x.check){
			immutable mark=x.check;
			foreach(i;0..n) marks[i]|=on[i]?mark:0;
			if(x.where){ ulong any=0; foreach(i;0..n) any|=on[i]; if(any) qaBad(x.where,n,i=>on[i]!=0); }
			continue;
		}
		if(x.wide !is null){ x.wide.rows(words,n,on.ptr); continue; }
		immutable fr=x.re, fi=x.im;
		foreach(i;0..n){
			immutable a=re[i]*fr-im[i]*fi, b=re[i]*fi+im[i]*fr;
			re[i]=on[i]?a:re[i]; im[i]=on[i]?b:im[i];
		}
	}
}
// `X` where N words are what they have to be (`own`: the first of them is the one that changes).
pragma(inline,false) void qaFlipRows(int N,bool own)(ulong* u,ulong flip,const(QaCond)* c,ref const QaRoom words,size_t n){
	import std.conv : to;
	static foreach(k;0..N){
		static if(k||!own) mixin("const(ulong)* t"~k.to!string~"=words[c["~k.to!string~"].w];");
		mixin("immutable m"~k.to!string~"=c["~k.to!string~"].mask, v"~k.to!string~"=c["~k.to!string~"].value;");
	}
	static string all(){
		string r;
		foreach(k;0..N) r~=(k?"&":"")~"((t"~k.to!string~"[i]&m"~k.to!string~")==v"~k.to!string~")";
		return r;
	}
	static if(own) alias t0=u;
	foreach(i;0..n) u[i]^=mixin(all())?flip:0;
}
// (SLQ_CHECK=1: whether the list left as it was what it is said to leave so, see `qaChanges`.)
__gshared const(ulong)[] qaWritten; // what it changes, by words,
__gshared ulong[] qaStays0;         // and what it is said to make 0 at its end, as it was, so that it need not
// What is said of the qubits of a word at the end of a list.
void qaEndOf(uint k,ulong* t,size_t n,ubyte* marks){
	immutable must=qaMust[k], may=qaMay[k], lose=qaLose[k], no=qaNot[k];
	if(must) foreach(i;0..n) marks[i]|=(t[i]^no)&must?1:0;
	if(must&&qaEndWhere.length){
		import core.bitop : bsf;
		ulong any=0;
		foreach(i;0..n) any|=t[i]^no;
		for(any&=must;any;any&=any-1){ immutable b=bsf(any); qaBad(qaEndWhere[k*64+b],n,i=>((t[i]^no)>>b&1)!=0); }
	}
	if(may) foreach(i;0..n) marks[i]|=(t[i]^no)&may?2:0;
	if(lose) foreach(i;0..n) t[i]^=(t[i]^no)&lose;
}
void qaCheckKept(uint k,const(ulong)* was,const(ulong)* now,size_t n){
	immutable changes=qaWritten[k]|qaStays0[k]|(qaEnds?qaLose[k]:0);
	foreach(i;0..n) if((was[i]^now[i])&~changes) slqFail("SLQ_CHECK: a list changes a qubit that it is said to leave as it was");
}
void qaRowsOf(QaWait[] list,QaTurned turned,ref QaWords plan,const(uint)[] changed,size_t lo,size_t n,ubyte* marks){
	align(64) double[qMost] re=void, im=void;
	immutable st=qStride;
	auto base=qBuf+lo*st, amps=base+qSlots;
	qaRowsAt=lo;
	bool factors=false;
	foreach(ref x;list) if(!x.flip&&!x.check&&x.wide is null){ factors=true; break; }
	if(turned){
		auto planes=qaPlaneRoom(plan.used.length);
		foreach(k;plan.used) if(qaWords[k].isLive) turned.load(planes,k,cast(ulong*)base+qaWords[k].slot,st,n); else turned.fill(planes,k,qaFill[k]);
		if(factors) foreach(i;0..n){ auto a=cast(const(Amp)*)(amps+i*st); re[i]=a.re; im[i]=a.im; }
		turned.run(planes,re.ptr,im.ptr,n,marks);
		if(qChecking) foreach(k;plan.used) if(qaWords[k].isLive){
			align(64) ulong[qMost] was=void, now=void;
			auto p=cast(ulong*)base+qaWords[k].slot;
			foreach(i;0..n) was[i]=p[i*st];
			turned.store(planes,k,now.ptr,1,n);
			qaCheckKept(k,was.ptr,now.ptr,n);
			turned.load(planes,k,now.ptr,1,n);
		}
		foreach(k;changed) turned.store(planes,k,cast(ulong*)base+qaWords[k].slot,st,n);
		if(factors) foreach(i;0..n){ auto a=cast(Amp*)(amps+i*st); a.re=re[i]; a.im=im[i]; }
		return;
	}
	auto words=qaRoomFor(plan);
	foreach(k;plan.used){
		auto t=words[k];
		if(!qaWords[k].isLive){ t[0..n]=qaFill[k]; continue; }
		auto p=base+qaWords[k].slot;
		foreach(i;0..n) t[i]=p[i*st];
	}
	if(factors) foreach(i;0..n){ auto a=cast(const(Amp)*)(amps+i*st); re[i]=a.re; im[i]=a.im; }
	qaSteps(list,qaConds,words,re.ptr,im.ptr,n,marks);
	if(qaEnds) foreach(k;plan.used) qaEndOf(k,words[k],n,marks);
	if(qChecking) foreach(k;plan.used) if(qaWords[k].isLive){
		align(64) ulong[qMost] was=void;
		auto p=cast(ulong*)base+qaWords[k].slot;
		foreach(i;0..n) was[i]=p[i*st];
		qaCheckKept(k,was.ptr,words[k],n);
	}
	foreach(k;changed){ auto p=base+qaWords[k].slot; auto t=words[k]; foreach(i;0..n) p[i*st]=t[i]; }
	if(factors) foreach(i;0..n){ auto a=cast(Amp*)(amps+i*st); a.re=re[i]; a.im=im[i]; }
}
// ---- Rows turned around ----
// A list of many steps is done to the qubits, not to the words, of 512 rows at a time, or of 64: for each qubit there is a
// plane, a bit for each row. So `X` under conditions is a few operations for all of these rows, and a sum a few for each of
// its bits. That is worth turning the words around, 64 rows by 64 bits at a time, and those that change back again.
version(LDC) alias QaPlane=__vector(ulong[8]);
else struct QaPlane{
	ulong[8] array;
	this(ulong x){ array[]=x; }
	QaPlane opUnary(string op:"~")()const{ QaPlane r; foreach(i;0..8) r.array[i]=~array[i]; return r; }
	QaPlane opBinary(string op)(const QaPlane b)const{ QaPlane r; foreach(i;0..8) mixin("r.array[i]=array[i]"~op~"b.array[i];"); return r; }
	QaPlane opBinary(string op)(int k)const if(op=="<<"||op==">>"){ QaPlane r; foreach(i;0..8) mixin("r.array[i]=array[i]"~op~"k;"); return r; }
	ref QaPlane opOpAssign(string op)(const QaPlane b){ this=opBinary!op(b); return this; }
}
struct QaPlaneStep{
	ubyte kind;    // 0: `X`, 1: a sign, 2: a factor, 3: a check, 4: something else
	ubyte mark;
	uint where;    // of a check, see `QaWait`
	uint to;       // the plane that changes
	uint first, n; // the conditions: planes, twice their number, plus 1 where they have to be 0
	double re, im;
	QaWide wide;
}
QaPlane* qaPlaneRoom(size_t words){
	static void* block; static QaPlane* room; static size_t have; // (of the thread)
	if(have<words){
		import core.stdc.stdlib : malloc, free;
		free(block);
		block=malloc(2*words*64*64+64);
		room=cast(QaPlane*)((cast(size_t)block+63)&~size_t(63)); have=2*words;
	}
	return room;
}
// Whether that is less work, by what each took when it was measured, in cycles for up to 512 rows (`words`: as many are turned).
bool qaTurnedPays(const(QaWait)[] list,size_t words,size_t rows){
	size_t wide=0;
	foreach(ref x;list) if(x.wide !is null) wide++;
	immutable n=rows<qMost?rows:qMost, few=n<=64;
	return words*(few?500:900)+list.length*(few?6:10)+wide*(few?200:600)<list.length*(40+2*n)+wide*(100+50*n);
}
QaTurned qaTurnedList(QaWait[] list,const(QaCond)[] conds,ref QaWords words,size_t rows,size_t changed,bool waits=false){
	return qaTurnedPays(list,words.used.length+changed,rows)?new QaTurned(list,conds,words,rows,waits):null;
}
final class QaTurned{
	QaPlaneStep[] steps;
	uint[] conds;
	const(uint)[] used, place;
	size_t most;
	bool few; // 64 rows at a time
	bool waits; // it is not done at once
	this(QaWait[] list,const(QaCond)[] c,ref QaWords words,size_t rows,bool waits){
		import core.bitop : bsf;
		used=words.used; place=words.place;
		this.waits=waits;
		few=rows<=64;
		most=few?64:512;
		size_t n=0;
		foreach(ref x;list) foreach(ref y;c[x.first..x.first+x.n]){ import core.bitop : popcnt; n+=popcnt(y.mask); }
		size_t flips=0;
		foreach(ref x;list) if(x.flip&(x.flip-1)){ import core.bitop : popcnt; flips+=popcnt(x.flip)-1; }
		if(waits){ conds=new uint[n]; steps=new QaPlaneStep[list.length+flips]; }
		else{
			// (In arrays for all: these lists are done one after the other.)
			__gshared uint[] condsRoom; __gshared QaPlaneStep[] stepsRoom;
			if(condsRoom.length<n) condsRoom=new uint[2*n];
			if(stepsRoom.length<list.length+flips) stepsRoom=new QaPlaneStep[2*(list.length+flips)];
			conds=condsRoom[0..n];
			steps=stepsRoom[0..list.length+flips];
		}
		uint k=0;
		size_t m=0;
		foreach(ref x;list){
			auto s=&steps[m++];
			*s=QaPlaneStep.init;
			s.first=k;
			foreach(ref y;c[x.first..x.first+x.n]) for(ulong left=y.mask;left;left&=left-1) conds[k++]=2*(place[y.w]*64+bsf(left))+((y.value&left&-left)==0);
			s.n=k-s.first;
			if(x.flip){
				s.kind=0; s.to=place[x.w]*64+bsf(x.flip);
				// (More than one qubit under the same conditions.)
				for(ulong left=x.flip&(x.flip-1);left;left&=left-1){
					auto t=&steps[m++];
					*t=*s; t.to=place[x.w]*64+bsf(left);
				}
			}else if(x.wide !is null){ s.kind=4; s.wide=x.wide; x.wide.turned(place); }
			else if(x.check){ s.kind=3; s.mark=x.check; s.where=x.where; }
			else{ s.kind=x.re==-1&&x.im==0?1:2; s.re=x.re; s.im=x.im; }
		}
	}
	// The words of `n` rows, `st` apart, into the planes of word k; and back.
	void load(QaPlane* planes,size_t k,const(ulong)* from,size_t st,size_t n){
		if(few){
			auto v=cast(ulong*)planes+place[k]*64;
			foreach(i;0..n) v[i]=from[i*st];
			v[n..64]=0;
			qaTurn(v);
			return;
		}
		auto v=cast(ulong*)(planes+place[k]*64);
		if(n==512) foreach(i;0..64) foreach(g;0..8) v[8*i+g]=from[(64*g+i)*st];
		else foreach(g;0..8) foreach(i;0..64){ immutable j=64*g+i; v[8*i+g]=j<n?from[j*st]:0; }
		qaTurn(cast(QaPlane*)v);
	}
	void store(QaPlane* planes,size_t k,ulong* to,size_t st,size_t n){
		if(few){
			auto v=cast(ulong*)planes+place[k]*64;
			qaTurn(v);
			foreach(i;0..n) to[i*st]=v[i];
			return;
		}
		auto v=planes+place[k]*64;
		qaTurn(v);
		auto w=cast(ulong*)v;
		if(n==512) foreach(i;0..64) foreach(g;0..8) to[(64*g+i)*st]=w[8*i+g];
		else foreach(j;0..n) to[j*st]=w[8*(j&63)+(j>>6)];
	}
	void fill(QaPlane* planes,size_t k,ulong x){
		if(few){ auto v=cast(ulong*)planes+place[k]*64; foreach(b;0..64) v[b]=-(x>>b&1); }
		else{ auto v=cast(ulong*)(planes+place[k]*64); foreach(b;0..64) v[8*b..8*b+8]=-(x>>b&1); }
	}
	void run(QaPlane* planes,double* re,double* im,size_t n,ubyte* marks){
		if(few) qaPlanesDo!ulong(this,cast(ulong*)planes,re,im,n,marks); else qaPlanesDo!QaPlane(this,planes,re,im,n,marks);
	}
}
// 64 numbers of 64 bits (of each of 8 groups): bit b of number i is bit i of number b, then.
void qaTurn(P)(P* v){
	ulong m=0xffff_ffff;
	for(uint j=32;j;j>>=1,m^=m<<j) for(uint k=0;k<64;k=((k|j)+1)&~j){
		immutable P t=((v[k]>>j)^v[k|j])&P(m);
		v[k|j]=v[k|j]^t; v[k]=v[k]^(t<<j);
	}
}
void qaPlanesDo(P)(QaTurned q,P* p,double* re,double* im,size_t n,ubyte* marks){
	enum size_t groups=P.sizeof/8;
	immutable P[2] turn=[P(0UL),P(ulong.max)];
	auto conds=q.conds.ptr;
	P signs=P(0UL), bad=P(0UL), gone=P(0UL);
	bool signed=false;
	void bads(P on,uint where){ // a check: the rows that do not pass it are those where `on` is 1
		auto w=cast(const(ulong)*)&on;
		ulong any=0;
		foreach(g;0..groups) any|=w[g];
		if(any) qaBad(where,n,i=>(w[i>>6]>>(i&63)&1)!=0);
	}
	foreach(ref x;q.steps){
		auto c=conds+x.first;
		pragma(inline,true) P asks(size_t k){ immutable u=c[k]; return p[u>>1]^turn[u&1]; }
		P on=void;
		switch(x.n){
			case 0: on=turn[1]; break;
			case 1: on=asks(0); break;
			case 2: on=asks(0)&asks(1); break;
			case 3: on=asks(0)&asks(1)&asks(2); break;
			default: on=asks(0)&asks(1)&asks(2); foreach(k;3..x.n) on=on&asks(k); break;
		}
		switch(x.kind){
			case 0: p[x.to]=p[x.to]^on; break;
			case 1: signs=signs^on; signed=true; break;
			case 3: if(x.mark==1){ bad=bad|on; if(x.where) bads(on,x.where); }else gone=gone|on; break;
			case 4: x.wide.planes(p,on); break;
			default:
				immutable fr=x.re, fi=x.im;
				auto bits=cast(const(ulong)*)&on;
				foreach(g;0..groups){
					immutable w=bits[g];
					immutable lo=64*g, hi=n<lo+64?n:lo+64;
					if(w) foreach(i;lo..hi){
						immutable yes=(w>>(i&63)&1)!=0;
						immutable a=re[i]*fr-im[i]*fi, b=re[i]*fi+im[i]*fr;
						re[i]=yes?a:re[i]; im[i]=yes?b:im[i];
					}
				}
				break;
		}
	}
	if(signed){
		auto bits=cast(const(ulong)*)&signs;
		foreach(g;0..groups){
			immutable w=bits[g];
			immutable lo=64*g, hi=n<lo+64?n:lo+64;
			if(w) foreach(i;lo..hi){ immutable s=(w>>(i&63))<<63; *cast(ulong*)&re[i]^=s; *cast(ulong*)&im[i]^=s; }
		}
	}
	if(q.waits||!qaEnds&&!marks) return; // (the end that is there while a list that waited is done is that of another)
	import core.bitop : bsf;
	if(qaEnds) foreach(k;q.used){
		immutable must=qaMust[k], may=qaMay[k], lose=qaLose[k], no=qaNot[k];
		auto v=p+q.place[k]*64;
		for(ulong left=must;left;left&=left-1){
			immutable b=bsf(left);
			immutable P on=v[b]^turn[no>>b&1];
			bad=bad|on;
			if(qaEndWhere.length) bads(on,qaEndWhere[k*64+b]);
		}
		for(ulong left=may;left;left&=left-1){ immutable b=bsf(left); gone=gone|(v[b]^turn[no>>b&1]); }
		for(ulong left=lose;left;left&=left-1){ immutable b=bsf(left); v[b]=turn[no>>b&1]; }
	}
	if(!marks) return;
	auto x=cast(const(ulong)*)&bad, y=cast(const(ulong)*)&gone;
	foreach(g;0..groups) if(x[g]|y[g]) foreach(i;64*g..n<64*g+64?n:64*g+64) marks[i]|=cast(ubyte)((x[g]>>(i&63)&1)|(y[g]>>(i&63)&1)<<1);
}
// Everything that waits here is done.
void qaSettle(){
	if(qaLateLeft) qaAllLate();
	foreach(at;0..qaQubits) if(qaHas[at]==2) qaPendOut(at);
	foreach(at;0..qaQubits) if(qaHas[at]) qaPendOut(at);
	qaQueueOut();
}
// Whether a qubit is the same in all rows, with nothing that waits for it but factors, and what it is.
bool qaKnows(uint at,ref bool v){
	immutable w=at>>6, one=1UL<<(at&63);
	if(qaHas[at]==2||!(qaFixed[w]&~qaWrites[w]&one)) return false;
	v=((qaFirst(w)^qaNot[w])&one)!=0;
	return true;
}
// A gate is done now, without the conditions on qubits that are known.
void qaDo(uint at,ref const QaM m,const(uint)[] c){
	if(qaStateless) return;
	if(!c.length){ qaOne(at,m); return; }
	if(qaDirect){ qaUnder(m,at,c); return; }
	if(qaBases){
		if(qaLookAtBases()) qaTurnBases();
		qaUsed[at]=qaPasses;
		foreach(u;c) qaUsed[u&~qaZero]=qaPasses;
	}
	uint[16] room=void;
	auto rest=c.length<=16?room[0..c.length]:new uint[c.length];
	size_t n=0;
	bool v;
	foreach(u;c) if(!qaKnows(u&~qaZero,v)) rest[n++]=u; else if(v==((u&qaZero)!=0)) return;
	if(n&&qaDiag(m)&&qaKnows(at,v)){
		// (A factor where the others are what they have to be: one of them gets it.)
		immutable d=v?Amp(m[6],m[7]):Amp(m[0],m[1]);
		if(d.re==1&&d.im==0) return;
		immutable u=rest[--n];
		immutable QaM f=u&qaZero?[d.re,d.im, 0,0, 0,0, 1,0]:[1,0, 0,0, 0,0, d.re,d.im];
		if(n) qaUnder(f,u&~qaZero,rest[0..n]); else qaOne(u&~qaZero,f);
		return;
	}
	if(n) qaUnder(m,at,rest[0..n]); else qaOne(at,m);
}

// ---- In which basis a qubit is ----
// The rows say of a qubit that it is 0 or 1. But it can be in a superposition each time, and always in the same one or the one across
// it, as after an `h` that nothing has undone yet: that makes two rows of each, and n such qubits 2ⁿ. Since a matrix can wait
// for a qubit, the rows can also have it in the basis where it is 0 or 1, while the way back waits. So when there are four
// times as many rows as there were, a few of them say, with those that differ from them in one qubit, whether it is like that.
// To turn a qubit and to turn it back when something asks for it takes two passes. So only those are turned that nothing has asked
// for in the last passes, which is most likely to go on, and those for which what waits is what turns them.
__gshared bool qaBases;       // whether that is looked at, and
__gshared bool qaEveryTime;   // for tests: whenever there are eight rows, and for all qubits
__gshared size_t qaFewest;    // rows, since the last time
__gshared uint qaPasses;      // over the rows
__gshared uint qaLooked;      // how many there had been the last time, and
__gshared uint qaPause;       // after how many the next time can be
__gshared uint qaMissed;      // how often nothing came of it, one time after the other
// Where a state gets larger and smaller again by itself, round after round, to turn qubits each time costs more than it saves. So if
// it is soon as large again as it was when some were turned, it may get four times as large the next time. If it does not, that is
// so from then on. If it does, it is one that would go on to get larger, and the next such trial is after twice as many turns.
__gshared size_t qaFine;      // so many rows are let be
__gshared size_t qaTurnedRows; // how many there were the last time that some were turned
__gshared uint qaTrial, qaTrials; // after how many turns the next trial is, and the one after that
__gshared uint[] qaUsed;      // how many there had been when something asked for a qubit last
pragma(inline,true) bool qaLookAtBases(){
	if(qaEveryTime) return qN>=8;
	if(qN<qaFewest){ qaFewest=qN; return false; }
	if(qN<256||qN<=qaFine||qN>>2*(1+qaMissed)<qaFewest||qaPasses-qaLooked<qaPause) return false;
	if(qaTrial||qN>=4*qaTurnedRows||qaPasses-qaLooked>=32) return true;
	qaFine=4*qaTurnedRows;
	return false;
}
// Whether a pair is along such a direction (1) or across it (0), or neither (-1).
int qaSide(ref const Amp[2] along,Amp x0,Amp x1){
	immutable norm=qNorm(x0)+qNorm(x1);
	Amp r=Amp(0,0);
	foreach(k;0..2){ immutable a=qTimes(Amp(along[k].re,-along[k].im),k?x1:x0); r.re+=a.re; r.im+=a.im; }
	immutable a=qNorm(r)/norm;
	return a>1-1e-9?1:a<1e-9?0:-1;
}
// Whether a full state of which there are only the amplitudes has a qubit for which that is so in all of a few pairs.
bool qaAlongSome(){
	import core.bitop : bsr;
	import std.math : sqrt;
	enum samples=12;
	immutable n=qN, bits=bsr(n);
	if(n<256) return true;
	foreach(k;0..bits) if(qFullFlip[k]&(qFullFlip[k]-1)) return true; // (it is several qubits that change together: the rows have to say what is there)
	Amp amplitude(size_t i){ auto p=qAmpsAt(qBuf,i); return Amp(p[0],p[qImApart]); }
	each: foreach(k;0..bits){
		Amp[2] along;
		foreach(j;0..samples){
			immutable i=n/samples*j+n/samples/2, one=size_t(1)<<k;
			immutable x0=amplitude(i&~one), x1=amplitude(i|one), norm=qNorm(x0)+qNorm(x1);
			if(!(norm>0)) return true;
			if(!j){ immutable f=1/sqrt(norm); along=[Amp(x0.re*f,x0.im*f),Amp(x1.re*f,x1.im*f)]; }
			if(qaSide(along,x0,x1)<0) continue each;
		}
		return true;
	}
	return false;
}
void qaTurnBases(){
	import core.bitop : bsf;
	import std.math : sqrt, atan2, rint, abs, PI;
	scope(exit){ qaFewest=qN; qaLooked=qaPasses; }
	// (If nothing comes of it: what waits has to be done for it, and a state that has got large without it may well do so again.)
	qaPause=qaPause<32?2*qaPause:32;
	if(qaMissed<4) qaMissed++;
	qaQueueOut();
	// (Most full states have none, and then it does not take the rows; nor what waits, if there is none before that.)
	if((qOwed||qDense)&&!qHoles&&!qaEveryTime){
		if(qDense&&qOwed&&!qaAlongSome()) return;
		if(qOwed) qPay(true);
		if(qDense&&!qOwed&&!qHoles&&!qaAlongSome()) return;
	}
	if(qOwed||qDense) qPay();
	qNarrowNow();
	qReal();
	immutable rows=qN;
	enum most=64;
	immutable samples=rows<12?rows:12;
	if(rows<(qaEveryTime?8:256)) return;
	// Which bits are not the same in all rows.
	size_t live=0;
	auto which=new size_t[qaWords.length], vary=new ulong[qaWords.length];
	auto times=new ulong[2][qaWords.length]; // (of each half of a word: of the highest bits not much would be left)
	auto v=new View[qaWords.length];
	ulong s=0x9e3779b97f4a7c15;
	foreach(w,c;qaWords) if(c.isLive){
		foreach(ref x;times[live]){ s=(s^s>>29)*0xbf58476d1ce4e5b9+0x94d049bb133111eb; x=s|1; }
		v[live]=c.v; which[live++]=w;
	}
	// (Where the rows are in order, one is found by halves, and of a large state nothing else is looked at.)
	auto key=new size_t[qKey.length];
	bool ordered=!qDirty[0]&&!qDirty[1];
	foreach(k,c;qKey){ key[k]=c.slot; if(c.slot==size_t.max) ordered=false; }
	size_t bits=0;
	if(ordered&&rows>=1<<14) foreach(k;0..live) vary[k]=~qaFixed[which[k]];
	else{
		auto parts=new ulong[live*((rows+qBlock-1)/qBlock)];
		qBlocks(rows,(b,lo,hi){ foreach(k;0..live){ immutable x=v[k][0]; ulong y=0; foreach(i;lo..hi) y|=cast(ulong)(v[k][i]^x); parts[b*live+k]=y; } });
		foreach(k,x;parts) vary[k%live]|=x;
		foreach(k;0..live) qaFixed[which[k]]=~vary[k];
	}
	foreach(k;0..live) for(ulong left=vary[k];left;left&=left-1) bits++;
	if(!bits) return;
	static struct Bit{ size_t k; ulong one; Amp[2] along; uint at; QaM m, back; }
	auto all=new Bit[bits];
	size_t n=0;
	foreach(k;0..live) for(ulong left=vary[k];left;left&=left-1) all[n++]=Bit(k,left&-left);
	// Where they are not, a row has a number that is a sum over its words, so that of another one that is the same but for some
	// bits is known, and all rows are gone over for those with some of these numbers.
	ulong of(size_t i){ ulong r=0; foreach(k;0..live){ immutable x=cast(ulong)v[k][i]; r+=(x&uint.max)*times[k][0]+(x>>32)*times[k][1]; } return r; }
	static struct Looked{ ulong number; size_t row; bool there; }
	Looked[] table;
	size_t place(ulong x){ return cast(size_t)((x*0x9e3779b97f4a7c15>>32)&table.length-1); }
	void begin(size_t numbers){ if(ordered) return; size_t size=1024; while(size<3*numbers) size*=2; table=new Looked[size]; }
	void add(lazy ulong number){
		if(ordered) return;
		immutable y=number;
		auto p=place(y);
		while(table[p].there&&table[p].number!=y) p=(p+1)&table.length-1;
		if(!table[p].there) table[p]=Looked(y,size_t.max,true);
	}
	void look(){
		if(!ordered) qChunks(rows,(lo,hi){
			foreach(i;lo..hi){
				immutable x=of(i);
				for(auto p=place(x);table[p].there;p=(p+1)&table.length-1) if(table[p].number==x){ table[p].row=i; break; }
			}
		});
	}
	Amp amplitude(size_t i){ return qTimes(qA[i],qScale[i>=qN0?1:0]); }
	size_t[12] own; ulong[12] number;
	bool set(size_t j,ref const Bit b){ return (cast(ulong)v[b.k][own[j]]&b.one)!=0; }
	ulong other(size_t j,ref const Bit b){ immutable d=b.one>>32?(b.one>>32)*times[b.k][1]:b.one*times[b.k][0]; return set(j,b)?0-d:d; }
	// The row that is the same as one of these but for one bit, or two.
	auto like=new long[qSlots];
	size_t rowOf(size_t j,ref const Bit a,const(Bit)* b=null){
		if(!ordered){
			immutable y=number[j]+other(j,a)+(b?other(j,*b):0);
			auto p=place(y);
			while(table[p].number!=y||!table[p].there) p=(p+1)&table.length-1;
			return table[p].row;
		}
		immutable st=qStride;
		like[]=(qBuf+own[j]*st)[0..qSlots];
		like[qaWords[which[a.k]].slot]^=a.one;
		if(b) like[qaWords[which[b.k]].slot]^=b.one;
		foreach(run;0..2){
			size_t lo=run?qN0:0, hi=run?qN:qN0;
			immutable end=hi;
			while(lo<hi){ immutable mid=(lo+hi)/2; if(qCmp(qBuf+mid*st,like.ptr,key)<0) lo=mid+1; else hi=mid; }
			if(lo==end||qCmp(qBuf+lo*st,like.ptr,key)!=0) continue;
			bool same=true;
			foreach(k;0..live) if(v[k][lo]!=like[qaWords[which[k]].slot]) same=false;
			if(same) return lo;
		}
		return size_t.max;
	}
	alias side=qaSide;
	begin(samples*bits);
	foreach(j;0..samples){
		own[j]=rows/samples*j+rows/samples/2;
		if(!ordered) number[j]=of(own[j]);
		foreach(ref b;all) add(number[j]+other(j,b));
	}
	look();
	n=0;
	auto sides=new int[12][most];
	each: foreach(ref b;all){
		int[12] is_;
		foreach(j;0..samples){
			immutable row=rowOf(j,b);
			if(row==size_t.max) continue each; // (there is no such row: it is 0 or 1 there)
			immutable here=amplitude(own[j]), there=amplitude(row), x0=set(j,b)?there:here, x1=set(j,b)?here:there;
			if(!j){ immutable f=1/sqrt(qNorm(x0)+qNorm(x1)); b.along=[Amp(x0.re*f,x0.im*f),Amp(x1.re*f,x1.im*f)]; }
			is_[j]=side(b.along,x0,x1);
			if(is_[j]<0) continue each;
		}
		if(qNorm(b.along[0])<1e-12||qNorm(b.along[1])<1e-12) continue;
		b.at=cast(uint)(which[b.k]*64+bsf(b.one));
		// The matrix that makes 0 of that direction, and 1 of the one across it.
		double p=sqrt(qNorm(b.along[0])), q=sqrt(qNorm(b.along[1]));
		if(abs(p-q)<1e-9) p=q=0.70710678118654752440;
		immutable f=qTimes(b.along[1],Amp(b.along[0].re,-b.along[0].im));
		double angle=atan2(f.im,f.re)/(PI/8);
		if(abs(angle-rint(angle))<1e-8) angle=rint(angle);
		immutable c=qaCis(angle*(PI/8));
		b.m=qaClean([p,0, q*c.re,-q*c.im, q,0, -p*c.re,p*c.im]);
		b.back=qaDagger(b.m);
		if(qaHas[b.at]) b.back=qaMul(qaPend[b.at],b.back);
		if(!qaDiag(b.back)&&!qaAnti(b.back)&&qaPasses-qaUsed[b.at]<4&&!qaEveryTime) continue;
		sides[n]=is_; all[n++]=b;
		if(n==most) break;
	}
	auto found=all[0..n];
	// If one is turned, another one can be turned as well only if the first one is along its direction in both rows of a pair of the other one, or across it in both.
	auto against=new ulong[n];
	if(n>1){
		begin(samples*n*(n+1)/2);
		foreach(j;0..samples) foreach(a;0..n) foreach(b;0..a+1) add(number[j]+other(j,found[a])+(b<a?other(j,found[b]):0));
		look();
		foreach(a;0..n) foreach(b;0..a) foreach(j;0..samples){
			immutable u=rowOf(j,found[b]), w=rowOf(j,found[a],&found[b]);
			if(w!=size_t.max){
				immutable x=amplitude(u), y=amplitude(w);
				if(side(found[a].along,set(j,found[a])?y:x,set(j,found[a])?x:y)==sides[a][j]) continue;
			}
			against[a]|=1UL<<b; against[b]|=1UL<<a;
			break;
		}
	}
	ulong left=n==64?ulong.max:(1UL<<n)-1;
	bool turned=false;
	while(left){
		// (The one that excludes the fewest others.)
		import core.bitop : popcnt;
		size_t x=bsf(left);
		foreach(k;0..n) if((left>>k&1)&&popcnt(against[k]&left)<popcnt(against[x]&left)) x=k;
		left&=~(1UL<<x|against[x]);
		auto b=&found[x];
		immutable w=b.at>>6, before=qN;
		void turn(ref const QaM m){
			qaFixed[w]&=~b.one;
			qGateIf(qaWords[w],b.at&63,b.one,false,m);
			if(qOwed||qDense) qPay();
		}
		turn(b.m);
		// (Of a few rows that are not like most, which were not seen, this makes more each time.)
		if(qN>before/4*3&&!qaEveryTime){ immutable back=qaDagger(b.m); turn(back); break; }
		qaWaits(b.at,b.back);
		turned=true;
	}
	if(!turned) return;
	qaPause=8; qaMissed=0;
	if(qaFine){ qaFine=0; qaTrial=qaTrials; qaTrials*=2; }
	else{ qaTurnedRows=rows; if(qaTrial) qaTrial--; }
}

// ---- Gates that are late ----
// A gate that asks for a qubit which is in a superposition by itself makes two rows of each. As long as nothing needs what
// it does, it waits, and with it what comes after it on the same qubits and cannot change places with it: until a qubit
// is measured that it changes, or the program ends. Then what that needs is done, in the order of the program, and in
// between what takes no more rows (it could leave fewer, as what puts a qubit back does). The rest waits on. A
// qubit that has been measured is known, and what asks for it takes no rows any more. So where each outcome depends on
// a few of many qubits, as in a circuit of a few layers on neighbours, or where what is measured was only asked for
// after its last gate, as in a Fourier transform, there never is the state that all gates would make together.
struct QaLate{
	const(QaM)* m;
	uint target, at, n;    // Its conditions: `n`, from `at` in `qaLateConds` on.
	uint waits, next;      // How many late ones come before it, and the first of the links to those that it comes before, plus 1.
	uint before, befores;  // Those that come before it, in `qaLateBefore`.
	bool needed, done;
	uint seen;
}
__gshared bool qaLazy;
__gshared uint qaLateMost; // More are not kept: after so many gates for the number of qubits every outcome depends on all of them, as a rule.
__gshared QaLate[] qaLate; __gshared uint qaLates, qaLateLeft; // (so many are not done)
__gshared uint[] qaLateConds, qaLateBefore; __gshared uint qaLateCondsUsed, qaLateBeforeUsed;
__gshared uint[2][] qaLateLinks; __gshared uint qaLateLinksUsed; // which, and the next link, plus 1
// By places: the last late one that changes a qubit, plus 1, and the links to those since then that only ask for it; and how many
// late ones change it, and how many ask for it.
__gshared uint[] qaTurner, qaAsker, qaTurns, qaAsks;
__gshared uint[] qaIdle; __gshared uint qaIdles; // late ones that no late one comes before
uint qaAdd(T)(ref T[] a,ref uint used,T x){
	if(used==a.length) a.length=a.length?2*a.length:256;
	a[used]=x;
	return ++used;
}
// Whether to send out what waits for a qubit makes two rows of each: certainly, or as far as a few rows say that (for a program of
// Silq, whose gates wait only then, see `qLateBegins`).
__gshared bool qaTried;
bool qaAlone(uint at){
	if(qaFixed[at>>6]&~qaWrites[at>>6]&1UL<<(at&63)) return true;
	return qaFullNow()?!qaInFull(at):qaTried;
}
bool qaGrows(uint at,ref const QaM m,const(uint)[] c){
	immutable diag=qaDiag(m);
	bool v;
	uint left=0, fresh=0, which=0;
	foreach(u;c){
		immutable x=u&~qaZero;
		if(qaKnows(x,v)){ if(v==((u&qaZero)!=0)) return false; continue; }
		left++;
		if(qaHas[x]==2&&qaAlone(x)){ fresh++; which=u; }
	}
	if(!left) return false;
	QaM inside(QaM g,uint x){ if(qaOther(x)) g=qaTurned(g); if(!qaHas[x]) return g; immutable back=qaDagger(qaPend[x]); g=qaMul(g,qaPend[x]); return qaMul(back,g); }
	static bool each(QaM g){ return qaDiag(g)||qaAnti(g); }
	if(!diag) return fresh||qaAlone(at)&&!each(inside(m,at));
	if(qaKnows(at,v)){ if(v?m[6]==1&&m[7]==0:m[0]==1&&m[1]==0) return false; }
	else if(qaHas[at]==2&&qaAlone(at)){ fresh++; which=at; }
	if(fresh!=1) return fresh!=0;
	// (One can be what the others are conditions for.)
	if(which==at) return !each(inside(m,at));
	if(m[0]!=1||m[1]!=0) return true;
	immutable QaM f=which&qaZero?[m[6],m[7], 0,0, 0,0, 1,0]:[1,0, 0,0, 0,0, m[6],m[7]];
	return !each(inside(f,which&~qaZero));
}
void qaLater(uint at,ref const QaM m,const(uint)[] c){
	immutable id=qaLates;
	QaLate x;
	x.m=&m>=qaMatrices.ptr&&&m<qaMatrices.ptr+qaMatrices.length?&m:&[m][0];
	x.target=at; x.at=qaLateCondsUsed; x.n=cast(uint)c.length; x.before=qaLateBeforeUsed;
	void after(uint w){
		auto y=&qaLate[w];
		if(y.done) return;
		y.next=qaAdd(qaLateLinks,qaLateLinksUsed,[id,y.next]);
		qaAdd(qaLateBefore,qaLateBeforeUsed,w);
		x.waits++;
	}
	void asks(uint q){
		if(qaTurner[q]) after(qaTurner[q]-1);
		qaAsker[q]=qaAdd(qaLateLinks,qaLateLinksUsed,[id,qaAsker[q]]);
		qaAsks[q]++;
	}
	foreach(u;c){ qaAdd(qaLateConds,qaLateCondsUsed,u); asks(u&~qaZero); }
	if(qaDiag(m)) asks(at);
	else{
		if(qaTurner[at]) after(qaTurner[at]-1);
		for(auto l=qaAsker[at];l;l=qaLateLinks[l-1][1]) after(qaLateLinks[l-1][0]);
		qaAsker[at]=0; qaTurner[at]=id+1; qaTurns[at]++;
	}
	x.befores=x.waits;
	qaAdd(qaLate,qaLates,x);
	qaLateLeft++;
	if(!x.waits) qaAdd(qaIdle,qaIdles,id);
}
const(uint)[] qaCondsOf(ref const QaLate x){ return qaLateConds[x.at..x.at+x.n]; }
// One is done.
void qaDoLate(uint id){
	auto x=&qaLate[id];
	x.done=true;
	qaLateLeft--;
	foreach(u;qaCondsOf(*x)) qaAsks[u&~qaZero]--;
	if(qaDiag(*x.m)) qaAsks[x.target]--; else qaTurns[x.target]--;
	qaDo(x.target,*x.m,qaCondsOf(*x));
	if(!qaTurns[x.target]){
		if(qaWanted[x.target]){ if(!qaAllOfThem) qaWantedNow(x.target); }else if(qaGone[x.target]) qaLetGo(x.target);
	}
	if(qaReadies&&++qaReadySince>32) qaReadyNow();
}
void qaNoneLate(){
	foreach(ref x;qaLate[0..qaLates]){
		qaTurner[x.target]=qaAsker[x.target]=0;
		foreach(u;qaCondsOf(x)) qaTurner[u&~qaZero]=qaAsker[u&~qaZero]=0;
	}
	qaLates=qaLateCondsUsed=qaLateBeforeUsed=qaLateLinksUsed=qaIdles=0;
}
void qaAllLate(){
	foreach(id;0..qaLates) if(!qaLate[id].done) qaDoLate(id);
	qaNoneLate();
}
// One is needed, and all that come before it. Says how many more are needed than were.
uint qaNeedLate(uint id){
	static uint[] stack; static uint n; // (of the thread that runs the table)
	uint r=0;
	n=0;
	qaAdd(stack,n,id);
	while(n){
		auto x=&qaLate[stack[--n]];
		if(x.done||x.needed) continue;
		x.needed=true;
		r++;
		foreach(y;qaLateBefore[x.before..x.before+x.befores]) qaAdd(stack,n,y);
	}
	return r;
}
// Does what is needed, so many, and what comes before it in the program and takes no more rows.
void qaRunLate(uint needed){
	// (Those that can be next, the first one of the program on top.)
	static uint[] heap; static uint n;
	static void push(uint x){
		qaAdd(heap,n,x);
		for(uint i=n-1;i&&heap[(i-1)/2]>x;i=(i-1)/2){ heap[i]=heap[(i-1)/2]; heap[(i-1)/2]=x; }
	}
	static uint pop(){
		immutable r=heap[0], x=heap[--n];
		uint i=0;
		for(uint j;(j=2*i+1)<n;i=j){ if(j+1<n&&heap[j+1]<heap[j]) j++; if(heap[j]>=x) break; heap[i]=heap[j]; }
		heap[i]=x;
		return r;
	}
	if(needed>=64&&4*needed>=qaLateLeft) qaBringFirst(needed);
	n=0;
	foreach(x;qaIdle[0..qaIdles]) push(x);
	qaIdles=0;
	while(needed){
		immutable id=pop();
		auto x=&qaLate[id];
		if(!x.needed&&x.n&&qaGrows(x.target,*x.m,qaCondsOf(*x))){ qaAdd(qaIdle,qaIdles,id); continue; }
		if(x.needed) needed--;
		if(qaReadies&&qaGrows(x.target,*x.m,qaCondsOf(*x))) qaReadyNow();
		qaDoLate(id);
		for(auto l=x.next;l;l=qaLateLinks[l-1][1]) if(!--qaLate[qaLateLinks[l-1][0]].waits) push(qaLateLinks[l-1][0]);
	}
	foreach(x;heap[0..n]) qaAdd(qaIdle,qaIdles,x);
	if(!qaLateLeft) qaNoneLate();
}
// A gate, at places.
void qaGateOn(ref const QaM m,uint target,const(uint)[] under,const(uint)[] qubits){
	immutable at=qaAt[qubits.length?qubits[target]:target];
	uint[16] room=void;
	auto c=under.length<=16?room[0..under.length]:new uint[under.length];
	foreach(k,u;under) c[k]=qaAt[qubits.length?qubits[u&~qaZero]:u&~qaZero]|(u&qaZero);
	qaGateAt(m,at,c);
}
void qaGateAt(ref const QaM m,uint at,const(uint)[] c){
	if(qaLazy){
		bool late=false;
		if(qaLateLeft){
			late=qaTurns[at]||qaAsks[at]&&!qaDiag(m);
			if(!late) foreach(u;c) if(qaTurns[u&~qaZero]){ late=true; break; }
		}
		if(late||c.length&&qaGrows(at,m,c)){
			if(qaLateLeft<qaLateMost&&qaLates<1<<20){ qaLater(at,m,c); return; }
			qaAllLate();
		}
	}
	qaDo(at,m,c);
}
// Measures qubits: `to` gets each of the outcomes.
void qaMeasureTo(const(uint)[] list,scope void delegate(size_t,bool) to){
	auto places=new uint[list.length];
	foreach(k,ref at;places) at=qaAt[list[k]];
	qaMeasureAt(places,to);
}
void qaMeasureAt(const(uint)[] places,scope void delegate(size_t,bool) to){
	// Whether a qubit is a factor of the state of its own.
	bool single(uint at){ return qaHas[at]==2&&(qaFixed[at>>6]&~qaWrites[at>>6]&1UL<<(at&63)); }
	bool some=false;
	if(qaLazy) foreach(at;places) if(qaTurns[at]||single(at)) some=true;
	if(!some){ qaMeasureNow(places,to); return; }
	auto left=new uint[places.length], ready=new uint[places.length], which=new uint[places.length];
	foreach(k,ref x;left) x=cast(uint)k;
	// (What is done for one of them can be the last that another one waits for: that is measured at once then, see `qaDoLate`.)
	foreach(k,at;places) qaWanted[at]=cast(uint)k+1;
	// (Of a large full state each look is a pass over it, and what waits for others is, too. So there it is some at a time: ten, as many as
	// a pass has gates for beside the four lowest bits, or those that are there when none has come for some gates, or the next one makes the state larger.)
	enum together_=10;
	uint[together_] readyAt=void, readyK=void;
	qaReadies=0;
	qaReadyNow=(){
		immutable n=qaReadies;
		qaReadies=0;
		if(n) qaMeasureNow(readyAt[0..n],(size_t k,bool v){ to(readyK[k],v); });
	};
	qaWantedNow=(uint at){
		immutable k=qaWanted[at]-1;
		qaWanted[at]=0;
		if(single(at)) to(k,qaMeasureSingle(at));
		else if(qaNext is null&&qaFullNow()&&qN<<qFullNews>=qDenseFrom){
			readyAt[qaReadies]=at; readyK[qaReadies++]=k; qaReadySince=0;
			if(qaReadies==together_) qaReadyNow();
		}else{ if(qaReadies) qaReadyNow(); qaMeasureNow((&at)[0..1],(size_t,bool v){ to(k,v); }); }
	};
	scope(exit){ qaWantedNow=null; qaReadyNow=null; qaReadies=0; }
	while(left.length){
		// Those that nothing late changes, together; one of its own takes no row; then what one of the others needs.
		size_t n=0, m=0;
		foreach(k;left){
			immutable at=places[k];
			if(!qaWanted[at]) continue;
			if(qaTurns[at]){ left[m++]=k; continue; }
			qaWanted[at]=0;
			if(single(at)) to(k,qaMeasureSingle(at));
			else{ which[n]=k; ready[n++]=at; }
		}
		if(n) qaMeasureNow(ready[0..n],(size_t k,bool v){ to(which[k],v); });
		else if(m==left.length){
			// (The one that brings the fewest qubits into the rows, of the first few.)
			size_t best_=0;
			uint least=uint.max;
			if(m>1) foreach(j,k;left[0..m<16?m:16]){ immutable x=qaBrings(qaTurner[places[k]]-1,least); if(x<least){ least=x; best_=j; } }
			// (If that is most of what is late, and the rest brings no more, then all outcomes depend on all gates, as a rule: these are done at once,
			// and the qubits measured together.)
			uint one=0, all=0;
			immutable gates=qaReach(left[best_..best_+1],places,one);
			bool together=m>1&&4*gates>=3*qaLateLeft;
			if(together){ qaReach(left[0..m],places,all); together=all<=one; }
			uint needed=0;
			foreach(k;together?left[0..m]:left[best_..best_+1]) needed+=qaNeedLate(qaTurner[places[k]]-1);
			qaAllOfThem=together;
			scope(exit) qaAllOfThem=false;
			// (The next ones wait for it, see above, if it needs only a few more gates and no other qubit in the rows.)
			if(qaReadies&&(needed>32||m>1&&least)) qaReadyNow();
			qaRunLate(needed);
		}
		left=left[0..m];
	}
	if(qaReadies) qaReadyNow();
}
__gshared uint[] qaWanted;                      // by places: which of those that are to be measured, plus 1
__gshared void delegate(uint) qaWantedNow;
__gshared void delegate() qaReadyNow; __gshared uint qaReadies, qaReadySince; // measures those that nothing changes any more: so many, and gates since the last one came
// How many qubits that are factors of the state, each of its own, the gates have that a late one needs: if there are fewer than
// `least`, or after a look at so many gates, `least`.
uint qaBrings(uint id,uint least){
	static uint[] stack; static uint n, round;
	static uint[] marks;
	if(marks.length<qaHas.length) marks=new uint[qaHas.length];
	round++;
	uint r=0, looked=0;
	bool more(uint at){ if(marks[at]==round) return false; marks[at]=round; return qaAlone(at)&&++r>=least; }
	n=0;
	qaAdd(stack,n,id);
	while(n){
		auto x=&qaLate[stack[--n]];
		if(x.done||x.seen==round) continue;
		x.seen=round;
		if(++looked>1024||more(x.target)) return least;
		foreach(u;qaCondsOf(*x)) if(more(u&~qaZero)) return least;
		foreach(y;qaLateBefore[x.before..x.before+x.befores]) qaAdd(stack,n,y);
	}
	return r;
}
// How many late gates the last ones on these qubits need, themselves among them, and how many qubits into the rows (`brought`).
uint qaReach(const(uint)[] which,const(uint)[] places,ref uint brought){
	static uint[] stack; static uint n;
	static uint[] marks, seen; static uint round;
	if(marks.length<qaHas.length) marks.length=qaHas.length;
	if(seen.length<qaLates) seen.length=2*qaLates;
	round++;
	uint gates=0;
	void look(uint at){ if(marks[at]!=round){ marks[at]=round; if(qaHas[at]==2&&qaAlone(at)) brought++; } }
	n=0;
	foreach(k;which) qaAdd(stack,n,qaTurner[places[k]]-1);
	while(n){
		immutable id=stack[--n];
		auto x=&qaLate[id];
		if(x.done||seen[id]==round) continue;
		seen[id]=round;
		gates++;
		look(x.target);
		foreach(u;qaCondsOf(*x)) look(u&~qaZero);
		foreach(y;qaLateBefore[x.before..x.before+x.befores]) qaAdd(stack,n,y);
	}
	return gates;
}
// If many gates are about to be done, the qubits that are in a superposition by themselves and that these ask for come into the rows before
// them: a state that is full from there on gets through them in fewer passes.
void qaBringFirst(uint needed){
	static uint[] list, marks; static uint round;
	if(!(qN==1||qaFullNow())) return;
	if(marks.length<qaHas.length) marks.length=qaHas.length;
	round++;
	uint n=0;
	void look(uint at){ if(marks[at]!=round){ marks[at]=round; if(qaHas[at]==2&&qaAlone(at)) qaAdd(list,n,at); } }
	foreach(ref x;qaLate[0..qaLates]) if(x.needed&&!x.done){
		// (`X` on one that waits for `H` is a factor, and needs no rows of it.)
		if(!qaDiag(*x.m)&&!qaAnti(*x.m)) look(x.target);
		if(!qaDiag(*x.m)||x.n>1) foreach(u;qaCondsOf(x)) look(u&~qaZero);
	}
	if(n<4||needed<16*n) return;
	foreach(at;list[0..n]) if(qaHas[at]==2) qaPendOut(at);
}
__gshared bool qaAllOfThem; // those that are to be measured are measured together, after all that they need
bool qaMeasureSingle(uint at){
	import std.random : uniform01;
	immutable w=at>>6, one=1UL<<(at&63);
	immutable was=(cast(ulong)qFirstRow()[qaWords[w].slot]&one)!=0;
	immutable m=qaPend[at];
	immutable a=was?Amp(m[2],m[3]):Amp(m[0],m[1]), b=was?Amp(m[6],m[7]):Amp(m[4],m[5]);
	immutable p=a.re*a.re+a.im*a.im, q=b.re*b.re+b.im*b.im;
	immutable turned=qaOther(at), often=(turned?p:q)/(p+q);
	immutable r=qaNext is null?uniform01()*(p+q)>=p:qaNext(often<=1e-12||often>=1-1e-12,often>0.5,often)!=turned;
	immutable s=1/sqrt(r?q:p), f=r?Amp(b.re*s,b.im*s):Amp(a.re*s,a.im*s);
	qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f);
	qaHas[at]=0;
	if(r!=was) qaNot[w]^=one;
	return was!=qaOther(at);
}
void qaMeasureNow(const(uint)[] places,scope void delegate(size_t,bool) to){
	if(places.length>1){
		// What waits for them can make two rows of each, and each outcome leaves about half of them. So in a state that is not full, and would
		// not be small, one is measured after the other, after those that nothing waits for.
		uint more=0;
		foreach(at;places) if(qaHas[at]==2) more++;
		if(more&&(more>=40||qN<<more>4096)&&!qaFullNow()){
			auto first=new uint[places.length], which=new uint[places.length];
			size_t n=0;
			foreach(k,at;places) if(qaHas[at]!=2){ which[n]=cast(uint)k; first[n++]=at; }
			if(n) qaMeasureNow(first[0..n],(size_t k,bool v){ to(which[k],v); });
			foreach(k,at;places) if(qaHas[at]==2) qaMeasureNow(places[k..k+1],(size_t,bool v){ to(k,v); });
			return;
		}
	}
	// (What only gives factors does not change the outcome: it is a factor of the state then.)
	foreach(at;places) if(qaHas[at]==2) qaPendOut(at);
	foreach(at;places) if(qaWrites[at>>6]>>(at&63)&1){ qaQueueOut(); break; }
	foreach(k;0..qaWords.length){
		ulong mask=0, all=0;
		foreach(at;places) if(at>>6==k) mask|=1UL<<(at&63);
		if(!mask) continue;
		all=k+1<qaWords.length||!(qaQubits&63)?ulong.max:(1UL<<(qaQubits&63))-1;
		if(qaNext !is null&&places.length==1) qaTurnedNow=qaOther(places[0]);
		immutable r=qaMeasureBits(k,mask,all);
		foreach(j,at;places){
			if(at>>6!=k) continue;
			immutable one=(r>>(at&63)&1)!=0;
			if(qaHas[at]){ auto m=&qaPend[at]; immutable f=one?Amp((*m)[6],(*m)[7]):Amp((*m)[0],(*m)[1]); qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f); qaHas[at]=0; }
			to(j,one!=qaOther(at));
		}
	}
}
// Nothing is done to these qubits any more, and nobody looks at them. To measure such a qubit, without telling the outcome,
// changes nothing about the others, and leaves fewer rows.
void qaDrop(const(uint)[] list){
	foreach(q;list){ immutable at=qaAt[q]; if(qaTurns[at]) qaGone[at]=true; else qaLetGo(at); }
}
void qaLetGo(uint at){
	qaGone[at]=false;
	if(qaHas[at]==2&&(qaFixed[at>>6]&~qaWrites[at>>6]&1UL<<(at&63))){
		if(qaAsks[at]) qaMeasureSingle(at); else qaHas[at]=0;
		return;
	}
	qaMeasureNow([at],(size_t,bool){});
}
__gshared bool[] qaGone; // by places: let go, but something late is still to be done to it
__gshared bool qaTurnedNow; // the qubit that is measured is the other way round in the rows
// One qubit, which is what `qaNext` says, if it is not the same in all rows (or in all but some that the arithmetic leaves).
ulong qaMeasuredAs(Col c,ulong mask){
	qProfile("measurement");
	scope(exit) qProfile(null);
	if(qOwed||qDense) qPay();
	qNarrowNow();
	qReal();
	auto v=c.v;
	immutable n=qN, n0=qN0;
	immutable double[2] w=[qNorm(qScale[0]),qNorm(qScale[1])];
	double[2] sum=0, most=-1;
	size_t[2] at;
	foreach(i;0..n){
		immutable one=(cast(ulong)v[i]&mask)!=0, p=qProb(i)*w[i>=n0?1:0];
		sum[one]+=p;
		if(p>most[one]){ most[one]=p; at[one]=i; }
	}
	immutable total=sum[0]+sum[1];
	immutable bool raw=sum[1]>sum[0], same=sum[!raw]<=1e-12*total;
	immutable bool want=qaNext(same,raw!=qaTurnedNow,sum[!qaTurnedNow]/total)!=qaTurnedNow;
	if(most[want]<0) slqFail("an outcome that cannot be");
	qPicked=at[want]+1;
	return qMeasureBy!(ulong,i=>cast(ulong)v[i]&mask)();
}
ulong qaMeasureBits(size_t w,ulong mask,ulong all){
	auto c=qaWords[w];
	// (Where there is one outcome, no row is touched: a qubit that something was computed into and out of again, as a rule.)
	if(!qGhost&&(mask&~qaFixed[w])){
		if(qN==1&&!qOwed&&!qDense) qaFixed[]=ulong.max;
		else if(qaFullNow()){
			import core.bitop : bsr;
			ulong some=0;
			foreach(k;0..bsr(qN)+qFullNews) if(qFullCol[k] is c) some|=qFullFlip[k];
			qaFixed[w]|=~some;
		}else{
			// One look at all rows says which bits are the same in them.
			qProfile("measurement");
			qReal();
			immutable n=qN;
			auto v=c.v;
			immutable first=cast(ulong)v[0];
			auto found=new ulong[(n+qBlock-1)/qBlock];
			qCount(n,0);
			qBlocks(n,(b,lo,hi){ ulong x=0; foreach(i;lo..hi) x|=cast(ulong)v[i]^first; found[b]=x; });
			ulong some=0;
			foreach(x;found) some|=x;
			qaFixed[w]=~some;
			qProfile(null);
		}
	}
	if(!qGhost&&!(mask&~qaFixed[w])){
		if(qaNext !is null){ immutable v=((cast(ulong)qFirstRow()[c.slot]&mask)!=0)!=qaTurnedNow; cast(void)qaNext(true,v,v); }
		return cast(ulong)qFirstRow()[c.slot];
	}
	scope(exit) qaFixed[w]|=mask;
	if(qaNext !is null) return qaMeasuredAs(c,mask);
	if(mask==all) return cast(ulong)qMeasureCol(c,true);
	qProfile("measurement");
	scope(exit) qProfile(null);
	if(qOwed||qDense){
		import core.bitop : bsr;
		qPay(true);
		if(qDense){
			// (Where only the amplitudes are there, the bits of a number say it.)
			ulong only=0; bool fits=true;
			foreach(b;0..bsr(qN)) if(qFullCol[b] is c&&(qFullFlip[b]&mask)){ only|=1UL<<b; if(qFullFlip[b]&~mask||qFullFlip[b]&(qFullFlip[b]-1)) fits=false; }
			if(fits) return cast(ulong)qMeasureDense(null,only)[c.slot];
			qPay();
		}
	}
	qNarrowNow();
	qReal();
	auto v=c.v;
	return qMeasureBy!(ulong,i=>cast(ulong)v[i]&mask)();
}
EOD";
immutable string qasmRuntime="// ---- Programs of OpenQASM (see qasm2d.d) ----\n"~qasmShared~qasmNumbers~q"EOD
// A program: the table of its gates, where the matrices and the gates that it defines stand apart, and what is printed.
__gshared const(uint)[] qaTable, qaCalled, qaShow;
__gshared const(uint)[][] qaPieces; // of the table: all of it, or what stands between pieces of D code
__gshared uint qaShownOnes;
__gshared ulong[] qaMem;  // the registers of bits, each from a word of its own on
struct QaBits{ bool opIndex(size_t k){ return (qaMem[k]&1)!=0; } void opIndexAssign(bool v,size_t k){ qaMem[k]=v; } }
__gshared QaBits qaBits;  // a bit that is not in a register
__gshared bool qaOnlyBits; // the table is all of the program, and nothing but bits is printed
__gshared bool qaAllTable; // the table is all of the program
// What was measured, in the order of the program, where that is asked for, but not into these bits; and whether that was open.
__gshared bool qaTelling;
__gshared bool[] qaOutcomes, qaOpens;
__gshared bool[uint] qaUntold;
__gshared size_t qaMostRows;
__gshared bool qaOpen;
bool qaChance(bool same,bool v,double one){
	import std.random : uniform01;
	qaOpen=!same;
	return same?v:uniform01()<one;
}
bool qaToldOne(uint q,bool tell=true){
	bool r;
	qaNext=&qaChance;
	scope(exit) qaNext=null;
	qaMeasureTo((&q)[0..1],(size_t,bool v){ r=v; });
	if(tell){ qaOutcomes~=r; qaOpens~=qaOpen; if(qN>qaMostRows) qaMostRows=qN; }
	return r;
}
void qaLoad(const(ubyte)[] blob){
	import core.stdc.string : memcpy;
	auto w=new uint[blob.length/4];
	memcpy(w.ptr,blob.ptr,w.length*4);
	if(w.length<10||w[0]!=qaMagic) slqFail("this is not a program of slq2d");
	qaQubits=w[1];
	qaMem=new ulong[w[2]];
	size_t at=10;
	qaMatrices=(cast(const(QaM)*)(w.ptr+at))[0..w[3]]; at+=16*w[3];
	qaTable=w[at..at+w[4]]; at+=w[4];
	qaCalled=w[at..at+w[5]]; at+=w[5];
	qaShownOnes=w[6];
	qaShow=w[at..at+w[7]]; at+=w[7];
	auto pieces=w[at..at+w[8]];
	qaOnlyBits=(w[9]&1)!=0; qaAllTable=(w[9]&2)!=0;
	qaPieces=new const(uint)[][pieces.length/2];
	foreach(k,ref x;qaPieces) x=qaTable[pieces[2*k]..pieces[2*k+1]];
}
void qaBegin(){
	qaOutcomes=qaOpens=null; qaMostRows=0;
	qReset();
	qAsideOn=qLateOn=false; // (what waits here are gates, see `qaPend`)
	qProfile("reading the circuit");
	qaFuse();
	qProfile(null);
	qaMem[]=0;
	qaWords=null;
	foreach(k;0..(qaQubits+63)/64){
		auto c=qNew();
		qNeed(c,null);
		auto v=c.v;
		foreach(i;0..qN) v[i]=0;
		c.live=true;
		qaWords~=c;
	}
	qaNot=new ulong[qaWords.length];
	qaAt=qaPlaces().dup;
	qaWaitNothing();
	import core.stdc.stdlib : getenv;
	auto e=getenv("SLQ_QASM_BASES");
	qaBases=!qaDirect&&!(e&&e[0]=='0'); qaEveryTime=e&&e[0]=='1';
}
// Which bit of the words each qubit is at the beginning. The rows are in the order of the words, the first word and its highest
// bit first. `X` under conditions on a bit that counts less than what tells the rows apart does not change that order: so
// the qubits that are only changed by such gates, as those that something is computed into, count least, and the ones that
// gates like `H` act on count most.
__gshared uint[] qaPlacesKnown;
uint[] qaPlaces(){
	import std.algorithm : sort;
	if(qaPlacesKnown.length==qaQubits) return qaPlacesKnown;
	auto mixed=new uint[qaQubits], flipped=new uint[qaQubits], order=new uint[qaQubits], r=new uint[qaQubits];
	void look(const(uint)[] c,const(uint)[] qubits,size_t depth){
		for(size_t p=0;p<c.length;p+=qaLength(c,p)){
			immutable n=c[p]>>8;
			if((c[p]&255)==QaT.gate){
				immutable q=qubits.length?qubits[c[p+2]]:c[p+2];
				auto m=&qaMatrices[c[p+1]];
				if(!qaDiag(*m)){ if(!qaAnti(*m)) mixed[q]++; else if(n) flipped[q]++; }
			}else if((c[p]&255)==QaT.call&&!depth){
				auto own=(c[p+1]|cast(ulong)c[p+2]<<32) in qaCalledParts;
				look(own?*own:qaCalled[c[p+1]..c[p+2]],c[p+3..p+3+n],depth+1);
			}
		}
	}
	foreach(x;qaPieces) look(x,null,0);
	foreach(k,ref x;order) x=cast(uint)k;
	order.sort!((a,b)=>(mixed[a]!=0)!=(mixed[b]!=0)?mixed[a]!=0:flipped[a]!=flipped[b]?flipped[a]<flipped[b]:a>b);
	size_t k=0;
	foreach(w;0..qaWords.length) foreach_reverse(b;0..w+1<qaWords.length||!(qaQubits&63)?64:qaQubits&63) r[order[k++]]=cast(uint)(w*64+b);
	return qaPlacesKnown=r;
}
class QaEnd: Exception{ this(){ super("end"); } }
noreturn qaEnd(){ throw new QaEnd; }
void qaUntilEnd(void function() f){ try f(); catch(QaEnd){} }
void qaPart(size_t k){ qaRun(qaPieces[k]); }
void qaWhole(){
	if(slqRepeats>1&&qaOnlyBits&&!qaAsked&&!qaTelling&&qaShared()) return;
	qaPart(0);
}
// What stands in the table, one after the other. (`qubits`: in a gate that the program defines, which its own are.)
void qaRun(const(uint)[] c,const(uint)[] qubits=null){
	size_t p=0;
	while(p<c.length){
		immutable n=c[p]>>8;
		switch(c[p]&255){
			case QaT.gate:
				qaGateOn(qaMatrices[c[p+1]],c[p+2],c[p+3..p+3+n],qubits);
				p+=3+n;
				if(qaSharing&&qN>qaShareMost) throw new QaTooLarge;
				break;
			case QaT.factor: qaFactor(qaMatrices[c[p+1]]); p+=2; break;
			case QaT.swap: qaSwap(qubits.length?qubits[c[p+1]]:c[p+1],qubits.length?qubits[c[p+2]]:c[p+2]); p+=3; break;
			case QaT.call:{
				auto own=(c[p+1]|cast(ulong)c[p+2]<<32) in qaCalledParts;
				qaRun(own?*own:qaCalled[c[p+1]..c[p+2]],c[p+3..p+3+n]);
				p+=3+n;
				break;
			}
			case QaT.measure:{
				void store(uint at,bool v){
					if(at==uint.max) return;
					immutable one=1UL<<(at&63);
					if(v) qaMem[at>>6]|=one; else qaMem[at>>6]&=~one;
				}
				if(qaSharing){ if(!qaDrawsFrom(c[p..$])) throw new QaTooLarge; return; }
				immutable after=p+1+2*n;
				if(qaTelling){
					foreach(k;0..n){ immutable to=c[p+1+n+k]; store(to,qaToldOne(c[p+1+k],to!=uint.max&&to !in qaUntold)); }
					p=after;
					break;
				}
				if(!qaLateLeft||after==c.length||(c[after]&255)!=QaT.measure){
					qaMeasureTo(c[p+1..p+1+n],(size_t k,bool v){ store(c[p+1+n+k],v); });
					p=after;
					break;
				}
				// Several, one after the other, on different qubits and into different bits: they are done together, in any order.
				uint[] on, into;
				bool[uint] seen, seenBits;
				gather: while(p<c.length&&(c[p]&255)==QaT.measure){
					immutable m=c[p]>>8;
					foreach(k;0..m) if(c[p+1+k] in seen||c[p+1+m+k]!=uint.max&&c[p+1+m+k] in seenBits) break gather;
					foreach(k;0..m){ seen[c[p+1+k]]=true; seenBits[c[p+1+m+k]]=true; }
					on~=c[p+1..p+1+m]; into~=c[p+1+m..p+1+2*m];
					p+=1+2*m;
				}
				qaMeasureTo(on,(size_t k,bool v){ store(into[k],v); });
				break;
			}
			case QaT.toss:{
				immutable v=qaChance(false,false,0.5), to=c[p+1];
				immutable one=1UL<<(to&63);
				if(v) qaMem[to>>6]|=one; else qaMem[to>>6]&=~one;
				if(qaTelling&&to !in qaUntold){ qaOutcomes~=v; qaOpens~=true; if(qN>qaMostRows) qaMostRows=qN; }
				p+=2;
				break;
			}
			case QaT.reset: qaReset(c[p+1..p+1+n]); p+=1+n; break;
			case QaT.drop: if(!qaSharing) qaDrop(c[p+1..p+1+n]); p+=1+n; break;
			case QaT.test:{
				immutable mask=c[p+2]|cast(ulong)c[p+3]<<32, value=c[p+4]|cast(ulong)c[p+5]<<32;
				immutable holds=((mask?qaMem[c[p+1]]:0)&mask)==value;
				p+=7+(holds!=(n!=0)?0:c[p+6]);
				break;
			}
			case QaT.jump: p+=2+c[p+1]; break;
			case QaT.set:{
				immutable mask=c[p+2]|cast(ulong)c[p+3]<<32, value=c[p+4]|cast(ulong)c[p+5]<<32;
				qaMem[c[p+1]]=qaMem[c[p+1]]&~mask|value;
				p+=6;
				break;
			}
			case QaT.end: qaEnd();
			default: slqFail("a table that is not one");
		}
	}
}
// How long what stands at a place of a table is.
size_t qaLength(const(uint)[] c,size_t p){
	immutable n=c[p]>>8;
	switch(c[p]&255){
		case QaT.gate, QaT.call: return 3+n;
		case QaT.factor, QaT.jump, QaT.toss: return 2;
		case QaT.swap: return 3;
		case QaT.measure: return 1+2*n;
		case QaT.reset, QaT.drop: return 1+n;
		case QaT.test: return 7;
		case QaT.set: return 6;
		default: return 1;
	}
}
void qaFactor(ref const QaM m){
	immutable f=Amp(m[0],m[1]);
	qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f);
}
void qaSwap(uint a,uint b){ immutable t=qaAt[a]; qaAt[a]=qaAt[b]; qaAt[b]=t; }

// ---- Many runs ----
// `--repeat` of a program that measures only at its end, and of which only the bits are printed: the state before that is the
// same each time. So it is made once, and each run draws one of its rows. No qubit is let go for that, which would be
// a measurement; if the state gets large, each run makes its own after all.
enum size_t qaShareMost=1<<22;
__gshared bool qaAsked, qaSharing;
final class QaTooLarge: Exception{ this(){ super(null); } }
bool qaShared(){
	qaAsked=true;
	// (Whether nothing but measurements follows the first one.)
	auto c=qaPieces[0];
	bool measured=false;
	for(size_t p=0;p<c.length;){
		immutable n=c[p]>>8;
		switch(c[p]&255){
			case QaT.gate: if(measured) return false; p+=3+n; break;
			case QaT.factor: p+=2; break;
			case QaT.swap: p+=3; break;
			case QaT.call: if(measured) return false; p+=3+n; break;
			case QaT.measure: measured=true; p+=1+2*n; break;
			case QaT.drop: p+=1+n; break;
			case QaT.set: if(measured) return false; p+=6; break;
			case QaT.end: p=c.length; break;
			default: return false;
		}
	}
	if(!measured) return false;
	qaSharing=true;
	scope(exit) qaSharing=false;
	try{ qaPart(0); return true; }
	catch(QaTooLarge){ qaBegin(); return false; }
}
__gshared double[] qaDrawSums;   // of the probabilities of the rows, up to each,
__gshared ulong[] qaDrawBits;    // the outcomes in each, so many words,
__gshared uint[] qaDrawInto;     // into which bits they go,
__gshared ulong[] qaDrawMem;     // and what the bits are before.
bool qaDraw(){
	import std.random : uniform01;
	if(!qaDrawSums.length) return false;
	immutable x=uniform01()*qaDrawSums[$-1];
	size_t lo=0, hi=qaDrawSums.length-1;
	while(lo<hi){ immutable m=(lo+hi)/2; if(qaDrawSums[m]>x) hi=m; else lo=m+1; }
	qaMem[]=qaDrawMem[];
	immutable words=(qaDrawInto.length+63)/64;
	auto bits=qaDrawBits[lo*words..(lo+1)*words];
	foreach(k,at;qaDrawInto) if(at!=uint.max){
		immutable one=1UL<<(at&63);
		if(bits[k/64]>>(k%64)&1) qaMem[at>>6]|=one; else qaMem[at>>6]&=~one;
	}
	return true;
}
// Whether what is left of the table, `c`, is that, and the state is not too large: then the first run draws.
bool qaDrawsFrom(const(uint)[] c){
	import std.algorithm : min;
	uint[] on, into; // (the places of the qubits, and the bits)
	for(size_t p=0;p<c.length&&(c[p]&255)!=QaT.end;){
		immutable n=c[p]>>8;
		switch(c[p]&255){
			case QaT.measure: foreach(q;c[p+1..p+1+n]) on~=qaAt[q]; into~=c[p+1+n..p+1+2*n]; p+=1+2*n; break;
			case QaT.swap: qaSwap(c[p+1],c[p+2]); p+=3; break;
			case QaT.factor: p+=2; break;
			default: p+=1+n; break; // (a qubit that would be let go)
		}
	}
	// (If gates are late, each run can take far fewer rows than the state has that all of them make.)
	immutable words=(on.length+63)/64;
	immutable double most=qaLateLeft?1<<20:min((1UL<<30)/(8*(words+1)),1UL<<26);
	double rows=qN;
	foreach(at;0..qaQubits) if(qaTurns[at]||qaHas[at]==2&&!(qaFullNow()&&qaInFull(at))) rows*=2;
	if(rows>most&&(qaQubits>40||(1UL<<qaQubits)>most)) return false;
	qaSettle();
	if(qOwed||qDense) qPay();
	qReal();
	immutable n=qN, n0=qN0;
	auto bits=new ulong[n*words];
	foreach(k,at;on){
		immutable w=at>>6, b=at&63, other=qaNot[w]>>b&1;
		auto v=qRead(qaWords[w]);
		foreach(i;0..n) if((cast(ulong)v[i]>>b&1)!=other) bits[i*words+k/64]|=1UL<<(k%64);
	}
	auto sums=new double[n];
	immutable double[2] scale=[qNorm(qScale[0]),qNorm(qScale[1])];
	double sum=0;
	foreach(i,ref s;sums){ sum+=qProb(i)*scale[i>=n0?1:0]; s=sum; }
	qaDrawSums=sums; qaDrawBits=bits; qaDrawInto=into; qaDrawMem=qaMem.dup;
	return qaDraw();
}
void qaReset(const(uint)[] list){
	// (What is 1 is the other way round from now on.)
	auto ones=new bool[list.length];
	qaMeasureTo(list,(size_t k,bool v){ ones[k]=v; });
	// (What is late and asks for one of them asks for what it was.)
	uint needed=0;
	foreach(q;list) if(qaAsks[qaAt[q]]) for(auto l=qaAsker[qaAt[q]];l;l=qaLateLinks[l-1][1]) needed+=qaNeedLate(qaLateLinks[l-1][0]);
	if(needed) qaRunLate(needed);
	foreach(k,v;ones) if(v) qaNot[qaAt[list[k]]>>6]^=1UL<<(qaAt[list[k]]&63);
}
bool qaMeasureOne(const(uint)[] list){
	if(qaTelling) return qaToldOne(list[0]);
	bool r;
	qaMeasureTo(list[0..1],(size_t,bool v){ r=v; });
	return r;
}
ulong qaMeasure(const(uint)[] list){
	ulong r=0;
	if(qaTelling) foreach(k,q;list){ if(qaToldOne(q)) r|=1UL<<k; }
	else qaMeasureTo(list,(size_t k,bool v){ if(v) r|=1UL<<k; });
	return r;
}
ulong[] qaMeasureW(const(uint)[] list){
	auto r=new ulong[(list.length+63)/64];
	if(qaTelling) foreach(k,q;list){ if(qaToldOne(q)) r[k/64]|=1UL<<(k%64); }
	else qaMeasureTo(list,(size_t k,bool v){ if(v) r[k/64]|=1UL<<(k%64); });
	return r;
}
// A measurement that is none of the program's own (see `hqFollow` in hqir2d.d).
T qaNotTold(T)(lazy T v){ immutable was=qaTelling; qaTelling=false; scope(exit) qaTelling=was; return v; }

// ---- Gates that are one ----
// Circuits are often written in few kinds of gates: a `ccx` as six `cx`, seven rotations and two `h`, which make a state
// larger and smaller again. So before a table runs, its gates are looked at in groups that touch three qubits. What stands
// together there and only moves basis states, with factors, is written as that: a few `X` and factors under conditions. The
// groups that a circuit has are mostly a few, again and again, on other qubits, and each is looked at once.
// What an "and" of more qubits decides is made of such groups, and still has gates that make rows of rows around them. So as long as there are
// two on one qubit that could be one that moves basis states, wide groups are looked at after that: they touch up to six qubits, and change
// three of them.
struct QaStep{ uint m; ubyte target, mask, value; } // of a group: a matrix, on one of its qubits, under conditions on others
struct QaPart{ uint from, to; QaStep[] steps; }     // Some of its gates, and what is written in their place: the others stay as they are.
// (An array that grows, and is used again from its start: one of the language looks up how large its block is each time.)
struct QaList(T){
	T[] a; size_t n;
	void put(T x){ if(n==a.length) a.length=n?2*n:256; a[n++]=x; }
	void put(scope const(T)[] x){ if(n+x.length>a.length) a.length=2*(n+x.length); a[n..n+x.length]=x[]; n+=x.length; }
	inout(T)[] opSlice() inout { return a[0..n]; }
}
struct QaFuser{
	import std.array : Appender;
	import core.bitop : bsf, popcnt;
	import std.algorithm : sort;
	enum uint many=48;             // gates of a group at once
	enum uint most=6;              // qubits of a group, if it is a wide one: at most three of them are changed, and the others only asked for
	Appender!(QaM[]) matrices;     // those of the table, and new ones
	Appender!(uint[]) kinds;       // of the matrices: 0 for `X`, 0x10000 for one that makes rows of rows, 1 for others,
	Appender!(bool[]) factors;     // and whether one only gives factors
	uint[QaM] matrixAt;
	QaPart[][immutable(uint)[]] known;
	size_t budget;                 // of products of matrices
	QaList!uint to;
	static struct Raw{ uint m, target, n, c, item, changes; bool done, closes; } // a gate, on the qubits of the table (`c`: where its conditions stand in `asked`; `changes`: whether it changes its qubit), and the one of `items` that it is in, plus 1 (`closes`: see below)
	QaList!uint asked;
	const(uint)[] under(ref const Raw r){ return asked.a[r.c..r.c+r.n]; }
	static struct Group{ uint[most] q; uint k, on, own, n, kinds, room; bool closed, ended; uint* s; } // (`s`: its gates, with room for `many`; `on`: which qubits are changed; `own`: which of them by a gate that makes rows of rows; `room`: which of `rooms`, plus 1; `closed`: it has a pair of those that `closes` tells; `ended`: something else than a gate has touched one of its qubits since)
	static struct Room{ uint[most] q; uint k, on; } // qubits that a group is about to need, up to a gate on the first of them
	QaList!Room rooms;
	static struct Item{ const(uint)[] s; const(QaStep)[] steps; uint[most] names; bool done; } // gates, and what is written in their place
	Item[] items; uint itemCount;
	Raw[] raws; uint count;        // what stands there now, up to the next place where it has to be done,
	QaList!(const(uint)[]) others; // what is not a gate on up to three qubits (`m` is `uint.max` then, `target` says which, and `c` where its qubits stand in `touched`: it changes the first ones),
	// and the ones before each on its qubits, plus 1 (up to `beforeSeen` they are written): what has a qubit only as a condition, or gives it a factor,
	// comes after what changed it last, and what changes it comes after all of those.
	QaList!uint before; uint[] beforeAt, beforeSeen;
	uint[] latest, readers;        // On each qubit what changed it last, and which of `reads` have it since (the last place is for measurements: they stay in their order).
	static struct Read{ uint at, next; }
	QaList!Read reads;
	Group[] groups; uint used;
	uint[] last, changed;          // the last of the groups that touch a qubit, and of those that change it, plus 1
	uint[] lastSpread;             // the last of `raws` on a qubit that makes rows of rows, plus 1 (or one that was there before `raws` began anew)
	uint[] now;                    // which qubit is meant, after the exchanges before
	bool moved;
	bool wide;                     // the groups can be wide ones
	uint looked, helped;           // how many that have such a pair were looked at, and how many are written in another way
	bool measures;                 // a measurement stands there, or something that asks for the bits
	uint gap;                      // So many others can stand between two gates of a group. (What is written as one is done where its last gate is; the state would be something in between for long.)
	const(uint)[] code;
	uint matrix(ref const QaM m){
		if(auto k=m in matrixAt) return *k;
		immutable k=cast(uint)matrices[].length;
		matrices~=m; kinds~=kindOf(m); factors~=qaDiag(m);
		return matrixAt[m]=k;
	}
	static uint kindOf(ref const QaM m){ return qaDiag(m)||qaAnti(m)?m!=qaX:0x10000; }
	// What can be written better, by the sum of the kinds: gates that make rows of rows, if there are two of them, or else ones
	// that give factors. (What only moves basis states stays as it is: programs do it and undo it again, and it is seen that
	// it is the same if it looks the same.)
	static bool worth(uint kinds){ return kinds>>16?kinds>>16>1:kinds!=0; }
	static uint kindCost(ref const QaM m){ return qaDiag(m)?2:qaAnti(m)?5:20; }
	// What a group does: for each value of the qubits that are only asked for (the later ones), a matrix of the first ones, `on` of them. (Or for
	// the first few values: as many as `b` has.)
	static void apply(Amp[] b,uint on,ref const QaM m,ref const QaStep s){
		immutable size=1u<<on, one=1u<<s.target, mask=s.mask&size-1, value=s.value&size-1;
		immutable diag=qaDiag(m), anti=qaAnti(m);
		foreach(p;0..cast(uint)(b.length/(size*size))){
			immutable high=p<<on;
			if((high&s.mask)!=(s.value&~(size-1))) continue;
			auto c=b.ptr+p*size*size;
			void times(uint r,double re,double im){ if(re!=1||im!=0) foreach(ref x;c[r*size..(r+1)*size]) x=Amp(x.re*re-x.im*im,x.re*im+x.im*re); }
			if(one>=size||diag){
				foreach(r;0..size) if((r&mask)==value){ if((one>=size?high:r)&one) times(r,m[6],m[7]); else times(r,m[0],m[1]); }
				continue;
			}
			foreach(r;0..size){
				if(r&one||(r&mask)!=value) continue;
				auto x=c+r*size, y=c+(r|one)*size;
				if(anti){
					foreach(j;0..size){ immutable u=x[j]; x[j]=y[j]; y[j]=u; }
					times(r,m[2],m[3]); times(r|one,m[4],m[5]);
				}else foreach(j;0..size){
					immutable u=x[j], v=y[j];
					x[j]=Amp(m[0]*u.re-m[1]*u.im+m[2]*v.re-m[3]*v.im,m[0]*u.im+m[1]*u.re+m[2]*v.im+m[3]*v.re);
					y[j]=Amp(m[4]*u.re-m[5]*u.im+m[6]*v.re-m[7]*v.im,m[4]*u.im+m[5]*u.re+m[6]*v.im+m[7]*v.re);
				}
			}
		}
	}
	// Whether a matrix only moves basis states (it has one number in each column then), or does if `h` stands on one qubit before it, and on one after it
	// (`uint.max`: on none), with a factor between them where the qubit is 1. Of two things that stand one after the other, the `h` at the end of the
	// first one and at the start of the second one are left out where both are on one qubit, and then the factors that take each other back. What each
	// is by itself is seen again that way. The factor of the later one is found out if it is not `known` (a sign makes no difference), the other is 1.
	static bool one(scope const(Amp)[] b,uint on,uint first,uint then,bool known,ref ulong angle){
		immutable size=1u<<on;
		static double square(Amp x){ return x.re*x.re+x.im*x.im; }
		if(first==uint.max&&then==uint.max){
			foreach(c;0..size){
				uint n=0;
				foreach(r;0..size) if(square(b[r*size+c])>1e-24&&n++) return false;
			}
			return true;
		}
		// Two numbers that `h` puts together: one of what comes out is 0, or it is not that.
		Amp w=turn(angle);
		immutable last=then!=uint.max?then:first, bit=1u<<last, both=first!=uint.max&&then!=uint.max;
		foreach(x;0..size){
			uint n=0;
			foreach(y;0..size) if(!(y&bit)){
				Amp at(uint y){
					if(then==uint.max) return b[x*size+y];
					if(!both) return b[y*size+x];
					immutable other=1u<<first, u=b[y*size+(x&~other)], v=b[y*size+(x|other)];
					enum half=0.70710678118654752440;
					return x&other?Amp((u.re-v.re)*half,(u.im-v.im)*half):Amp((u.re+v.re)*half,(u.im+v.im)*half);
				}
				immutable u=at(y), v=at(y|bit);
				immutable p=square(u), q=square(v);
				if(p<1e-24&&q<1e-24) continue;
				if(p<1e-24||q<1e-24||n++) return false;
				if(!known){ angle=angleOf(Amp(u.re*v.re+u.im*v.im,u.im*v.re-u.re*v.im))&~(1UL<<63); w=turn(angle); known=true; }
				immutable t=Amp(v.re*w.re-v.im*w.im,v.re*w.im+v.im*w.re);
				if(square(Amp(u.re-t.re,u.im-t.im))>2e-24&&square(Amp(u.re+t.re,u.im+t.im))>2e-24) return false;
			}
		}
		return true;
	}
	// What it is if it only moves basis states, with factors: as few steps as are found. Says how much these cost, 0 if it is not that.
	// (0 as well if that is not less than `limit`.)
	uint moves(scope const(Amp)[] b,uint on,uint k,uint limit,ref QaStep[] steps){
		immutable size=1u<<on, parts=1u<<(k-on);
		uint[1<<most] to; Amp[1<<most] f;
		foreach(p;0..parts) foreach(c;0..size){
			uint found=size;
			foreach(r;0..size){
				immutable x=b[(p*size+r)*size+c], d=x.re*x.re+x.im*x.im;
				if(d<1e-24) continue;
				if(d<1-1e-12||found!=size) return 0;
				found=r; f[p<<on|r]=x;
			}
			if(found==size) return 0;
			to[p<<on|c]=found;
		}
		steps=null;
		uint cost=1;
		// The places: at most four `X` under conditions, where all of the others are, and four more for what is different for some values of them.
		uint first=0, other=parts;
		bool same(uint p,uint q){ return to[p<<on..(p<<on)+size]==to[q<<on..(q<<on)+size]; }
		foreach(p;0..parts){ bool stays=true; foreach(c;0..size) if(to[p<<on|c]!=c) stays=false; if(stays){ first=p; break; } }
		uint here=0; // (which are the other ones)
		foreach(p;0..parts) if(!same(p,first)){ if(other==parts) other=p; if(!same(p,other)) return 0; here|=1u<<p; }
		if(!places(to[first<<on..(first<<on)+size],on,(limit-1)/5,steps)) return 0;
		cost+=5*cast(uint)steps.length;
		if(here){
			uint[8] back, then;
			foreach(c;0..size) back[to[first<<on|c]]=c;
			foreach(c;0..size) then[c]=to[other<<on|back[c]];
			QaStep[] more;
			if(cost+5>=limit||!places(then[0..size],on,(limit-cost-1)/5,more)) return 0;
			uint[2][8] when; uint n;
			if(!sums(here,k-on,when,n)) return 0;
			foreach(ref w;when[0..n]) foreach(x;more){ x.mask|=cast(ubyte)(w[0]<<on); x.value|=cast(ubyte)(w[1]<<on); steps~=x; }
			cost+=5*n*cast(uint)more.length;
		}
		if(cost>=limit) return 0;
		// The factors, of what comes out: a sum of angles, each where some qubits are what they have to be. (Of a qubit, that is 0 for all of them, or 1.)
		import std.math : atan2, PI;
		immutable all=parts*size;
		ulong[1<<most] least; uint fewest=1, turned;
		foreach(x;0..all) least[x]=cast(ulong)cast(long)(atan2(f[x].im,f[x].re)/PI*0x1p63*(1-0x1p-53));
		foreach(t;0..k) for(uint x=0;x<all;x+=2u<<t) foreach(y;x..x+(1u<<t)) least[y+(1u<<t)]-=least[y];
		static uint costOf(size_t x,ulong y){ return !y||!x?0:popcnt(x)>2?3:2; }
		foreach(x,ref y;least[0..all]){ y=near(y); fewest+=costOf(x,y); }
		// (All ways to count each qubit are looked at if there are few, and else the next better one, one qubit after the other.)
		uint ifTurned(uint t){
			immutable one=1u<<t;
			uint n=1;
			for(uint x=0;x<all;x+=2*one) foreach(y;x..x+one) if(immutable z=least[y|one]){ n+=costOf(y,near(least[y]+z))+costOf(y|one,z); }else n+=costOf(y,least[y]);
			return n;
		}
		void turnOver(uint t){
			immutable one=1u<<t;
			for(uint x=0;x<all;x+=2*one) foreach(y;x..x+one) if(immutable z=least[y|one]){ least[y]=near(least[y]+z); least[y|one]=-z; }
			turned^=one;
		}
		if(k<4){
			uint best=0, cost_=fewest;
			foreach(i;1..all){ turnOver(bsf(i)); uint n=1; foreach(x,y;least[0..all]) n+=costOf(x,y); if(n<cost_){ cost_=n; best=turned; } }
			foreach(t;0..k) if((best^turned)>>t&1) turnOver(t);
			fewest=cost_;
		}else for(uint was=uint.max;fewest>1&&fewest<was;){
			was=fewest;
			foreach(t;0..k){ immutable n=ifTurned(t); if(n<fewest){ turnOver(t); fewest=n; } }
		}
		if(cost+--fewest>=limit) return 0;
		foreach(x;0..all) if(least[x]!=0){
			immutable c=turn(least[x]);
			if(!x){ immutable QaM m=[c.re,c.im, 0,0, 0,0, c.re,c.im]; steps~=QaStep(matrix(m),255,0,0); continue; }
			uint t=0;
			while(!(x>>t&1)) t++;
			immutable QaM m=turned>>t&1?[c.re,c.im, 0,0, 0,0, 1.0,0]:[1.0,0, 0,0, 0,0, c.re,c.im];
			immutable others=x&~(1u<<t);
			steps~=QaStep(matrix(m),cast(ubyte)t,cast(ubyte)others,cast(ubyte)(others&~turned));
		}
		return cost+fewest;
	}
	// Some values of up to five qubits, as an "xor" of a few "ands": which qubits, and what they have to be.
	static bool sums(uint here,uint k,ref uint[2][8] r,ref uint n){
		import core.bitop : popcnt;
		uint fewest=uint.max, best, turned;
		foreach(zero;0..1u<<k){
			uint g=0;
			foreach(x;0..1u<<k) if(here>>(x^zero)&1) g|=1u<<x;
			foreach(t;0..k) foreach(x;0..1u<<k) if((x>>t&1)&&(g>>(x&~(1u<<t))&1)) g^=1u<<x;
			if(popcnt(g)<fewest){ fewest=popcnt(g); best=g; turned=zero; }
		}
		if(fewest>r.length) return false;
		n=0;
		foreach(x;0..1u<<k) if(best>>x&1) r[n++]=[x,x&~turned];
		return true;
	}
	// Some `X` under conditions that take the basis states of `k` qubits to these places: at most four. (All that two make are written down once,
	// by where they take each state, and the others are ones that leave one of those.)
	static struct Twos{
		QaStep[] single;
		uint ones;                             // (the lowest bit of each place, of three bits for each state)
		uint[1<<11] keys; ubyte[2][1<<11] steps; ubyte[1<<11] count;
		uint after(ref const QaStep s,uint key) const {
			uint c=ones;
			foreach(b;0..3) if(s.mask>>b&1) c&=s.value>>b&1?key>>b:~(key>>b);
			return key^c<<s.target;
		}
		uint at(uint key) const { uint x=key*0x9e3779b1u>>21; while(keys[x]&&keys[x]!=key) x=(x+1)&(1u<<11)-1; return x; }
		bool put(uint key,ref QaStep[] r) const {
			immutable x=at(key);
			if(!keys[x]) return false;
			foreach(i;steps[x][0..count[x]]) r~=single[i];
			return true;
		}
	}
	Twos*[4] twos;
	bool places(const(uint)[] to,uint k,uint most,ref QaStep[] steps){
		auto t=twos[k];
		if(!t){
			twos[k]=t=new Twos;
			static immutable QaM flip=qaX;
			immutable x=matrix(flip);
			foreach_reverse(count;0..k) foreach(target;0..k) foreach(mask;0..1u<<k) if(!(mask>>target&1)&&popcnt(mask)==count) foreach(value;0..1u<<k) if(!(value&~mask))
				t.single~=QaStep(x,cast(ubyte)target,cast(ubyte)mask,cast(ubyte)value);
			uint none=0;
			foreach_reverse(c;0..1u<<k){ none=none<<3|c; t.ones=t.ones<<3|1; }
			void there(uint key,ubyte n,size_t i,size_t j){ immutable x=t.at(key); if(!t.keys[x]){ t.keys[x]=key; t.count[x]=n; t.steps[x]=[cast(ubyte)i,cast(ubyte)j]; } }
			there(none,0,0,0);
			foreach(i,ref s;t.single) there(t.after(s,none),1,i,0);
			foreach(i,ref s;t.single) foreach(j,ref u;t.single) there(t.after(u,t.after(s,none)),2,i,j);
		}
		uint key=0;
		foreach_reverse(y;to) key=key<<3|y;
		if(t.put(key,steps)) return true;
		if(most>2) foreach(ref s;t.single) if(t.put(t.after(s,key),steps)){ steps~=s; return true; }
		if(most>3) foreach(ref s;t.single){
			immutable three=t.after(s,key);
			foreach(ref u;t.single) if(t.put(t.after(u,three),steps)){ steps~=u; steps~=s; return true; }
		}
		return false;
	}
	// What it is then, in `c`.
	static void beside(scope const(Amp)[] b,Amp[] c,uint on,uint t,bool after,ulong angle){
		enum half=0.70710678118654752440;
		// (What comes after is done to the rows of a matrix, what comes before to its columns.)
		immutable one=after?1u<<on+t:1u<<t;
		immutable w=turn(angle);
		foreach(x;0..b.length) if(!(x&one)){
			immutable u=b[x], y=b[x|one], v=angle?Amp(y.re*w.re-y.im*w.im,y.re*w.im+y.im*w.re):y;
			c[x]=Amp((u.re+v.re)*half,(u.im+v.im)*half); c[x|one]=Amp((u.re-v.re)*half,(u.im-v.im)*half);
		}
	}
	// Angles are parts of the full one, in 64 bits. What is next to an eighth of it is that.
	static ulong angleOf(Amp x){ import std.math : atan2, PI; return near(cast(ulong)cast(long)(atan2(x.im,x.re)/PI*0x1p63*(1-0x1p-53))); }
	static ulong near(ulong y){ enum eighth=1UL<<61, some=1UL<<26; immutable to=(y+eighth/2)&~(eighth-1); return y-to+some<2*some?to:y; }
	static Amp turn(ulong angle){ import std.math : PI; immutable r=qaCis(cast(long)angle*0x1p-63*PI); return Amp(r.re,r.im); }
	// The best way that is found to write some gates of a group.
	QaPart[] best(const(QaStep)[] s,uint on,uint k){
		immutable n=s.length, size=1u<<on, own=size*size, all=own<<(k-on);
		static struct Part{ uint cost, next; QaStep[] steps; }
		auto parts=new Part[n+1];
		// (What has one gate that makes rows of rows, and no more, does not only move basis states.)
		size_t last=0;
		uint odd=0; // (the qubits with an odd number of these: one can have been left out)
		foreach(i;0..n) if(kinds[][s[i].m]>>16){ last=i; odd^=1u<<s[i].target; }
		immutable missed=odd;
		Amp[(8*8)<<(most-3)] room=void, room2=void;
		Amp[8*8] room3=void;
		auto b=room[0..all], c=room2[0..all], some=room3[0..own];
		void begin(Amp[] b){ b[]=Amp(0,0); foreach(x;0..b.length/size) b[x*size+(x&size-1)]=Amp(1,0); }
		void uses(size_t numbers){ immutable x=numbers/64+1; budget-=x<budget?x:budget; }
		foreach_reverse(i;0..n){
			parts[i]=Part(kindCost(matrices[][s[i].m])+parts[i+1].cost,cast(uint)i+1);
			if(!budget||wide&&!(kinds[][s[i].m]>>16)&&!((1u<<s[i].target|s[i].mask)&missed)) continue;
			bool open=false;
			uint sum=0;
			odd=0;
			// (With those that are only asked for as 0 first: that says it most of the time if it is not that. The rest comes after it, up to where it is needed.)
			begin(some);
			size_t upTo=i;
			foreach(j;i..n){
				if(wide&&j>last&&!odd) break;
				immutable kind=kinds[][s[j].m];
				if(kind>>16){
					if(!open&&j==last) break;
					open=true;
					odd^=1u<<s[j].target;
				}
				apply(some,on,matrices[][s[j].m],s[j]);
				uses(own);
				sum+=kind;
				if(j==i||!worth(sum)||wide&&(sum>>16<2||odd&odd-1)) continue;
				// (With `h` on this qubit before it, and on this one after it; or on none.)
				void looks(uint first,uint then){
					immutable least=parts[j+1].cost+(first!=uint.max?20:0)+(then!=uint.max?20:0);
					if(least>=parts[i].cost) return;
					ulong angle=0;
					if(!one(some,on,first,then,false,angle)) return;
					immutable before=then==uint.max?angle:0, after=then!=uint.max?angle:0;
					if(all>own){
						if(upTo==i) begin(b);
						uses(all*(j+1-upTo));
						foreach(ref y;s[upTo..j+1]) apply(b,on,matrices[][y.m],y);
						upTo=j+1;
						for(size_t p=own;p<all;p+=own) if(!one(b[p..p+own],on,first,then,true,angle)) return;
					}
					immutable phases=2*(angle!=0);
					if(least+phases>=parts[i].cost) return;
					const(Amp)[] all_=all>own?b:some;
					if(first!=uint.max){ beside(all_,c[0..all_.length],on,first,false,before); all_=c[0..all_.length]; }
					if(then!=uint.max){ beside(all_,c[0..all_.length],on,then,true,after); all_=c[0..all_.length]; }
					QaStep[] found;
					immutable cost=moves(all_,on,k,parts[i].cost-least-phases+1,found);
					if(!cost) return;
					// (Between two that are left, the qubit is in a superposition. If something else changes where it is 1, there are two rows of each then. Without
					// that, it can wait for the second one.)
					if(first==then&&first!=uint.max){
						uint asks=0;
						foreach(ref y;found) if(y.mask>>first&1&&!factors[][y.m]) asks++;
						if(asks&&cost-1+least+phases+25*(asks+1)>=parts[i].cost) return;
					}
					QaStep h(uint t){ return QaStep(matrix(qH),cast(ubyte)t,0,0); }
					QaStep back(ulong angle,uint t){ immutable x=turn(-angle); immutable QaM m=[1.0,0, 0,0, 0,0, x.re,x.im]; return QaStep(matrix(m),cast(ubyte)t,0,0); }
					if(first!=uint.max) found=h(first)~found;
					if(before) found=back(before,first)~found;
					if(then!=uint.max) found~=h(then);
					if(after) found~=back(after,then);
					parts[i]=Part(cost-1+least+phases,cast(uint)j+1,found);
				}
				// (What comes after the last gate that makes rows of rows is with it as a whole or not at all, if the group is a wide one.)
				immutable whole=!wide||kind>>16||j+1==n||kinds[][s[j+1].m]>>16;
				if(whole&&(!wide||!odd)) looks(uint.max,uint.max);
				if(sum>>16<3) continue;
				if(!odd){ foreach(t;0..on) looks(t,t); }
				else if(!(odd&odd-1)){ if(whole) looks(bsf(odd),uint.max); looks(uint.max,bsf(odd)); }
			}
		}
		QaPart[] r;
		for(uint i=0;i<n;i=parts[i].next) if(parts[i].next>i+1) r~=QaPart(i,parts[i].next,parts[i].steps);
		return r;
	}
	// The gates of a wide group as they are looked at: one that makes rows of rows stands after the last one that it has to come after if it closes
	// something, and before the next one that has to come after it otherwise. (What stands between them can keep from seeing what the others are.)
	void inOrder(ref Group g){
		auto s=g.s[0..g.n];
		bool touches(uint one,uint two){
			auto a=&raws[one], b=&raws[two];
			if(a.target==b.target) return true;
			foreach(x;under(*a)) if((x&~qaZero)==b.target) return true;
			if(b.n&&!qaDiag(matrices[][a.m])) foreach(x;under(*b)) if((x&~qaZero)==a.target) return true;
			return false;
		}
		foreach(i;1..s.length) if(raws[s[i]].closes){
			immutable at=s[i];
			size_t to=i;
			for(;to&&!touches(s[to-1],at);to--) s[to]=s[to-1];
			s[to]=at;
		}
		foreach_reverse(i;0..s.length) if(kinds[][raws[s[i]].m]>>16&&!raws[s[i]].closes){
			immutable at=s[i];
			size_t next=i+1;
			while(next<s.length&&!touches(s[next],at)) next++;
			if(next==s.length) continue;
			while(next>i+1&&kinds[][raws[s[next-1]].m]>>16) next--; // (several before the same one stay in their order)
			foreach(j;i..next-1) s[j]=s[j+1];
			s[next-1]=at;
		}
	}
	// What is written better as something else is that, and everything else stays in its order as far as it can.
	void writeAll(){
		if(!count) return;
		itemCount=0;
		foreach(ref g;groups[0..used]) if(g.k&&(wide?g.kinds>>16>1:worth(g.kinds)||worth(g.kinds&0xffff))){
			auto all=g.s[0..g.n];
			if(wide){
				inOrder(g);
				// (No part begins with one before the first that makes rows of rows, but on a qubit with an odd number of those.)
				uint odd=0;
				uint of(uint x){ foreach(uint j;0..g.k) if(g.q[j]==x) return 1u<<j; assert(0); }
				foreach(at;all) if(kinds[][raws[at].m]>>16) odd^=of(raws[at].target);
				for(;;all=all[1..$]){
					auto r=&raws[all[0]];
					bool begins=kinds[][r.m]>>16||odd&&(of(r.target)&odd)!=0;
					if(odd) foreach(x;under(*r)) if(of(x&~qaZero)&odd) begins=true;
					if(begins) break;
				}
			}
			uint[most] names; uint k=0;
			uint local(uint x){ foreach(uint j;0..k) if(names[j]==x) return j; names[k]=x; return k++; }
			// (The ones that are changed come first.)
			if(wide) foreach(at;all) if(raws[at].changes) local(raws[at].target);
			uint on=k;
			QaStep[many] room; uint[2*many+1] keyRoom;
			auto s=room[0..all.length]; auto key=keyRoom[0..2*all.length+1];
			foreach(j,at;all){
				auto r=&raws[at];
				s[j]=QaStep(r.m,cast(ubyte)local(r.target),0,0);
				foreach(x;under(*r)){ immutable l=local(x&~qaZero); s[j].mask|=1<<l; if(!(x&qaZero)) s[j].value|=1<<l; }
				key[2*j]=s[j].m; key[2*j+1]=s[j].target<<16|s[j].mask<<8|s[j].value;
			}
			if(!wide) on=k;
			key[$-1]=on<<8|k;
			QaPart[] parts;
			if(auto f=cast(immutable)key in known) parts=*f;
			else{ parts=best(s,on,k); if(budget||parts.length) known[key.idup]=parts; } // (What is not found can be later if there is more to spend then.)
			looked+=g.closed; helped+=parts.length!=0;
			foreach(ref x;parts){
				if(items.length<=itemCount) items.length=items.length?2*items.length:64;
				auto these=all[x.from..x.to];
				if(wide) these.sort();
				items[itemCount++]=Item(these,x.steps,names);
				foreach(at;these) raws[at].item=itemCount;
			}
		}
		if(itemCount){
			order();
			foreach(uint i;0..count){
				if(raws[i].done) continue;
				if(raws[i].item){ auto x=&items[raws[i].item-1]; if(x.done||i!=x.s[$-1]) continue; }
				need(i);
			}
		}else foreach(uint i;0..count) write(i);
		foreach(ref g;groups[0..used]) foreach(x;g.q[0..g.k]) last[x]=changed[x]=0;
		foreach(x;alone[]) last[x]=changed[x]=0;
		alone.n=0;
		touched.n=0;
		used=count=0;
		others.n=0;
		asked.n=rooms.n=0;
		measures=false;
	}
	QaList!uint alone, touched; // qubits of others
	// What each comes after.
	void order(){
		if(beforeAt.length<=count){ beforeAt.length=raws.length+1; beforeSeen.length=raws.length; }
		// (Each that has a qubit only as a condition stands at most once before one that changes it, and comes after one at most.)
		immutable all=asked.n+touched.n+count;
		if(before.a.length<2*all) before.a.length=4*all;
		if(reads.a.length<all) reads.a.length=2*all;
		before.n=reads.n=0;
		uint at;
		auto b=before.a.ptr; auto r_=reads.a.ptr;
		void on(uint x,bool changes){
			immutable was=latest.ptr[x], some=readers.ptr[x];
			if(!changes){
				if(was) b[before.n++]=was;
				r_[reads.n++]=Read(at,some);
				readers.ptr[x]=cast(uint)reads.n;
				return;
			}
			if(!some){ if(was) b[before.n++]=was; }
			else{ for(uint y=some;y;y=r_[y-1].next) b[before.n++]=r_[y-1].at+1; readers.ptr[x]=0; }
			latest.ptr[x]=at+1;
		}
		for(at=0;at<count;at++){
			auto r=&raws[at];
			beforeAt[at]=beforeSeen[at]=cast(uint)before.n;
			if(r.m!=uint.max){ on(r.target,r.changes!=0); foreach(x;under(*r)) on(x&~qaZero,false); }
			else foreach(k,x;touched.a[r.c..r.c+r.n]) on(x,k<r.changes);
		}
		beforeAt[count]=cast(uint)before.n;
		foreach(ref r;raws[0..count]){
			if(r.m!=uint.max){ latest[r.target]=readers[r.target]=0; foreach(x;under(r)) latest[x&~qaZero]=readers[x&~qaZero]=0; }
			else foreach(x;touched.a[r.c..r.c+r.n]) latest[x]=readers[x]=0;
		}
	}
	// It is written, after what has to come before it.
	QaList!uint stack;
	void need(uint i){
		bool there(uint x){ return raws[x].item?items[raws[x].item-1].done:raws[x].done; }
		if(!raws[i].item){
			bool all=true;
			foreach(b;before.a[beforeAt[i]..beforeAt[i+1]]) if(!there(b-1)){ all=false; break; }
			if(all){ write(i); return; }
		}
		stack.n=0;
		stack.put(i);
		uint missing(uint x,uint item){
			foreach(k;beforeSeen[x]..beforeAt[x+1]){ immutable b=before.a[k]; if((!item||raws[b-1].item!=item)&&!there(b-1)){ beforeSeen[x]=k; return b; } }
			beforeSeen[x]=beforeAt[x+1];
			return 0;
		}
		while(stack.n){
			immutable x=stack.a[stack.n-1], item=raws[x].item;
			if(!there(x)){
				uint b=0;
				if(item){ foreach(at;items[item-1].s) if((b=missing(at,item))!=0) break; }
				else b=missing(x,0);
				if(b){ stack.put(b-1); continue; }
				write(x);
			}
			stack.n--;
		}
	}
	void write(uint i){
		auto r=&raws[i];
		if(!r.item){
			r.done=true;
			if(r.m==uint.max){ to.put(others.a[r.target]); return; }
			if(to.n+3+r.n>to.a.length) to.a.length=2*(to.n+3+r.n);
			auto w=to.a.ptr+to.n, u=asked.a.ptr+r.c;
			w[0]=QaT.gate|r.n<<8; w[1]=r.m; w[2]=r.target;
			foreach(k;0..r.n) w[3+k]=u[k];
			to.n+=3+r.n;
			return;
		}
		auto g=&items[r.item-1];
		g.done=true;
		if(wide) written.put(cast(uint)to.n);
		scope(exit) if(wide) written.put(cast(uint)to.n);
		foreach(ref x;g.steps){
			if(x.target==255){ to.put(QaT.factor); to.put(x.m); continue; }
			uint c=0;
			foreach(l;0..most) if(x.mask>>l&1) c++;
			to.put(QaT.gate|c<<8); to.put(x.m); to.put(g.names[x.target]);
			foreach(l;0..most) if(x.mask>>l&1) to.put(g.names[l]|(x.value>>l&1?0:qaZero));
		}
	}
	ref Group another(){
		if(used==groups.length){
			immutable before=groups.length;
			groups.length=before?2*before:256;
			auto room=new uint[many*(groups.length-before)];
			foreach(k,ref g;groups[before..$]) g.s=room.ptr+many*k;
		}
		auto g=&groups[used++];
		g.k=g.on=g.own=g.n=g.kinds=g.room=0; g.closed=g.ended=false;
		return *g;
	}
	ref Raw another(uint m,uint target,uint n,uint c,uint changes){
		if(raws.length<=count) raws.length=raws.length?2*raws.length:1024;
		auto r=&raws[count++];
		*r=Raw(m,target,n,c,0,changes);
		return *r;
	}
	// Something else than a gate on up to three qubits. (`changes`: so many of the qubits, the others are only asked for.)
	void stands(const(uint)[] words,const(uint)[] qubits,bool random=false,size_t changes=size_t.max){
		if(used>=1<<14||count>=1<<16) writeAll();
		immutable from=touched.n;
		foreach(x;qubits) touched.put(x&~qaZero);
		if(random) touched.put(cast(uint)now.length);
		immutable all=touched.n-from;
		another(uint.max,cast(uint)others.n,cast(uint)all,cast(uint)from,cast(uint)(changes<all?changes:all));
		others.put(words);
		foreach(k,x;qubits) if(k<changes) if(auto l=last[x&~qaZero]) groups[l-1].ended=true;
		another();
		foreach(k,x;qubits){
			last[x&~qaZero]=used; alone.put(x&~qaZero);
			if(k<changes){ changed[x&~qaZero]=used; none(x&~qaZero); }
		}
	}
	// Of each qubit the last gate that makes rows of rows, and what is done to it after that, where all others are 0 and where they are 1. (`any`: for
	// which of the two there is one, as bits.)
	static struct Since{ QaM[2] m; uint any; }
	Since[] since;
	void none(size_t qubits){ if(since.length!=qubits) since=new Since[qubits]; else foreach(ref x;since) x.any=0; }
	void none(uint q){ since[q].any=0; }
	bool spreads;                  // one of the matrices makes rows of rows
	void allKinds(){ foreach(k;kinds[].length..matrices[].length){ kinds~=kindOf(matrices[][k]); factors~=qaDiag(matrices[][k]); if(kinds[][k]>>16) spreads=true; } }
	// A gate is next. Says whether it closes what the last such gate on its qubit began: where all others are 0, or where they are 1, both together and
	// what stands between them move basis states. (An "and" in Cliffords and Ts does that everywhere, and an exchange under conditions where they do not hold.)
	bool closes(uint m,uint target,scope const(uint)[] under){
		immutable kind=kinds[][m];
		auto s=&since[target];
		if(!(kind>>16)&&!s.any) return false;
		uint here=3; // (for which of them the conditions hold)
		foreach(x;under) here&=x&qaZero?1:2;
		auto a=&matrices[][m];
		if(kind>>16) s.any&=here;
		bool closed=false;
		foreach(v,ref b;s.m) if(here>>v&1){
			if(!(s.any>>v&1)){ if(kind>>16){ b=*a; s.any|=1u<<v; } continue; }
			if(!kind){ immutable double[4] x=b[0..4]; b[0..4]=b[4..8]; b[4..8]=x[]; continue; }
			if(factors[][m]){
				static void times(double[] x,double re,double im){
					if(re!=1||im!=0) foreach(j;0..2){ immutable y=x[2*j]; x[2*j]=y*re-x[2*j+1]*im; x[2*j+1]=y*im+x[2*j+1]*re; }
				}
				times(b[0..4],(*a)[0],(*a)[1]); times(b[4..8],(*a)[6],(*a)[7]);
				continue;
			}
			QaM r;
			foreach(i;0..2) foreach(j;0..2){
				immutable p=4*i, q=2*j;
				r[p+q]=(*a)[p]*b[q]-(*a)[p+1]*b[q+1]+(*a)[p+2]*b[4+q]-(*a)[p+3]*b[5+q];
				r[p+q+1]=(*a)[p]*b[q+1]+(*a)[p+1]*b[q]+(*a)[p+2]*b[5+q]+(*a)[p+3]*b[4+q];
			}
			if(!(kind>>16)){ b=r; continue; }
			b=*a;
			immutable same=r[0]*r[0]+r[1]*r[1]+r[6]*r[6]+r[7]*r[7], other=r[2]*r[2]+r[3]*r[3]+r[4]*r[4]+r[5]*r[5];
			if(same<1e-18||other<1e-18) closed=true;
		}
		return closed;
	}
	// Where there are such pairs in a table, with the gates that make rows of rows before and after one on the same qubit: these are the places for wide
	// groups. If there were wide ones before, only near what came of them. (By parts of the table with 16 words, with a few more before and after. Says whether there is one.)
	enum uint part=16;
	bool[] cover;                  // the parts to look at (none: all)
	QaList!uint written;           // where what comes of a group is, from and to
	static struct Spread{ uint at, before; bool closed; } // the places of the last two such gates on a qubit, plus 1, and whether they are a pair
	Spread[] spreadAt;
	bool open(const(uint)[] c,size_t qubits,bool first=true){
		allKinds();
		if(!spreads) return false;
		none(qubits);
		if(spreadAt.length!=qubits) spreadAt=new Spread[qubits]; else spreadAt[]=Spread.init;
		immutable parts=c.length/part+1, far=4*(64+2*qubits);
		if(cover.length<parts) cover=new bool[parts]; else cover[]=false;
		uint[] near; // (how many parts up to there are near something that was written)
		if(!first){
			near=new uint[parts+1];
			immutable reach=4+qubits/16;
			size_t done=0;
			for(size_t k=0;k<written.n;k+=2){
				auto from=written.a[k]/part, to=written.a[k+1]/part+reach+1;
				from=from<reach?0:cast(uint)(from-reach);
				if(from<done) from=cast(uint)done;
				if(to>parts) to=parts;
				foreach(x;from..to) near[x+1]=1;
				if(to>done) done=to;
			}
			foreach(x;0..parts) near[x+1]+=near[x];
		}
		bool any=false;
		void look(size_t from,size_t to){
			from/=part; to/=part;
			from=from<4?0:from-4;
			to=to+5<parts?to+5:parts;
			if(near.length&&near[to]==near[from]) return;
			cover[from..to]=true;
			any=true;
		}
		for(size_t p=0;p<c.length;p+=qaLength(c,p)){
			immutable n=c[p]>>8;
			switch(c[p]&255){
				case QaT.gate:{
					immutable closed=closes(c[p+1],c[p+2],c[p+3..p+3+n]);
					if(!(kinds[][c[p+1]]>>16)) break;
					auto s=&spreadAt[c[p+2]];
					if(s.at&&p-s.at>far) *s=Spread.init;
					if(closed&&s.at) look((s.before?s.before:s.at)-1,p);
					else if(s.closed) look(s.at-1,p);
					*s=Spread(cast(uint)p+1,s.at,closed&&s.at);
					break;
				}
				case QaT.swap:{
					immutable x=since[c[p+1]]; since[c[p+1]]=since[c[p+2]]; since[c[p+2]]=x;
					immutable y=spreadAt[c[p+1]]; spreadAt[c[p+1]]=spreadAt[c[p+2]]; spreadAt[c[p+2]]=y;
					break;
				}
				case QaT.call: foreach(q;c[p+3..p+3+n]){ none(q); spreadAt[q]=Spread.init; } break;
				case QaT.measure, QaT.reset: foreach(q;c[p+1..p+1+n]){ none(q); spreadAt[q]=Spread.init; } break;
				default: break;
			}
		}
		return any;
	}
	bool[size_t] targets;          // where jumps go to: there a new part begins
	// Where a short `if` ends that has nothing but gates in it. It stands in its place as something on these qubits. (0: this is not one.)
	size_t unit(size_t p){
		if((code[p]&255)!=QaT.test||code[p+6]>64) return 0;
		immutable end=p+7+code[p+6];
		for(p+=7;p<end;p+=qaLength(code,p)) if((code[p]&255)!=QaT.gate&&(code[p]&255)!=QaT.factor) return 0;
		return end;
	}
	// For each qubit of each thing in the table, where the next one is that has the qubit (0: none), and the places that no group goes beyond.
	uint[] later; QaList!uint stops; size_t stop;
	void link(size_t qubits){
		if(later.length<code.length) later=new uint[code.length]; else later[0..code.length]=0;
		auto at=new uint[qubits]; // (the last word with it, plus 1)
		stops.n=0; stop=0;
		bool within=true;
		for(uint p=0;p<code.length;){
			immutable start=p, kind=code[p]&255, n=code[p]>>8;
			if(targets.length&&p in targets) stops.put(p);
			void on(size_t from,size_t to){ foreach(w;from..to){ immutable x=code[w]&~qaZero; if(at[x]) later[at[x]-1]=start; at[x]=cast(uint)w+1; } }
			if(wide&&!cover[p/part]){ if(within) stops.put(p); within=false; p+=qaLength(code,p); continue; }
			within=true;
			if(kind==QaT.gate){ on(p+2,p+3+n); p+=3+n; continue; }
			immutable end=kind==QaT.test?unit(p):0;
			if(end) for(size_t j=p+7;j<end;j+=qaLength(code,j)){ if((code[j]&255)==QaT.gate) on(j+2,j+qaLength(code,j)); }
			else if(kind==QaT.measure||kind==QaT.reset) on(p+1,p+1+n);
			else if(kind!=QaT.factor&&kind!=QaT.toss) stops.put(p);
			p=end?cast(uint)end:p+cast(uint)qaLength(code,p);
		}
	}
	// The qubits of the gates on the qubit that the gate at `p` changes, up to the next one that makes rows of rows; none if there are too many, or it is far.
	void lookAhead(uint p,ref Room r){
		immutable room=wide?most:3, far=p+4*gap;
		while(stop<stops.n&&stops.a[stop]<=p) stop++;
		immutable limit=stop<stops.n?stops.a[stop]:cast(uint)code.length;
		uint[most] from=void; // (the last word with each of them)
		uint place(uint x){ uint at=0; while(at<r.k&&r.q[at]!=x) at++; return at; }
		bool more(uint word,bool changed,bool on){
			immutable x=code[word]&~qaZero, at=place(x);
			if(at==room) return false;
			if(at==r.k){ r.q[r.k++]=x; from[at]=word; }else if(on) from[at]=word;
			if(changed) r.on|=1u<<at;
			return true;
		}
		bool reaches(){
			immutable t=code[p+2];
			foreach(w;p+2..p+3+(code[p]>>8)) if(!more(w,w==p+2,true)) return false;
			foreach(_;0..64){
				immutable e=later[from[0]];
				if(!e||e>=limit||e>far||(code[e]&255)!=QaT.gate) return false;
				immutable end=e+3+(code[e]>>8);
				if(end>e+2+room) return false;
				// (What changes another one of them between two such gates stands between them, and is in it as well.)
				foreach(w;e+2..end){
					immutable x=code[w]&~qaZero, at=place(x);
					if(!at||at==r.k) continue;
					for(auto f=later[from[at]];f&&f<e;){
						if((code[f]&255)!=QaT.gate) return false;
						uint y=f+2;
						while((code[y]&~qaZero)!=x) y++;
						if(y==f+2&&!factors[][code[f+1]]){ r.on|=1u<<at; foreach(z;f+3..f+3+(code[f]>>8)) if(!more(z,false,false)) return false; }
						from[at]=y; f=later[y];
					}
				}
				foreach(w;e+2..end) if(!more(w,w==e+2&&!factors[][code[e+1]],true)) return false;
				if(code[e+2]==t&&kinds[][code[e+1]]>>16) return !wide||popcnt(r.on)<=3;
			}
			return false;
		}
		if(!reaches()){ r.k=0; return; }
		foreach(ref x;r.q[0..r.k]) x=now[x];
	}
	// Whether some qubits can be in a group as well, beside those that it is to have room for. (`on`: which of them are changed.)
	bool fits(ref const Group g,scope const(uint)[] q,uint on,scope const(uint)[] more=null,uint moreOn=0){
		if(!g.room&&!more.length){
			uint k=g.k, ons=g.on;
			foreach(j,x;q){
				uint at=0;
				while(at<g.k&&g.q[at]!=x) at++;
				ons|=(on>>j&1)<<(at<g.k?at:k++);
			}
			return wide?k<=most&&popcnt(ons)<=3:k<=3;
		}
		uint[4*most] all=void;
		uint n=g.k, changed=g.on;
		foreach(k,x;g.q[0..n]) all[k]=x;
		void add(scope const(uint)[] x,uint on){
			foreach(j,y;x){
				uint at=0;
				while(at<n&&all[at]!=y) at++;
				if(at==n) all[n++]=y;
				if(on>>j&1) changed|=1u<<at;
			}
		}
		add(q,on);
		if(g.room){ auto r=&rooms.a[g.room-1]; add(r.q[0..r.k],r.on); }
		if(more.length) add(more,moreOn);
		return wide?n<=most&&popcnt(changed)<=3:n<=3;
	}
	// Whether what a wide group has begun goes on with a gate that makes rows of rows, on this qubit, or (`!spreads`) with another gate that touches it: if
	// there are such gates in it, one of them has something to do with the qubit. If there are many gates in it already and nothing is left open, a
	// new group is better. And if there are none, it is if the group has qubits that the gate and what comes after it have nothing to do with.
	bool goesOn(ref const Group g,uint t,bool spreads,const Room ahead=Room.init){
		uint reached=0, own=0, odd=0, into=0, which=0;
		foreach(at;g.s[0..g.n]){
			auto r=&raws[at];
			uint on=0, from=0;
			foreach(j,x;g.q[0..g.k]){ if(x==t) which=1u<<j; if(x==r.target) on=1u<<j; foreach(u;under(*r)) if((u&~qaZero)==x) from|=1u<<j; }
			if(kinds[][r.m]>>16){ reached|=on; own|=on; odd^=on; }
			else if(!qaDiag(matrices[][r.m])){ if(from&reached) reached|=on; if(from&which) into|=on; }
		}
		if(!reached){
			if(spreads) foreach(x;g.q[0..g.k]){ bool there=x==t; foreach(y;ahead.q[0..ahead.k]) if(x==y) there=true; if(!there) return false; }
			return true;
		}
		return (reached&which||spreads&&(into&own))&&(odd||!spreads||2*g.n<many);
	}
	static void put(ref Group g,scope const(uint)[] q,uint on,uint own){
		foreach(j,x;q){
			uint at=0;
			while(at<g.k&&g.q[at]!=x) at++;
			if(at==g.k) g.q[g.k++]=x;
			if(on>>j&1) g.on|=1u<<at;
			if(own>>j&1) g.own|=1u<<at;
		}
	}
	// Whether nothing comes after what a group does. Then it can stand after all others, and what it is about to have can come after them.
	bool free(uint b){
		auto g=&groups[b-1];
		foreach(j,y;g.q[0..g.k]) if((g.on>>j&1?last[y]:changed[y])>b) return false;
		return true;
	}
	uint raised(uint b){
		another();
		auto g=&groups[b-1], r=&groups[used-1];
		auto s=r.s;
		*r=*g; g.s=s;
		g.k=g.on=g.own=g.n=g.kinds=g.room=0; g.closed=g.ended=false;
		foreach(j,y;r.q[0..r.k]){ last[y]=used; if(r.on>>j&1) changed[y]=used; }
		return used;
	}
	void add(uint p,uint n){
		if(used>=1<<14||count>=1<<16) writeAll();
		immutable m=code[p+1], at=count, kind=kinds[][m], on=factors[][m]?0:1;
		uint[most] q=void; immutable k=n+1;
		q[0]=now[code[p+2]];
		if(asked.n+n>asked.a.length) asked.a.length=2*(asked.n+n)+256;
		auto conditions=asked.a[asked.n..asked.n+n];
		foreach(j,ref x;conditions){ immutable w=code[p+3+j]; q[1+j]=now[w&~qaZero]; x=q[1+j]|(w&qaZero); }
		auto r=&another(m,q[0],n,cast(uint)asked.n,on);
		asked.n+=n;
		// The groups that it can be in: not before one that changes something that it asks for, or that asks for what it changes. Of those that touched
		// one of its qubits last, one with a gate that makes rows of rows on it is the best, then the one with the most of them, and else the later one.
		bool same=true; // (Most of the time there is one that has all of them.)
		foreach(j;1..k) if(last[q[j]]!=last[q[0]]) same=false;
		uint least=0;
		if(!same) foreach(j,x;q[0..k]){ immutable y=on>>j&1?last[x]:changed[x]; if(y>least) least=y; }
		bool can(uint b){ auto g=&groups[b-1]; return g.k&&g.n<many&&at-g.s[g.n-1]<=gap&&fits(*g,q[0..k],on); }
		uint b=0, common=0;
		void look(uint x){
			if(!x||x==b||x<least&&!free(x)) return;
			uint n=0, open=0;
			foreach(j,y;groups[x-1].q[0..groups[x-1].k]) foreach(z;q[0..k]) if(y==z){ n++; if(groups[x-1].own>>j&1) open=8; }
			n+=open;
			if((n>common||n==common&&x>b)&&can(x)){ b=x; common=n; }
		}
		uint place=0; // (of the qubit that it changes, among those of the group)
		if(same){
			if(immutable x=last[q[0]]){
				auto g=&groups[x-1];
				if(g.k&&g.n<many&&at-g.s[g.n-1]<=gap){
					while(g.q[place]!=q[0]) place++;
					if(!wide||!on||g.on>>place&1||fits(*g,q[0..k],on)) b=x;
				}
			}
		}else{ look(least); foreach(x;q[0..k]) look(last[x]); }
		// What comes up to the next gate that makes rows of rows on the same qubit is to be in one group with both, if it is on few qubits. That can
		// only be this one if no later one has touched them.
		Room ahead;
		// (It closes something here if what began it can be in the same group.)
		bool closed=false;
		immutable closing=closes(m,q[0],conditions);
		if(kind>>16){
			immutable l=last[q[0]];
			if(closing&&l&&lastSpread[q[0]]&&lastSpread[q[0]]<=at){
				immutable x=lastSpread[q[0]]-1;
				if(raws[x].m!=uint.max&&raws[x].target==q[0]&&kinds[][raws[x].m]>>16) foreach_reverse(y;groups[l-1].s[0..groups[l-1].n]) if(y==x){ closed=true; break; }
			}
			lastSpread[q[0]]=at+1;
			r.closes=closed;
			if(closed&&l==b&&groups[l-1].room&&rooms.a[groups[l-1].room-1].q[0]==q[0]) groups[l-1].room=0; // (this is that)
			else lookAhead(p,ahead);
		}
		bool here=b!=0;
		if(here&&ahead.k){
			bool with_=fits(groups[b-1],ahead.q[0..ahead.k],ahead.on);
			if(with_) foreach(j,x;ahead.q[0..ahead.k]) if((ahead.on>>j&1?last[x]:changed[x])>b){ if(free(b)) b=raised(b); else with_=false; break; }
			if(!with_){ if(wide&&closed) ahead.k=0; else here=false; } // (or what it closes is there)
		}
		if(here&&wide&&(groups[b-1].ended||kind>>16&&!closed&&!goesOn(groups[b-1],q[0],true,ahead))) here=false;
		if(here&&same&&!ahead.k){
			auto g=&groups[b-1];
			g.on|=on<<place; g.own|=(kind>>16)<<place;
			if(on) changed[q[0]]=b;
			g.s[g.n++]=at;
			g.kinds+=kind; g.closed|=closed;
			return;
		}
		if(here){
			if(b<least) b=raised(b);
			auto g=&groups[b-1];
			if(ahead.k){ rooms.put(ahead); g.room=cast(uint)rooms.n; }
			// (Another one that touched one of them, and whose qubits nothing has touched since, comes before it.)
			if(!same) foreach(x;q[0..k]) if(last[x]&&last[x]<b){
				immutable a=last[x];
				auto h=&groups[a-1];
				bool free=h.k!=0&&g.n+h.n<many;
				foreach(j,y;h.q[0..h.k]) if((h.on>>j&1?last[y]:changed[y])>a) free=false;
				if(!free||!fits(*g,q[0..k],on,h.q[0..h.k],h.on)||wide&&!goesOn(*h,x,false)) continue;
				// (Its gates and those of the other one stand in the order of the program.)
				uint i=g.n, j=h.n;
				foreach_reverse(t;0..g.n+h.n) if(j==0||i&&g.s[i-1]>h.s[j-1]){ i--; g.s[t]=g.s[i]; }else{ j--; g.s[t]=h.s[j]; }
				g.n+=h.n; g.kinds+=h.kinds; g.closed|=h.closed;
				put(*g,h.q[0..h.k],h.on,h.own);
				foreach(t,y;h.q[0..h.k]){ if(last[y]<b) last[y]=b; if(h.on>>t&1) changed[y]=b; }
				h.k=h.on=h.own=h.n=h.kinds=0; h.closed=false;
			}
			put(*g,q[0..k],on,kind>>16);
			foreach(j,x;q[0..k]){ if(last[x]<b) last[x]=b; if(on>>j&1) changed[x]=b; }
			g.s[g.n++]=at;
			g.kinds+=kind; g.closed|=closed;
			return;
		}
		auto g=&another();
		put(*g,q[0..k],on,kind>>16);
		g.kinds=kind;
		if(ahead.k){ rooms.put(ahead); g.room=cast(uint)rooms.n; }
		g.s[g.n++]=at;
		foreach(j,x;q[0..k]){ last[x]=used; if(on>>j&1) changed[x]=used; }
	}
	void drop(uint[] qubits){
		auto w=new uint[qubits.length+1];
		w[0]=QaT.drop|cast(uint)qubits.length<<8;
		foreach(k,q;qubits) w[k+1]=now[q];
		stands(w,w[1..$],true);
	}
	// After which place of a table a qubit is not used any more. (Used in a loop is used up to its end.)
	static size_t[] lastUses(const(uint)[] c,size_t qubits){
		auto r=new size_t[qubits];
		for(size_t p=0;p<c.length;){
			immutable n=c[p]>>8;
			const(uint)[] on;
			size_t l;
			switch(c[p]&255){
				case QaT.gate: l=3+n; on=c[p+2..p+l]; break;
				case QaT.factor, QaT.toss: l=2; break;
				case QaT.swap: l=3; on=c[p+1..p+l]; break;
				case QaT.call: l=3+n; on=c[p+3..p+l]; break;
				// (One that is measured last is known, and need not be let go.)
				case QaT.measure: l=1+2*n; foreach(q;c[p+1..p+1+n]) r[q]=size_t.max; break;
				case QaT.reset: l=1+n; on=c[p+1..p+l]; break;
				case QaT.test: l=7; break;
				case QaT.jump:
					l=2;
					if(cast(int)c[p+1]<0){ immutable target=p+l+cast(int)c[p+1]; foreach(ref x;r) if(x>target) x=p+l; }
					break;
				case QaT.set: l=6; break;
				default: l=1; break;
			}
			p+=l;
			foreach(q;on) r[q&~qaZero]=p;
		}
		return r;
	}
	// The definitions that a table calls.
	void called(const(uint)[] c){
		for(size_t p=0;p<c.length;p+=qaLength(c,p)) if((c[p]&255)==QaT.call){
			immutable key=c[p+1]|cast(ulong)c[p+2]<<32;
			if(key !in qaCalledParts) qaCalledParts[key]=fuse(qaCalled[c[p+1]..c[p+2]],c[p]>>8);
		}
	}
	// The table with groups on three qubits first, and then wide ones, as long as something comes of it: an "and" of many is made of others.
	const(uint)[] together(const(uint)[] c,size_t qubits){
		c=fuse(c,qubits);
		foreach(k;0..16){
			// (What is made of others that are made of others needs one pass for each. After a few, only as long as there is something in many places.)
			if(k>3&&helped*4096UL<c.length||!open(c,qubits,!k)) break;
			if(!k) budget+=(1<<14)+c.length/2; else if(2*helped>=looked) budget+=1<<14;
			c=fuse(c,qubits,false,true,!k);
			if(!helped) break;
		}
		return c;
	}
	// The table with its gates put together, without a change of what it does.
	// (`drops`: the qubits are not looked at after it. So each is let go after what is done to it last.)
	const(uint)[] fuse(const(uint)[] c,size_t qubits,bool drops=false,bool wide=false,bool first=false){
		this.wide=wide; looked=helped=0;
		allKinds();
		written.n=0;
		to=typeof(to).init; to.a=new uint[c.length+64];
		code=c;
		last=new uint[qubits]; changed=new uint[qubits];
		lastSpread=new uint[qubits];
		latest=new uint[qubits+1]; readers=new uint[qubits+1];
		now=new uint[qubits];
		none(qubits);
		foreach(k,ref x;now) x=cast(uint)k;
		moved=false;
		gap=64+2*cast(uint)qubits;
		// (The lengths of jumps are those of the new table.)
		targets=null;
		static struct Jump{ size_t at, from, target; }
		Jump[] jumps;
		size_t[size_t] placeOf;
		for(size_t p=0;p<c.length;p+=qaLength(c,p)) if((c[p]&255)==QaT.jump||(c[p]&255)==QaT.test&&!unit(p)){ immutable next=p+qaLength(c,p); targets[next+c[next-1]]=true; }
		uint[][size_t] letGo; // where which qubits are let go
		if(drops) foreach(q,at;lastUses(c,qubits)) if(at&&at!=size_t.max) letGo[at]~=cast(uint)q;
		void end(){
			writeAll();
			if(!moved) return;
			// (The exchanges: each qubit is where it is meant to be.)
			foreach(uint k;0..cast(uint)now.length) while(now[k]!=k){
				// What `k` names is at `now[k]`.
				immutable j=now[k];
				to.put(QaT.swap); to.put(j); to.put(now[j]);
				immutable t=now[j];
				now[j]=j; now[k]=t;
			}
			moved=false;
		}
		if(spreads) link(qubits);
		bool within=true; // (a part to look at)
		for(uint p=0;p<c.length;){
			if(wide&&!cover[p/part]){
				if(within){ end(); within=false; }
				immutable kind=c[p]&255;
				if(kind!=QaT.jump&&(kind!=QaT.test||unit(p))){
					if(targets.length&&p in targets) placeOf[p]=to[].length;
					immutable next=kind==QaT.test?unit(p):p+qaLength(c,p);
					to.put(c[p..next]);
					p=cast(uint)next;
					continue;
				}
			}else within=true;
			// (Where nothing comes of the first few, the others are not looked at. But if there was something before, it is further on now.)
			if(first&&!helped&&count>=4096){ writeAll(); if(looked>=64&&!helped) return c; }
			if(targets.length&&p in targets){ end(); placeOf[p]=to[].length; }
			if(letGo.length) if(auto g=p in letGo) drop(*g);
			immutable n=c[p]>>8;
			switch(c[p]&255){
				case QaT.gate:
					if(n>=(wide?most:3)){
						auto w=c[p..p+3+n].dup;
						foreach(ref x;w[2..$]) x=now[x&~qaZero]|(x&qaZero);
						stands(w,w[2..$],false,qaDiag(matrices[][w[1]])?0:1);
					}else add(p,n);
					p+=3+n;
					break;
				case QaT.factor: to.put(c[p..p+2]); p+=2; break;
				case QaT.swap: { immutable t=now[c[p+1]]; now[c[p+1]]=now[c[p+2]]; now[c[p+2]]=t; moved=true; p+=3; break; }
				case QaT.call:{
					auto w=c[p..p+3+n].dup;
					foreach(ref x;w[3..$]) x=now[x];
					stands(w,w[3..$]);
					p+=3+n;
					break;
				}
				case QaT.measure:{
					auto w=c[p..p+1+2*n].dup;
					foreach(ref x;w[1..1+n]) x=now[x];
					stands(w,w[1..1+n],true);
					measures=true;
					p+=1+2*n;
					break;
				}
				case QaT.reset:{
					auto w=c[p..p+1+n].dup;
					foreach(ref x;w[1..$]) x=now[x];
					stands(w,w[1..$],true);
					p+=1+n;
					break;
				}
				case QaT.test:
					if(immutable next=unit(p)){
						auto w=c[p..next].dup;
						uint[] on;
						for(size_t j=7;j<w.length;j+=qaLength(w,j)) if((w[j]&255)==QaT.gate) foreach(ref x;w[j+2..j+qaLength(w,j)]){
							import std.algorithm : canFind;
							x=now[x&~qaZero]|(x&qaZero);
							if(!on.canFind(x&~qaZero)) on~=x&~qaZero;
						}
						stands(w,on,true);
						measures=true;
						for(size_t j=p+7;j<next;j+=qaLength(c,j)) if(auto g=j in letGo) drop(*g);
						p=cast(uint)next;
						break;
					}
					end(); to.put(c[p..p+7]); p+=7; jumps~=Jump(to[].length-1,to[].length,p+c[p-1]); break;
				case QaT.jump: end(); to.put(c[p..p+2]); p+=2; jumps~=Jump(to[].length-1,to[].length,p+c[p-1]); break;
				case QaT.toss: stands(c[p..p+2],null,true); measures=true; p+=2; break;
				// (A bit can be one that something was measured into before.)
				case QaT.set: if(measures) end(); to.put(c[p..p+6]); p+=6; break;
				default: end(); to.put(c[p]); p++; break;
			}
		}
		if(auto g=c.length in letGo) drop(*g);
		end();
		if(!helped&&!letGo.length) return c;
		placeOf[c.length]=to[].length;
		foreach(ref j;jumps) to[][j.at]=cast(uint)(placeOf[j.target]-j.from);
		return to[];
	}
}
// ---- Measurements that take something back ----
// What was computed into a qubit can be taken back without the gates that computed it: by `h` on the qubit and a measurement, and if
// the outcome is 1, by a sign where the qubit was 1. For an "and" that is a sign under conditions, and `hqir --qasm --use-mbu`
// writes it. To do it as it stands there makes two rows of each, and half of them go again. But if other qubits say what this
// one is, the outcome is a coin that has nothing to do with the state. So then `X` under conditions makes the qubit 0, which waits as
// any other `X` does, the coin is tossed, and what is left to be done if it is 1 is only kept in mind: a sign, and `X` on the
// qubit. The next things that the program does if the bit is 1 are the same as a rule, and nothing is left.
// For that, each qubit has a number for what it is in a row, as a function of what the superpositions are over: a gate that makes
// rows of rows makes a variable, and `X` under conditions an "xor" with the "and" of these. A number is 0 or 1 for what is that
// in all rows, and else twice the number of the function, plus 1 for what is 1 where that is 0. Two qubits with the same number
// are the same in all rows.
struct QaTaker{
	QaFuser* of;                   // (which has the matrices)
	uint taken;                    // how many measurements are done in this way
	uint[] what;                   // of each qubit
	QaList!(uint[2]) functions;    // by number: of an "and" the smaller one first, of an "xor" the larger one, and 0 and 0 for a variable
	QaList!uint first;             // by number: a qubit that is that, or that is 1 where that is 0, plus 1;
	uint[] after, before;          // and of each qubit the next such one, and the one before
	uint[] numberAt;               // of the functions, by what they are made of
	uint made(uint a,uint b){ functions.put([a,b]); first.put(0u); return 2*cast(uint)(functions.n-1); }
	uint variable(){ return made(0,0); }
	uint function_(uint a,uint b){
		size_t place(uint a,uint b){ return cast(size_t)((cast(ulong)a<<32|b)*0x9e37_79b9_7f4a_7c15>>32)&numberAt.length-1; }
		if(numberAt.length<=2*functions.n){
			numberAt=new uint[numberAt.length?2*numberAt.length:1024];
			foreach(k,f;functions[]) if(f[0]!=f[1]){ auto p=place(f[0],f[1]); while(numberAt[p]) p=p+1&numberAt.length-1; numberAt[p]=cast(uint)k; }
		}
		auto p=place(a,b);
		for(;numberAt[p];p=p+1&numberAt.length-1) if(functions.a[numberAt[p]]==[a,b]) return 2*numberAt[p];
		immutable r=made(a,b);
		numberAt[p]=r/2;
		return r;
	}
	bool isAnd(uint a){ immutable f=functions.a[a>>1]; return f[0]<f[1]; }
	bool isXor(uint a){ immutable f=functions.a[a>>1]; return f[0]>f[1]; }
	uint deep, steps;              // (What takes long to make simpler is left as it is.)
	bool simplifies(){ if(!deep) steps=0; return ++steps<=64; }
	uint both(uint a,uint b){
		if(a==b) return a;
		if(a>b){ immutable x=a; a=b; b=x; }
		if(a<2) return a?b:0;
		if(a==(b^1)) return 0;
		if(simplifies()){
			deep++;
			scope(exit) deep--;
			immutable x=where(a,b,3);
			if(x!=b) return both(a,x);
			immutable y=where(b,a,3);
			if(y!=a) return both(y,b);
		}
		return function_(a,b);
	}
	// What b is where a is 1.
	uint where(uint a,uint b,uint depth){
		if(a>>1==b>>1) return a==b;
		immutable f=functions.a[b>>1];
		if(!depth||f[0]==f[1]) return b;
		immutable x=where(a,f[0],depth-1), y=where(a,f[1],depth-1);
		return x==f[0]&&y==f[1]?b:(f[0]<f[1]?both(x,y):either(x,y))^b&1;
	}
	uint either(uint a,uint b){
		immutable n=(a^b)&1;
		a&=~1u; b&=~1u;
		if(a==b) return n;
		if(!a||!b) return a|b|n;
		if(simplifies()){
			deep++;
			scope(exit) deep--;
			auto r=joined(a,b,3);
			if(r==uint.max) r=joined(b,a,3);
			if(r!=uint.max) return r^n;
		}
		return (a>b?function_(a,b):function_(b,a))^n;
	}
	// a xor b as something simpler, if one is a part of the other, or both are 0 where the same thing is.
	uint joined(uint a,uint b,uint depth){
		if(a==b) return 0;
		immutable f=functions.a[a>>1], g=functions.a[b>>1];
		if(isAnd(a)){
			// (`x and y` xor x is `x and not y`, and `x and y` xor `x and z` is `x and (y xor z)`.)
			foreach(k;0..2) if(f[k]>>1==b>>1) return both(f[k],f[1-k]^1)^f[k]&1;
			if(isAnd(b)) foreach(k;0..2) foreach(l;0..2) if(f[k]==g[l]) return both(f[k],either(f[1-k],g[1-l]));
		}else if(depth&&isXor(a)) foreach(k;0..2){
			immutable r=joined(f[k],b,depth-1);
			if(r!=uint.max) return either(f[1-k],r);
		}
		return uint.max;
	}
	void becomes(uint q,uint w){
		immutable was=what[q]>>1, now=w>>1;
		what[q]=w;
		if(was==now) return;
		if(was){
			if(before[q]) after[before[q]-1]=after[q]; else first.a[was]=after[q];
			if(after[q]) before[after[q]-1]=before[q];
		}
		before[q]=after[q]=0;
		if(now){
			after[q]=first.a[now];
			if(after[q]) before[after[q]-1]=q+1;
			first.a[now]=q+1;
		}
	}
	// Whether some conditions hold: the "and" of what they are, in an order of their own.
	uint holds(scope const(uint)[] under){
		uint[8] room;
		auto w=under.length<=room.length?room[0..under.length]:new uint[under.length];
		foreach(k,u;under){
			immutable x=what[u&~qaZero]^((u&qaZero)!=0);
			size_t at=k;
			for(;at&&w[at-1]>x;at--) w[at]=w[at-1];
			w[at]=x;
		}
		uint c=1;
		foreach(x;w) c=both(c,x);
		return c;
	}
	// What qubits say: an "xor" of "ands" of them, and of their negations.
	static struct Product{
		uint n; uint[6] on;
		// (In an order of their own. 0: it never holds, 1: it is done, 2: there are too many.)
		int put(uint u){
			uint at=n;
			for(;at&&(on[at-1]&~qaZero)>=(u&~qaZero);at--) if((on[at-1]&~qaZero)==(u&~qaZero)) return on[at-1]==u;
			if(n==on.length) return 2;
			foreach_reverse(k;at..n) on[k+1]=on[k];
			on[at]=u; n++;
			return 1;
		}
	}
	static struct Sum{
		uint n; Product[8] a;
		bool put(ref const Product x){
			foreach(k,ref y;a[0..n]) if(x.on[0..x.n]==y.on[0..y.n]){ a[k]=a[--n]; return true; }
			if(n==a.length) return false;
			a[n++]=x;
			return true;
		}
		bool uses(uint q) const { foreach(ref x;a[0..n]) foreach(u;x.on[0..x.n]) if((u&~qaZero)==q) return true; return false; }
	}
	enum uint nobody=uint.max-1;
	// How the qubits other than q say what this is. False if that is not found, or is long.
	bool says(uint w,uint q,ref Sum s){ uint looks=64; return says(w,q,s,looks); }
	bool says(uint w,uint q,ref Sum s,ref uint looks){
		if(!w) return true;
		if(!looks) return false;
		looks--;
		Product one;
		if(w==1) return s.put(one);
		uint p=first.a[w>>1];
		if(p==q+1) p=after[q];
		if(p){ one.put(what[p-1]==w?p-1:p-1|qaZero); return s.put(one); }
		if(w&1&&!s.put(one)) return false;
		immutable f=functions.a[w>>1];
		if(f[0]==f[1]) return false;
		if(f[0]>f[1]) return says(f[0],q,s,looks)&&says(f[1],q,s,looks);
		Sum a, b;
		if(!says(f[0],q,a,looks)||!says(f[1],q,b,looks)) return false;
		foreach(ref x;a.a[0..a.n]) product: foreach(ref y;b.a[0..b.n]){
			one=x;
			foreach(u;y.on[0..y.n]){ immutable r=one.put(u); if(!r) continue product; if(r>1) return false; }
			if(!s.put(one)) return false;
		}
		return true;
	}
	// What is left to be done if a bit is 1: a sign where this is 1, and `X` on these.
	static struct Owed{ uint bit, sign; Sum terms; uint[] turned; }
	Owed[4] owed; uint owes;
	QaList!uint to;
	void turn(uint q,scope const(uint)[] on){
		static immutable QaM flip=qaX;
		to.put(QaT.gate|cast(uint)on.length<<8); to.put(of.matrix(flip)); to.put(q); to.put(on);
	}
	void sign(ref const Product x){
		static immutable QaM all=[-1,0, 0,0, 0,0, -1,0], one=[1,0, 0,0, 0,0, -1,0], zero=[-1,0, 0,0, 0,0, 1,0];
		if(!x.n){ to.put(QaT.factor); to.put(of.matrix(all)); return; }
		to.put(QaT.gate|(x.n-1)<<8); to.put(x.on[0]&qaZero?of.matrix(zero):of.matrix(one)); to.put(x.on[0]&~qaZero); to.put(x.on[1..x.n]);
	}
	void pay(uint k){
		auto x=owed[k];
		owed[k]=owed[--owes];
		if(!x.terms.n&&!x.turned.length) return;
		immutable at=to.n, one=1UL<<(x.bit&63);
		to.put([QaT.test,x.bit>>6,cast(uint)one,cast(uint)(one>>32),cast(uint)one,cast(uint)(one>>32),0]);
		foreach(ref y;x.terms.a[0..x.terms.n]) sign(y);
		foreach(q;x.turned){ turn(q,null); becomes(q,either(what[q],bitIs[x.bit])); }
		to.a[at+6]=cast(uint)(to.n-at-7);
	}
	static bool isTurned(ref const Owed x,uint q){ foreach(y;x.turned) if(y==q) return true; return false; }
	// A qubit has to be what the program says.
	void asks(uint q){ for(uint k=0;k<owes;) if(isTurned(owed[k],q)) pay(k); else k++; }
	// Qubits are going to be something else. (A sign that is not known without what they were is written before that.)
	void changes(uint q,uint w){ changes((&q)[0..1],(&w)[0..1]); }
	void changes(scope const(uint)[] list,scope const(uint)[] now){
		uint used=0;
		foreach(k,ref x;owed[0..owes]) foreach(q;list) if(x.terms.uses(q)) used|=1u<<k;
		if(used){
			uint[8] room;
			auto was=list.length<=room.length?room[0..list.length]:new uint[list.length];
			foreach(k,q;list) was[k]=what[q];
			foreach(k,q;list) becomes(q,now[k]);
			uint lost=0;
			foreach(k,ref x;owed[0..owes]) if(used>>k&1){ Sum s; if(says(x.sign,nobody,s)) x.terms=s; else lost|=1u<<k; }
			if(lost){
				foreach(k,q;list) becomes(q,was[k]);
				foreach_reverse(k;0..owes) if(lost>>k&1) pay(k);
			}
		}
		foreach(k,q;list) becomes(q,now[k]);
	}
	uint[uint] bitIs;              // what was measured into a bit
	void bitChanges(uint bit){ for(uint k=0;k<owes;) if(owed[k].bit==bit) pay(k); else k++; }
	// A gate that makes rows of rows waits for what comes next on its qubit.
	uint[] held;                   // (its matrix, plus 1)
	QaList!uint holding;
	void out_(uint q){
		if(!held[q]) return;
		immutable m=held[q]-1;
		held[q]=0;
		changes(q,variable());
		to.put(QaT.gate); to.put(m); to.put(q);
	}
	void settle(){
		foreach(q;holding[]) out_(q);
		holding.n=0;
		while(owes) pay(owes-1);
	}
	// A matrix that makes a coin of 0 and of 1, and the sign if that is 1 and this was 1: `h`, up to a factor.
	static bool coin(ref const QaM m){
		import std.math : abs;
		foreach(k;0..2) if(abs(m[k]-m[2+k])>1e-12||abs(m[k]-m[4+k])>1e-12||abs(m[k]+m[6+k])>1e-12) return false;
		return true;
	}
	bool moves(uint m){ return qaDiag(of.matrices[][m])||qaAnti(of.matrices[][m]); }
	// Whether a table can have such measurements: a gate that makes rows of rows was the last one on the qubit, and what is found decides something later.
	bool any(const(uint)[] c,size_t qubits){
		auto last=new bool[qubits];
		bool[uint] found;
		for(size_t p=0;p<c.length;p+=qaLength(c,p)){
			immutable n=c[p]>>8;
			switch(c[p]&255){
				case QaT.gate: foreach(u;c[p+3..p+3+n]) last[u&~qaZero]=false; last[c[p+2]]=!n&&!moves(c[p+1]); break;
				case QaT.swap: last[c[p+1]]=last[c[p+2]]=false; break;
				case QaT.call: foreach(q;c[p+3..p+3+n]) last[q]=false; break;
				case QaT.measure: foreach(j;0..n){ if(last[c[p+1+j]]&&c[p+1+n+j]!=uint.max) found[c[p+1+n+j]]=true; last[c[p+1+j]]=false; } break;
				case QaT.reset, QaT.drop: foreach(q;c[p+1..p+1+n]) last[q]=false; break;
				case QaT.test:
					if(!found.length) break;
					immutable mask=c[p+2]|cast(ulong)c[p+3]<<32;
					foreach(b;0..64) if(mask>>b&1&&c[p+1]*64+b in found) return true;
					break;
				default: break;
			}
		}
		return false;
	}
	// Measures a qubit after such a gate if others say what it is. Says whether.
	bool takes(uint q,uint bit){
		if(!held[q]||bit==uint.max||!coin(of.matrices[][held[q]-1])) return false;
		Sum s;
		immutable w=what[q];
		if(!says(w,q,s)) return false;
		if(owes==owed.length) pay(0);
		bitChanges(bit);
		changes(q,0);
		foreach(ref x;s.a[0..s.n]) turn(q,x.on[0..x.n]);
		// (The factor that it has.)
		auto h=of.matrices[][held[q]-1];
		held[q]=0;
		foreach(ref x;h[0..2]) x*=1.41421356237309504880;
		immutable QaM f=qaClean([h[0],h[1], 0,0, 0,0, h[0],h[1]]);
		if(f!=qaOneM){ to.put(QaT.factor); to.put(of.matrix(f)); }
		to.put(QaT.toss); to.put(bit);
		bitIs[bit]=variable();
		owed[owes++]=Owed(bit,w,s,[q]);
		taken++;
		return true;
	}
	// What the program does if a bit is 1 can be what is left to be done then, or some of it. Says whether, and does it.
	bool settles(uint bit,const(uint)[] c){
		uint k=0;
		while(k<owes&&owed[k].bit!=bit) k++;
		if(k==owes) return false;
		auto x=owed[k];
		x.turned=x.turned.dup;
		for(size_t p=0;p<c.length;p+=qaLength(c,p)){
			immutable n=c[p]>>8;
			immutable m=of.matrices[][c[p+1]];
			if((c[p]&255)==QaT.factor){
				if(m[1]!=0||m[0]!=1&&m[0]!=-1) return false;
				if(m[0]<0) x.sign=either(x.sign,1);
				continue;
			}
			if(m==qaX&&!n){
				size_t j=0;
				while(j<x.turned.length&&x.turned[j]!=c[p+2]) j++;
				if(j==x.turned.length) return false;
				x.turned[j]=x.turned[$-1]; x.turned=x.turned[0..$-1];
				continue;
			}
			if(!qaDiag(m)||m[1]!=0||m[7]!=0||m[0]!=1&&m[0]!=-1||m[6]!=1&&m[6]!=-1) return false;
			uint[7] on;
			if(n>=on.length) return false;
			on[0]=c[p+2]; on[1..1+n]=c[p+3..p+3+n];
			foreach(u;on[0..1+n]) foreach(ref y;owed[0..owes]) if(isTurned(y,u&~qaZero)) return false;
			if(m[6]<0) x.sign=either(x.sign,holds(on[0..1+n]));
			on[0]|=qaZero;
			if(m[0]<0) x.sign=either(x.sign,holds(on[0..1+n]));
		}
		x.terms=Sum.init;
		if(!says(x.sign,nobody,x.terms)) return false;
		if(x.terms.n||x.turned.length) owed[k]=x; else owed[k]=owed[--owes];
		return true;
	}
	// The table with these done in that way. (`begins`: all qubits are 0 before it.)
	const(uint)[] take(const(uint)[] c,size_t qubits,bool begins){
		import core.bitop : bsf, popcnt;
		what=new uint[qubits]; after=new uint[qubits]; before=new uint[qubits]; held=new uint[qubits];
		made(0,0);
		if(!begins) foreach(uint q;0..cast(uint)qubits) becomes(q,variable());
		to.a=new uint[c.length+64];
		// Where jumps go to: where the first one is, how many there are, and where that is in the new table. (There are none back: loops are D.)
		static struct Place{ size_t from; uint count; size_t now; }
		Place[size_t] places;
		static struct Jump{ size_t at, from, target; }
		Jump[] jumped;
		for(size_t p=0;p<c.length;p+=qaLength(c,p)) if((c[p]&255)==QaT.test||(c[p]&255)==QaT.jump){
			immutable next=p+qaLength(c,p), target=next+cast(int)c[next-1];
			if(target<next) return c;
			if(auto x=target in places) x.count++; else places[target]=Place(p,1);
		}
		// A part of the table may be done, or not.
		void unknown(size_t from,size_t end){
			for(size_t p=from;p<end;p+=qaLength(c,p)){
				immutable n=c[p]>>8;
				switch(c[p]&255){
					case QaT.gate: if(!qaDiag(of.matrices[][c[p+1]])) becomes(c[p+2],variable()); break;
					case QaT.swap: becomes(c[p+1],variable()); becomes(c[p+2],variable()); break;
					case QaT.call: foreach(q;c[p+3..p+3+n]) becomes(q,variable()); break;
					case QaT.reset: foreach(q;c[p+1..p+1+n]) becomes(q,variable()); break;
					default: break;
				}
			}
			bitIs=null;
		}
		uint[] on, into;
		void several(uint k){ if(!on.length) return; to.put(k|cast(uint)on.length<<8); to.put(on); to.put(into); on=into=null; }
		for(size_t p=0;p<c.length;){
			if(auto x=p in places) if(x.count){ settle(); x.now=to.n; unknown(x.from,p); }
			immutable l=qaLength(c,p), n=c[p]>>8;
			auto w=c[p..p+l];
			p+=l;
			switch(w[0]&255){
				case QaT.gate:{
					immutable q=w[2];
					uint m=w[1];
					foreach(u;w[3..$]){ out_(u&~qaZero); asks(u&~qaZero); }
					asks(q);
					if(!n&&held[q]){
						// (One after the other on one qubit is one.)
						immutable QaM x=qaMul(of.matrices[][m],of.matrices[][held[q]-1]);
						held[q]=0;
						if(x==qaOneM) continue;
						m=of.matrix(x);
						w=[QaT.gate,m,q];
					}
					out_(q);
					if(qaDiag(of.matrices[][m])) break;
					if(qaAnti(of.matrices[][m])){
						immutable h=holds(w[3..$]);
						if(!h) continue; // (it is never done)
						changes(q,either(what[q],h));
						break;
					}
					if(n){ changes(q,variable()); break; }
					held[q]=m+1; holding.put(q);
					continue;
				}
				case QaT.swap:{
					immutable a=w[1], b=w[2];
					out_(a); out_(b); asks(a); asks(b);
					uint[2] x=[what[b],what[a]];
					changes(w[1..3],x[]);
					break;
				}
				case QaT.call:{
					auto x=new uint[n];
					foreach(q;w[3..$]){ out_(q); asks(q); }
					foreach(ref y;x) y=variable();
					changes(w[3..$],x);
					break;
				}
				case QaT.measure:
					foreach(j;0..n){
						immutable q=w[1+j], bit=w[1+n+j];
						if(takes(q,bit)) continue;
						out_(q); asks(q);
						if(bit!=uint.max){ bitChanges(bit); bitIs[bit]=what[q]; }
						on~=q; into~=bit;
					}
					several(QaT.measure);
					continue;
				case QaT.reset:
					foreach(q;w[1..$]){
						foreach(ref x;owed[0..owes]) foreach(j,y;x.turned) if(y==q){ x.turned=x.turned[0..j]~x.turned[j+1..$]; break; }
						out_(q);
						if(!what[q]) continue; // (it is that)
						changes(q,0);
						on~=q;
					}
					several(QaT.reset);
					continue;
				case QaT.test:{
					immutable mask=w[2]|cast(ulong)w[3]<<32, value=w[4]|cast(ulong)w[5]<<32;
					immutable target=p+cast(int)w[6];
					// What only moves basis states, with factors, is no end for what stands before it.
					bool plain=popcnt(mask)==1&&!(value&~mask);
					if(plain) for(size_t j=p;j<target;j+=qaLength(c,j)){
						if(auto x=j in places) if(x.count) plain=false;
						if((c[j]&255)==QaT.gate?!moves(c[j+1]):(c[j]&255)!=QaT.factor) plain=false;
						if(!plain) break;
					}
					if(!plain){
						settle();
						to.put(w);
						jumped~=Jump(to.n-1,to.n,target);
						continue;
					}
					immutable bit=w[1]*64+bsf(mask);
					immutable bool one=(value!=0)!=(n!=0);
					auto inner=c[p..target];
					uint[] all, turns;
					for(size_t j=0;j<inner.length;j+=qaLength(inner,j)) if((inner[j]&255)==QaT.gate){
						foreach(u;inner[j+2..j+qaLength(inner,j)]) all~=u&~qaZero;
						if(!qaDiag(of.matrices[][inner[j+1]])) turns~=inner[j+2];
					}
					foreach(q;all) out_(q);
					places[target].count--;
					p=target;
					if(one&&settles(bit,inner)) continue;
					bitChanges(bit);
					foreach(q;all) asks(q);
					foreach(q;turns) for(uint k=0;k<owes;) if(owed[k].terms.uses(q)) pay(k); else k++;
					if(bit !in bitIs) bitIs[bit]=variable();
					immutable then=bitIs[bit]^!one;
					for(size_t j=0;j<inner.length;j+=qaLength(inner,j)) if((inner[j]&255)==QaT.gate&&!qaDiag(of.matrices[][inner[j+1]])){
						immutable q=inner[j+2];
						becomes(q,either(what[q],both(then,holds(inner[j+3..j+qaLength(inner,j)]))));
					}
					to.put(w); to.put(inner);
					continue;
				}
				case QaT.jump:
					settle();
					to.put(w);
					jumped~=Jump(to.n-1,to.n,p+cast(int)w[1]);
					continue;
				case QaT.set:
					foreach(uint b;0..64) if(w[2+b/32]>>(b&31)&1){ bitChanges(w[1]*64+b); bitIs[w[1]*64+b]=w[4+b/32]>>(b&31)&1; }
					break;
				case QaT.factor: break;
				default: settle(); break;
			}
			to.put(w);
		}
		settle();
		if(!taken) return c;
		if(auto x=c.length in places) x.now=to.n;
		foreach(ref j;jumped) to.a[j.at]=cast(uint)(places[j.target].now-j.from);
		return to[];
	}
}
// The table before it runs, the first time.
__gshared bool qaFused;
void qaFuse(){
	import core.stdc.stdlib : getenv;
	if(qaFused) return;
	qaFused=true;
	auto e=getenv("SLQ_QASM_FUSE");
	if(e is null||e[0]!='0'){
		QaFuser f;
		f.matrices~=cast(QaM[])qaMatrices;
		foreach(k,ref m;f.matrices[]) f.matrixAt[m]=cast(uint)k;
		foreach(x;qaPieces) f.budget+=x.length;
		f.budget=f.budget+4096<1<<21?f.budget+4096:1<<21; // (about as many as there are gates, three or four times)
		foreach(ref x;qaPieces){
			QaTaker taker;
			taker.of=&f;
			x=f.together(x,qaQubits);
			// (What the groups do has to be known for that. And without the tests there can be more of them.)
			if(f.spreads&&taker.any(x,qaQubits)){
				x=taker.take(x,qaQubits,qaAllTable);
				if(taker.taken&&f.open(x,qaQubits)) x=f.together(x,qaQubits);
			}
			if(qaOnlyBits) x=f.fuse(x,qaQubits,true);
		}
		// (And the gates that the program defines, which the table calls.)
		qaCalledParts=null;
		foreach(x;qaPieces) f.called(x);
		qaMatrices=f.matrices[];
	}
	if(getenv("SLQ_QASM_SHOW")) foreach(x;qaPieces) qaShowTable(x);
}
__gshared const(uint)[][ulong] qaCalledParts; // the gates that the program defines, by where they stood
// (For work on it: the table as text.)
void qaShowTable(const(uint)[] c){
	for(size_t p=0;p<c.length;){
		immutable n=c[p]>>8;
		size_t l;
		string name;
		switch(c[p]&255){
			case QaT.gate: l=3+n; name="gate"; break; case QaT.factor: l=2; name="factor"; break; case QaT.swap: l=3; name="swap"; break; case QaT.call: l=3+n; name="call"; break;
			case QaT.measure: l=1+2*n; name="measure"; break; case QaT.reset: l=1+n; name="reset"; break; case QaT.drop: l=1+n; name="drop"; break; case QaT.test: l=7; name="test"; break; case QaT.jump: l=2; name="jump"; break;
			case QaT.set: l=6; name="set"; break; case QaT.toss: l=2; name="toss"; break; default: l=1; name="end"; break;
		}
		fprintf(stderr,"%s",(name~"\0").ptr);
		foreach(x;c[p+1..p+l]) if(x&qaZero) fprintf(stderr," !%u",x&~qaZero); else fprintf(stderr," %u",x);
		if((c[p]&255)==QaT.gate||(c[p]&255)==QaT.factor){ auto m=qaMatrices[c[p+1]]; fprintf(stderr,"   [%g%+gi %g%+gi; %g%+gi %g%+gi]",m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7]); }
		fprintf(stderr,"\n");
		p+=l;
	}
}

// ---- What is printed ----
struct QaShown{
	uint kind;             // 0: qubits, 1: bits of the memory, 2: another variable, as it is printed
	bool single;           // not a register
	const(uint)[] list;    // the qubits
	uint n, mem;           // how many bits, and from which word on
	string text, json;
}
alias QaJson=void function(size_t,scope void delegate(size_t),scope bool delegate(size_t,size_t));
QaShown[] qaShownOf(){
	QaShown[] s;
	auto c=qaShow;
	foreach(_;0..qaShownOnes){
		QaShown x;
		x.kind=c[0]&255; x.single=(c[0]&256)!=0; x.n=c[1];
		if(x.kind==0){ x.list=c[2..2+x.n]; c=c[2+x.n..$]; }else{ x.mem=c[2]; c=c[3..$]; }
		s~=x;
	}
	return s;
}
// The registers in the order of the program, as a tuple of Silq is printed.
void qaPrint(const(QaShown)[] shown,QaJson json=null){
	size_t qubits=0;
	foreach(ref s;shown) if(s.kind==0) qubits+=s.list.length;
	if(qubits){
		qaSettle();
		if(qOwed||qDense) qPay();
		qReal();
	}
	// (For each row the qubits, the first one the highest bit: so they are compared.)
	immutable kw=(qubits+63)/64, n=qN;
	import std.array : uninitializedArray;
	auto keys=uninitializedArray!(ulong[])(n*kw);
	if(qubits){
		auto list=new uint[qubits];
		{ size_t j=0; foreach(ref s;shown) if(s.kind==0) foreach(q;s.list) list[j++]=qaAt[q]; }
		if(n<1024){
			keys[]=0;
			foreach(j,at;list){
				immutable w=at>>6, b=at&63, other=qaNot[w]>>b&1;
				auto v=qRead(qaWords[w]);
				foreach(i;0..n) if((cast(ulong)v[i]>>b&1)!=other) keys[i*kw+j/64]|=1UL<<(63-j%64);
			}
		}else{
			// What each value of each byte of a row gives.
			static struct Byte{ size_t w; uint shift; ulong[] gives; }
			auto bytes=new Byte[8*qaWords.length];
			foreach(j,at;list){
				auto x=&bytes[at>>3];
				if(!x.gives.length){ x.w=at>>6; x.shift=at&63&~7; x.gives=new ulong[256*kw]; }
				immutable other=qaNot[at>>6]>>(at&63)&1;
				foreach(v;0..256) if((v>>(at&7)&1)!=other) x.gives[v*kw+j/64]|=1UL<<(63-j%64);
			}
			Byte[] some;
			foreach(ref x;bytes) if(x.gives.length) some~=x;
			auto words=new typeof(qRead(qaWords[0]))[qaWords.length];
			foreach(k,c;qaWords) words[k]=qRead(c);
			qChunks(n,(lo,hi){
				if(kw==1){
					foreach(i;lo..hi){ ulong r=0; foreach(ref x;some) r|=x.gives.ptr[cast(ulong)words[x.w][i]>>x.shift&255]; keys[i]=r; }
				}else foreach(i;lo..hi){
					auto r=keys[i*kw..(i+1)*kw];
					r[]=0;
					foreach(ref x;some){ immutable v=cast(ulong)words[x.w][i]>>x.shift&255; r[]|=x.gives[v*kw..(v+1)*kw]; }
				}
			});
		}
	}
	immutable js=json !is null;
	void put(string s){ slqPut(s); }
	void show(size_t i){
		size_t j=0;
		if(shown.length!=1||js&&!shown.length) put(js?"[":"(");
		foreach(k,ref s;shown){
			if(k) put(",");
			void bits(size_t m,scope bool delegate(size_t) one){
				if(!s.single) put("[");
				foreach(x;0..m){ if(x) put(","); put(js?one(x)?"true":"false":one(x)?"1":"0"); }
				if(!s.single) put("]");
			}
			if(s.kind==0){ bits(s.list.length,(x)=>(keys[i*kw+(j+x)/64]>>(63-(j+x)%64)&1)!=0); j+=s.list.length; }
			else if(s.kind==1) bits(s.n,(x)=>(qaMem[s.mem+x/64]>>(x%64)&1)!=0);
			else put(js?s.json:s.text);
		}
		if(shown.length!=1||js&&!shown.length) put(js?"]":")");
	}
	bool less(size_t a,size_t b){ foreach(k;0..kw) if(keys[a*kw+k]!=keys[b*kw+k]) return keys[a*kw+k]<keys[b*kw+k]; return false; }
	if(js) json(qubits?n:1,&show,&less);
	else if(!qubits) show(0);
	else qPrintState(&show,&less);
	put("\n");
}
string qaText(bool v){ return v?"1":"0"; }
string qaText(long v){ import std.conv : to; return to!string(v); }
string qaText(ulong v){ import std.conv : to; return to!string(v); }
string qaText(double v){ return slqReal(v); }
string qaText(T,int R)(QaArr!(T,R) a,int angle=0){ return qaTextOf!(x=>qaText(x))(a,angle); }
string qaJson(bool v){ return v?"true":"false"; }
string qaJson(long v){ return qaText(v); }
string qaJson(ulong v){ return v>long.max?'"'~qaText(v)~'"':qaText(v); }
string qaJson(double x){
	import std.format : format;
	import std.math : isFinite;
	import std.algorithm : canFind;
	if(!isFinite(x)) return "null";
	auto s=format("%.18g",x);
	return s.canFind('.')||s.canFind('e')?s:s~".0";
}
string qaJson(T,int R)(QaArr!(T,R) a,int angle=0){ return qaTextOf!(x=>qaJson(x))(a,angle); }
string qaTextOf(alias f,T,int R)(QaArr!(T,R) a,int angle){
	string r="[";
	foreach(k;0..a.n[0]){
		if(k) r~=",";
		static if(R==1){ if(angle) r~=f(qaRadians(cast(ulong)a.el(k,0),angle)); else r~=f(a.el(k,0)); }
		else r~=qaTextOf!f(a.fix!0(k,0),angle);
	}
	return r~"]";
}

// ---- Gates whose qubits or angles only the running program knows ----
struct QaOn{ const(uint)[] list; bool single; }
void qaCall(uint g,const(QaUse)[] mods,const(double)[] p,const(QaOn)[] on,uint at){
	size_t n=1;
	bool wide=false;
	foreach(ref o;on) if(!o.single){
		if(wide&&o.list.length!=n) slqFail("registers of different sizes in one gate",at);
		n=o.list.length; wide=true;
	}
	auto q=new uint[on.length];
	foreach(k;0..n){
		foreach(j,ref o;on) q[j]=o.single?o.list[0]:o.list[k];
		foreach(j,a;q) foreach(b;q[j+1..$]) if(a==b) slqFail("the same qubit twice in one gate",at);
		void one(ref const QaPrim r){
			qaSimple(r,(ref const QaPrim x){
				if(x.kind==0) qaGateOn(x.m,x.a,x.under,null);
				else if(x.kind==1) qaFactor(x.m);
				else qaSwap(x.a,x.b);
			});
		}
		string cannot=null;
		void go(){ qaApply(g,mods,p,q,null,&one); }
		if(auto e=qaTry(&go)) slqFail(e,at);
	}
}
string qaTry(scope void delegate() f){ try{ f(); return null; }catch(QaCannot e) return e.msg; }
long qaIx(long i,long n,uint at){
	if(i<0) i+=n;
	if(i<0||i>=n) slqFail("index out of bounds",at);
	return i;
}
const(uint)[] qaPick(const(uint)[] q,long i,uint at){ immutable k=cast(size_t)qaIx(i,q.length,at); return q[k..k+1]; }
const(uint)[] qaPickAll(const(uint)[] q,const(long)[] which,uint at){
	auto r=new uint[which.length];
	foreach(j,i;which) r[j]=q[cast(size_t)qaIx(i,q.length,at)];
	return r;
}
const(uint)[] qaPickRange(const(uint)[] q,long a,long by,long b,uint at){
	auto x=QaRange.of(a,by,b,q.length,at);
	auto r=new uint[cast(size_t)x.rounds];
	foreach(k,ref y;r) y=q[cast(size_t)x.at(k)];
	return r;
}
const(uint)[] qaTogether(const(uint)[][] all...){ uint[] r; foreach(x;all) r~=x; return r; }
const(uint)[] qaOfSize(const(uint)[] q,long n,uint at){ import std.format : format; if(q.length!=n) slqFail(format("expected %s qubits, not %s",n,q.length),at); return q; }
void qaApart(uint at,const(uint)[][] all...){
	size_t n=0;
	foreach(x;all) n+=x.length;
	if(n<=16){ foreach(j,x;all) foreach(y;all[j+1..$]) foreach(a;x) foreach(b;y) if(a==b) slqFail("the same qubit twice in one call",at); return; }
	bool[uint] had;
	foreach(x;all) foreach(a;x){ if(a in had) slqFail("the same qubit twice in one call",at); had[a]=true; }
}
// The numbers of a loop or of a range of indices: a, a+by, … up to b.
struct QaRange{
	long a, by; ulong rounds;
	this(long a,long by,long b,uint at){
		if(by==0) slqFail("a range with the step 0",at);
		this.a=a; this.by=by;
		rounds=by>0?(a<=b?(cast(ulong)b-cast(ulong)a)/cast(ulong)by+1:0):(a>=b?(cast(ulong)a-cast(ulong)b)/(0-cast(ulong)by)+1:0);
	}
	static QaRange of(long a,long by,long b,long n,uint at){
		a=a==long.min?by>0?0:n-1:qaIx(a,n,at); b=b==long.min?by>0?n-1:0:qaIx(b,n,at);
		return QaRange(a,by,b,at);
	}
	long at(ulong k)const{ return cast(long)(cast(ulong)a+k*cast(ulong)by); }
}

// ---- Numbers and bits of the program ----
long qaDivS(long a,long b,uint at){ if(!b) slqFail("division by zero",at); return b==-1?cast(long)(0-cast(ulong)a):a/b; }
ulong qaDivU(ulong a,ulong b,uint at){ if(!b) slqFail("division by zero",at); return a/b; }
long qaModS(long a,long b,uint at){ if(!b) slqFail("division by zero",at); return b==-1?0:a%b; }
ulong qaModU(ulong a,ulong b,uint at){ if(!b) slqFail("division by zero",at); return a%b; }
double qaPowF(double a,double b){ static import std.math; return std.math.pow(a,b); }
double qaModF(double a,double b){ static import std.math; return std.math.fmod(a,b); }
double qaSin(double x){ return qaCis(x).im; }
double qaCos(double x){ return qaCis(x).re; }
double qaTan(double x){ static import std.math; return std.math.tan(x); }
double qaExp(double x){ static import std.math; return std.math.exp(x); }
double qaLog(double x){ static import std.math; return std.math.log(x); }
double qaSqrt(double x){ static import std.math; return std.math.sqrt(x); }
double qaAsin(double x){ static import std.math; return std.math.asin(x); }
double qaAcos(double x){ static import std.math; return std.math.acos(x); }
double qaAtan(double x){ static import std.math; return std.math.atan(x); }
double qaCeil(double x){ static import std.math; return std.math.ceil(x); }
double qaFloor(double x){ static import std.math; return std.math.floor(x); }
bool qaBit(ulong w,long i,int n,uint at){ return (w>>qaIx(i,n,at)&1)!=0; }
bool qaBit(const(ulong)[] w,long i,int n,uint at){ i=qaIx(i,n,at); return (w[cast(size_t)i/64]>>(i%64)&1)!=0; }
ulong qaWith(ulong w,long i,bool v,int n,uint at){ i=qaIx(i,n,at); return w&~(1UL<<i)|cast(ulong)v<<i; }
void qaSetW(ulong[] w,long i,bool v,int n,uint at){ i=qaIx(i,n,at); w[cast(size_t)i/64]=w[cast(size_t)i/64]&~(1UL<<(i%64))|cast(ulong)v<<(i%64); }
ulong qaWithAll(ulong w,const(long)[] which,const(ulong)[] v){ foreach(j,i;which) w=w&~(1UL<<i)|(v[j/64]>>(j%64)&1)<<i; return w; }
void qaSetAllW(ulong[] w,const(long)[] which,const(ulong)[] v){ foreach(j,i;which){ immutable k=cast(size_t)i/64; w[k]=w[k]&~(1UL<<(i%64))|(v[j/64]>>(j%64)&1)<<(i%64); } }
ulong[] qaTakeW(const(long)[] which,const(ulong)[] w){ auto r=new ulong[(which.length+63)/64]; foreach(j,i;which) r[j/64]|=(w[cast(size_t)i/64]>>(i%64)&1)<<(j%64); return r; }
ulong qaTake(const(long)[] which,const(ulong)[] w){ ulong r=0; foreach(j,i;which) r|=(w[cast(size_t)i/64]>>(i%64)&1)<<j; return r; }
ulong[] qaJoinW(const(ulong[])[] all,const(int)[] sizes){
	size_t n=0;
	foreach(s;sizes) n+=s;
	auto r=new ulong[(n+63)/64];
	size_t at=0;
	foreach(k,w;all) foreach(j;0..sizes[k]){ if(w[j/64]>>(j%64)&1) r[at/64]|=1UL<<(at%64); at++; }
	return r;
}
ulong qaJoin(const(ulong[])[] all,const(int)[] sizes){ auto r=qaJoinW(all,sizes); return r.length?r[0]:0; }
void qaCopy(ulong[] to,const(ulong)[] from){ import core.stdc.string : memmove; if(to.length!=from.length) slqFail("registers of different sizes"); memmove(to.ptr,from.ptr,to.length*8); }
ulong[] qaNotW(const(ulong)[] w,int n){ auto r=new ulong[w.length]; foreach(k,x;w) r[k]=~x; if(n%64) r[$-1]&=(1UL<<n%64)-1; return r; }
ulong[] qaEach(string op)(const(ulong)[] a,const(ulong)[] b){ auto r=new ulong[a.length]; foreach(k,ref x;r) x=mixin("a[k]"~op~"b[k]"); return r; }
ulong[] qaShiftW(const(ulong)[] w,int n,long by){ auto r=new ulong[w.length]; foreach(long i;0..n){ immutable j=i-by; if(j>=0&&j<n&&(w[cast(size_t)j/64]>>(j%64)&1)) r[cast(size_t)i/64]|=1UL<<(i%64); } return r; }
ulong[] qaRotW(const(ulong)[] w,int n,long by){ by%=n; if(by<0) by+=n; auto r=new ulong[w.length]; foreach(long j;0..n) if(w[cast(size_t)j/64]>>(j%64)&1){ immutable i=(j+by)%n; r[cast(size_t)i/64]|=1UL<<(i%64); } return r; }
ulong qaCount(ulong w){ import core.bitop : popcnt; return popcnt(w); }
ulong qaCountW(const(ulong)[] w){ ulong r=0; foreach(x;w) r+=qaCount(x); return r; }
bool qaAnyBit(const(ulong)[] w){ foreach(x;w) if(x) return true; return false; }
bool qaIsNumber(const(ulong)[] w,ulong v){ if(w[0]!=v) return false; foreach(x;w[1..$]) if(x) return false; return true; }
ulong[] qaWide(ulong v,int n){ auto r=new ulong[(n+63)/64]; r[0]=v; return r; }
// An array, or a part of one: where its first element is, how many there are in each dimension, and how far apart.
struct QaArr(T,int R){
	T* p; long[R] n, s;
	static QaArr make(const(long)[] n){
		QaArr r;
		long all=1;
		foreach_reverse(k;0..R){ r.n[k]=n[k]; r.s[k]=all; all*=n[k]; }
		auto a=new T[cast(size_t)all];
		a[]=cast(T)0;
		r.p=a.ptr;
		return r;
	}
	static if(R==1) ref T el(long i,uint at){ return p[qaIx(i,n[0],at)*s[0]]; }
	else QaArr!(T,R-1) fix(int d)(long i,uint at){
		QaArr!(T,R-1) r;
		r.p=p+qaIx(i,n[d],at)*s[d];
		size_t j=0;
		foreach(k;0..R) if(k!=d){ r.n[j]=n[k]; r.s[j]=s[k]; j++; }
		return r;
	}
	QaArr cut(int d,long a,long by,long b,uint at){
		auto x=QaRange.of(a,by,b,n[d],at);
		QaArr r=this;
		if(x.rounds) r.p=p+x.a*s[d];
		r.n[d]=cast(long)x.rounds; r.s[d]=s[d]*by;
		return r;
	}
	long count(){ long r=1; foreach(x;n) r*=x; return r; }
	private T* place(long k){ auto r=p; foreach_reverse(d;0..R){ r+=k%n[d]*s[d]; k/=n[d]; } return r; }
	T nth(long k){ return *place(k); }
	void fill(const(T)[] v){ foreach(k,x;v) *place(k)=x; }
	void set(QaArr o,uint at){
		if(o.n!=n) slqFail("arrays of different sizes",at);
		auto all=new T[cast(size_t)count()]; // (they can lie in the same array)
		foreach(k,ref x;all) x=o.nth(k);
		fill(all);
	}
	QaArr ofSize(const(long)[] m,uint at){ foreach(k,x;m) if(x>=0&&x!=n[k]) slqFail("an array of another size than expected",at); return this; }
}
QaArr!(T,R) qaBeside(T,int R)(QaArr!(T,R)[] all...){
	auto n=all[0].n;
	n[0]=0;
	foreach(ref a;all) n[0]+=a.n[0];
	auto r=QaArr!(T,R).make(n);
	long at=0;
	foreach(ref a;all) foreach(k;0..a.count()) r.p[at++]=a.nth(k);
	return r;
}

EOD";
// ---- A file ----
private string readFile(string path,Pos at){
	static import std.file;
	try return std.file.readText(path);
	catch(Exception e){
		if(at.of is null) throw new Exception("error: `"~path~"` cannot be read");
		fail(at,"`"~path~"` cannot be read");
	}
}
// `inputs`: `a=1,b=pi/2`.
// (`text`: what is in the file, if that is known.)
Compiled compileFile(string path,string inputs,bool onlyBits=false,string text=null){
	import std.path : dirName, buildNormalizedPath, isAbsolute;
	auto p=new Parser(new Source(path,text is null?readFile(path,Pos.init):text),buildNormalizedPath(path));
	p.read=(string name,Pos at,out string found){
		found=buildNormalizedPath(isAbsolute(name)?name:buildNormalizedPath(dirName(p.reading[$-1]),name));
		return readFile(found,at);
	};
	auto t=new Translator(p);
	t.onlyBits=onlyBits;
	// (A comma in parentheses, brackets or braces belongs to a value.)
	int depth=0;
	size_t from=0;
	void one(string s){
		s=s.strip;
		if(!s.length) return;
		immutable k=s.indexOf('=');
		if(k<=0) throw new Exception("error: `--run="~s~"`: an input of a program of OpenQASM is given as `name=value`");
		t.inputs[s[0..k].strip]=s[k+1..$].strip;
	}
	foreach(k,c;inputs){
		if(c=='('||c=='['||c=='{') depth++;
		else if(c==')'||c==']'||c=='}') depth--;
		else if(c==','&&depth==0){ one(inputs[from..k]); from=k+1; }
	}
	one(inputs[from..$]);
	return t.translate();
}
