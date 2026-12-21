// slq2d: translate type-checked, lifted Silq functions into D.
//
// A reference executor, not a general Silq backend. It links Silq's own
// frontend, so parsing, typing and lowering are Silq's; only the walk over the
// lowered tree and the D emission live here. Every value is treated as a
// computational-basis value, which is sound for lifted (classical-reversible)
// code. Gates, phases and measurement are rejected.
//
// Build against a Silq source checkout: `make SILQ_SRC=/path/to/silq`.
// Unsupported constructs are a hard error rather than a best-effort guess.

import std.stdio, std.conv, std.algorithm, std.array, std.string, std.format;
import std.exception: enforce;
import std.range: iota;
import std.bigint: BigInt;
import ast.lexer, ast.parser, ast.expression, ast.declaration, ast.error, ast.type;
import ast.scope_, ast.modules, ast.semantic_;
import astopt, options;
import util;

class Unsupported: Exception{
	this(string msg,Expression e){
		super(e&&e.loc.line?format("%s:%s: %s",e.loc.source?e.loc.source.name:"?",e.loc.line,msg):msg);
	}
}
void unsupported(Expression e,string what){
	throw new Unsupported(format("slq2d: unsupported %s `%s` (%s)",what,e?shorten(e.toString()):"null",e?typeid(e).name:"null"),e);
}
string shorten(string s){
	s=s.replace("\n"," ");
	if(s.length<=60) return s;
	size_t n=60;
	while(n>0&&(s[n]&0xC0)==0x80) n--; // never cut inside a UTF-8 sequence
	return s[0..n]~"…";
}

// D-side shape of a Silq type. Scalars all live in a long and are wrapped
// to their declared width after each operation.
struct CTy{
	enum Kind{ scalar, tuple, bits, array } // bits: 𝔹^n packed LSB-first in one word; array: elems[0] is the element
	Kind kind;
	int bits;       // scalar: 1 for 𝔹, n for (u)int[n], 0 for unbounded classical ℕ/ℤ
	bool signed;
	CTy[] elems;    // tuple
	bool vec;       // tuple kind only: a fixed-length vector type, printed with brackets
	string cname()const{
		if(kind==Kind.array) return "long[]";
		if(kind!=Kind.tuple) return "long";
		return tupleName();
	}
	string tupleName()const{ return "T_"~elems.map!(e=>e.key()).join("_")~"_E"; }
	string key()const{
		if(kind==Kind.scalar) return bits==0?"z":(signed?"s":"u")~to!string(bits);
		if(kind==Kind.bits) return "b"~to!string(bits);
		if(kind==Kind.array) return "a"~elems[0].key();
		return tupleName();
	}
}

final class Emitter{
	string[] structDecls;
	bool[string] structSeen;
	string[] bodies;
	bool[FunctionDef] done;
	FunctionDef[] pending;
	Expression[string] globalInit; // top-level table name -> initializer
	bool[string] globalDone;
	string[] globalDecls;

	static string intLiteral(BigInt v,CTy el){
		// Stored as the element's bit pattern in a long.
		if(v>BigInt(long.max)) return "cast(long)"~text(v)~"UL";
		if(v==BigInt(long.min)) return "long.min";
		return text(v)~"L";
	}
	// The low 64 bits of an integer, as a value in [0, 2^64).
	static BigInt low64(BigInt v){
		auto m=BigInt(1)<<64;
		auto r=v%m;
		return r<0?r+m:r;
	}
	static bool constValue(Expression e,ref BigInt v){
		if(auto ta=cast(TypeAnnotationExp)e) return constValue(ta.e,v);
		if(auto le=cast(LiteralExp)e){ auto c=le.asIntegerConstant(); if(!c) return false; v=BigInt(text(c.get())); return true; }
		if(auto um=cast(UMinusExp)e){ if(!constValue(um.e,v)) return false; v=-v; return true; }
		return false;
	}
	string global(string name,CTy t,Expression at){
		auto sym="g_"~mangle(name);
		if(name in globalDone) return sym;
		auto pinit=name in globalInit;
		if(!pinit) unsupported(at,"top-level variable without a table initializer");
		if(t.kind==CTy.Kind.scalar){
			BigInt v;
			if(!constValue(*pinit,v)) unsupported(at,"top-level constant that is not a literal");
			return wrap(t,intLiteral(v,t));
		}
		if(t.kind!=CTy.Kind.array) unsupported(at,"non-array top-level variable");
		Expression init=*pinit;
		while(auto ta=cast(TypeAnnotationExp)init) init=ta.e;
		auto ve=cast(VectorExp)init;
		if(!ve) unsupported(at,"top-level initializer that is not an array literal");
		auto el=t.elems[0];
		auto d=appender!string;
		d.put("immutable long[] "~sym~" = [");
		foreach(i,x;ve.e){
			BigInt v;
			if(!constValue(x,v)) unsupported(x,"non-constant table entry");
			if(i) d.put(",");
			if(i%16==0) d.put("\n\t");
			d.put(intLiteral(v,el));
		}
		d.put("\n];");
		globalDecls~=d[];
		globalDone[name]=true;
		return sym;
	}

	CTy cty(Expression t,Expression at){
		enforce(t!is null,"untyped expression");
		if(auto ct=cast(ClassicalTy)t) return cty(ct.inner,at);
		if(t==Bool(true)||t==Bool(false)) return CTy(CTy.Kind.scalar,1,false);
		if(auto it=isFixedIntTy(t)){
			auto le=cast(LiteralExp)it.bits;
			if(!le) unsupported(at,"integer type with non-literal width");
			auto n=le.asIntegerConstant();
			enforce(!!n,"integer width is not a constant");
			auto bits=to!int(n.get().toLong());
			enforce(1<=bits&&bits<=64,"integer width out of range");
			return CTy(CTy.Kind.scalar,bits,it.isSigned);
		}
		if(t==ℕt(true)||t==ℤt(true)) return CTy(CTy.Kind.scalar,0,true);
		if(auto vt=cast(VectorTy)t) if(isBoolTy(vt.next)) if(auto le=cast(LiteralExp)vt.num){
			auto n=le.asIntegerConstant();
			if(n&&n.get()>=1&&n.get()<=64) return CTy(CTy.Kind.bits,to!int(n.get().toLong()),false);
		}
		if(auto vt=cast(VectorTy)t) if(!cast(LiteralExp)vt.num){
			auto el=cty(vt.next,at);
			if(el.kind!=CTy.Kind.scalar&&el.kind!=CTy.Kind.bits) unsupported(at,"array of non-scalar elements");
			return CTy(CTy.Kind.array,0,false,[el]);
		}
		if(auto at_=cast(ArrayTy)t){
			auto el=cty(at_.next,at);
			if(el.kind!=CTy.Kind.scalar&&el.kind!=CTy.Kind.bits) unsupported(at,"array of non-scalar elements");
			return CTy(CTy.Kind.array,0,false,[el]);
		}
		if(auto tt=t.isTupleTy()){
			// `𝔹 × !𝔹` is a subtype of `𝔹^2` with no conversion node: same layout.
			if(tt.length>=1&&tt.length<=64&&iota(tt.length).all!(i=>isBoolTy(tt[i])))
				return CTy(CTy.Kind.bits,cast(int)tt.length,false);
			auto r=CTy(CTy.Kind.tuple);
			r.vec=cast(VectorTy)t!is null;
			foreach(i;0..tt.length) r.elems~=cty(tt[i],at);
			declareStruct(r);
			return r;
		}
		unsupported(at,"type "~t.toString());
		assert(0);
	}
	void declareStruct(CTy t){
		auto n=t.tupleName();
		if(n in structSeen) return;
		structSeen[n]=true;
		auto s="struct "~n~" {";
		foreach(i,e;t.elems) s~=" "~e.cname()~" f"~to!string(i)~";";
		structDecls~=s~" }";
	}

	// Wrap a long expression to the range of a scalar type.
	static string wrap(CTy t,string code){
		assert(t.kind!=CTy.Kind.tuple);
		if(t.bits==0||t.bits==64) return code;
		if(t.bits==1&&!t.signed) return "(cast(long)(("~code~")&1))";
		return format("%s(%s,%s)",t.signed?"slqSx":"slqZx",code,t.bits);
	}

	static string mangle(string name){
		auto r=appender!string;
		foreach(dchar c;name){
			if((c>='a'&&c<='z')||(c>='A'&&c<='Z')||(c>='0'&&c<='9')||c=='_') r.put(cast(char)c);
			else r.put(format("_x%X_",cast(uint)c));
		}
		return r[];
	}
	static bool isBoolTy(Expression t){
		if(auto ct=cast(ClassicalTy)t) return isBoolTy(ct.inner);
		return t==Bool(true)||t==Bool(false);
	}
	static string fname(FunctionDef fd){ return "slq_"~mangle(fd.name.name); }
	// A `()` function has one synthetic parameter of unit type.
	static bool isUnit(Expression t){
		if(auto ct=cast(ClassicalTy)t) return isUnit(ct.inner);
		auto tt=t.isTupleTy();
		return tt&&tt.length==0;
	}

	// Per-function state. Versions of a Silq variable share a name, exactly as
	// in the interpreter, so locals are keyed by name and D type.
	string[string] locals; // key -> declaration
	CTy curRet;            // result type of the function being emitted
	string[] lines;
	int indent;
	int tmpCounter;
	void line(string s){ lines~="\t".replicate(indent)~s; }
	// Storage is keyed by name and representation, not by exact type. Every
	// scalar and packed bit vector is a long holding the exact value, so a
	// variable whose type widens (a `!𝔹` assigned an `!ℕ` in a loop) keeps one
	// slot, as in the interpreter, and no write can leave a stale copy behind.
	// A name used at two different representations is refused outright.
	static string slotClass(CTy t){
		return t.kind==CTy.Kind.tuple?t.tupleName():t.kind==CTy.Kind.array?"A":"L";
	}
	static string slotKey(string name,CTy t){ return "v_"~mangle(name)~"__"~slotClass(t); }
	string[string] nameClass; // per function: Silq name -> representation
	string local(string name,CTy t,bool define){
		auto cls=slotClass(t);
		if(auto known=name in nameClass){
			if(*known!=cls) throw new Exception("slq2d: unsupported: variable `"~name~"` is used at two representations ("~*known~" and "~cls~") in one function");
		}else{
			if(!define) throw new Exception("slq2d: read of `"~name~"` before any definition");
			nameClass[name]=cls;
		}
		auto key=slotKey(name,t);
		if(key !in locals) locals[key]=t.cname()~" "~key~";";
		return key;
	}

	// A value of static type `from` used where `to` is expected. Silq inserts no
	// node for subtyping (classical to quantum components, vector to array), so
	// every such boundary goes through here: convert, or fail loudly.
	string coerce(string code,CTy from,CTy to,Expression at){
		if(from.key()==to.key()) return code;
		if(from.kind==CTy.Kind.scalar&&to.kind==CTy.Kind.scalar) return wrap(to,code);
		string fresh(CTy t){ auto tmp=format("t%s",tmpCounter++); locals[tmp]=t.cname()~" "~tmp~";"; return tmp; }
		if(to.kind==CTy.Kind.array&&(from.kind==CTy.Kind.tuple||from.kind==CTy.Kind.bits)){
			auto src=fresh(from);
			line(src~" = "~code~";");
			string[] items;
			if(from.kind==CTy.Kind.bits) foreach(i;0..from.bits) items~=coerce(format("slqBit(%s,%s,%s)",src,i,from.bits),CTy(CTy.Kind.scalar,1,false),to.elems[0],at);
			else foreach(i,x;from.elems) items~=coerce(format("%s.f%s",src,i),x,to.elems[0],at);
			return "cast(long[])["~items.join(",")~"]";
		}
		if(to.kind==CTy.Kind.tuple&&from.kind==CTy.Kind.tuple&&to.elems.length==from.elems.length){
			auto src=fresh(from),dst=fresh(to);
			line(src~" = "~code~";");
			foreach(i,x;from.elems) line(format("%s.f%s = %s;",dst,i,coerce(format("%s.f%s",src,i),x,to.elems[i],at)));
			return dst;
		}
		// A vector whose length is a parameter is an array inside its function but
		// has a fixed length at a call with a literal argument: check and repack.
		if(from.kind==CTy.Kind.array&&to.kind==CTy.Kind.bits) return format("slqArrToBits(%s,%s)",code,to.bits);
		if(from.kind==CTy.Kind.array&&to.kind==CTy.Kind.tuple){
			auto src=format("t%s",tmpCounter++),dst=fresh(to);
			locals[src]="const(long)[] "~src~";";
			line(src~" = "~code~";");
			line(format("slqCheckLength(%s,%s);",src,to.elems.length));
			foreach(i,x;to.elems) line(format("%s.f%s = %s;",dst,i,coerce(format("slqAt(%s,%s)",src,i),from.elems[0],x,at)));
			return dst;
		}
		unsupported(at,format("implicit conversion from %s to %s",from.key(),to.key()));
		assert(0);
	}
	string exprAs(Expression e,CTy to){ return coerce(expr(e),cty(e.type,e),to,e); }

	// `=` on values of any supported shape. Operands with different layouts
	// (say a tuple literal against a packed bit vector) are first brought to one.
	string equality(string op,Expression a,Expression b){
		auto ta=cty(a.type,a),tb=cty(b.type,b);
		foreach(pair;[[a,b],[b,a]]){
			auto tu=cty(pair[0].type,pair[0]);
			BigInt lv;
			if(tu.kind==CTy.Kind.scalar&&tu.bits==64&&!tu.signed&&cast(LiteralExp)pair[1]&&constValue(pair[1],lv)&&lv>=0&&lv<(BigInt(1)<<64))
				return format("(cast(long)((%s)%s(%s)))",expr(pair[0]),op,intLiteral(lv,tu));
		}
		auto ca=expr(a),cb=expr(b);
		bool flat(CTy t){ return t.kind==CTy.Kind.scalar||t.kind==CTy.Kind.bits; }
		if(flat(ta)&&flat(tb)){
			// A long holds uint[64] as a bit pattern: against a signed type, equal bits are not equal values.
			auto ua=ta.kind==CTy.Kind.scalar&&ta.bits==64&&!ta.signed,ub=tb.kind==CTy.Kind.scalar&&tb.bits==64&&!tb.signed;
			if(ua!=ub) return format("(cast(long)(slqSameU64(%s,%s)))",ua?ca:cb,ua?cb:ca);
			return format("(cast(long)((%s)%s(%s)))",ca,op,cb);
		}
		if(ta.key()!=tb.key()) cb=coerce(cb,tb,ta,b);
		return format("(cast(long)((%s)%s(%s)))",ca,op,cb);
	}
	// A tuple or array literal, built in the layout of its own type.
	string aggregate(Expression e,Expression[] items){
		auto t=cty(e.type,e);
		if(t.kind==CTy.Kind.array) return "cast(long[])["~items.map!(x=>exprAs(x,t.elems[0])).join(",")~"]";
		auto tmp=format("t%s",tmpCounter++);
		locals[tmp]=t.cname()~" "~tmp~";";
		if(t.kind==CTy.Kind.bits){
			enforce(items.length==t.bits,"bit vector literal length mismatch");
			line(tmp~" = 0;");
			foreach(i,x;items) line(format("%s |= cast(long)((cast(ulong)(%s)&1)<<%s);",tmp,expr(x),i));
			return tmp;
		}
		if(t.kind!=CTy.Kind.tuple||t.elems.length!=items.length) unsupported(e,"literal");
		foreach(i,x;items) line(format("%s.f%s = %s;",tmp,i,exprAs(x,t.elems[i])));
		return tmp;
	}

	string binop(Expression e,string op,Expression a,Expression b){
		auto t=cty(e.type,e);
		enforce(t.kind==CTy.Kind.scalar,"non-scalar arithmetic");
		return arith(t,op,expr(a),expr(b));
	}
	// Fixed-width results wrap. Unbounded classical ℕ/ℤ live in a long, so their
	// arithmetic is overflow-checked instead of silently wrapping.
	static string arith(CTy t,string op,string a,string b){
		if(t.bits==0&&(op=="slqAdd"||op=="slqSub"||op=="slqMul")) return format("%sZ(%s,%s)",op,a,b);
		return wrap(t,format("%s(%s,%s)",op,a,b));
	}
	string cmp(string op,Expression a,Expression b){
		auto ta=cty(a.type,a),tb=cty(b.type,b);
		enforce(ta.kind==CTy.Kind.scalar&&tb.kind==CTy.Kind.scalar,"non-scalar comparison");
		// A long holds every supported value exactly except uint[64] above 2^63-1:
		// two uint[64] operands compare as ulong, mixing one with another type is rejected.
		auto ua=ta.bits==64&&!ta.signed,ub=tb.bits==64&&!tb.signed;
		if(ua&&ub) return format("(cast(long)(cast(ulong)(%s)%scast(ulong)(%s)))",expr(a),op,expr(b));
		if(ua||ub) throw new Exception("slq2d: ordering comparison between uint[64] and another type is not supported");
		return format("(cast(long)((%s)%s(%s)))",expr(a),op,expr(b));
	}

	string expr(Expression e){
		auto r=expr1(e);
		// D slices alias: copy exactly where Silq duplicates.
		if(e.implicitDup&&e.type&&cty(e.type,e).kind==CTy.Kind.array) r="("~r~").dup";
		return r;
	}
	string expr1(Expression e){
		if(auto le=cast(LiteralExp)e){
			auto v=le.asIntegerConstant();
			if(!v) unsupported(e,"literal");
			auto lv=BigInt(text(v.get())); auto lt=cty(e.type,e);
			// ℕ and ℤ live in a long: a literal that does not fit must not wrap silently.
			if(lt.kind==CTy.Kind.scalar&&lt.bits==0&&(lv>BigInt(long.max)||lv<BigInt(long.min))) unsupported(e,"unbounded integer literal that does not fit in 64 bits");
			return intLiteral(lv,lt);
		}
		if(auto id=cast(Identifier)e){
			if(!id.meaning) unsupported(e,"unresolved identifier");
			if(cast(FunctionDef)id.meaning) unsupported(e,"function used as a value");
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_){
				auto name=id.meaning.getName;
				if(name !in globalInit) if(auto vd=cast(VarDecl)id.meaning) if(vd.initializer) globalInit[name]=vd.initializer;
				return global(name,cty(e.type,e),e);
			}
			return local(id.meaning.getName,cty(e.type,e),false);
		}
		if(auto ta=cast(TypeAnnotationExp)e){
			auto to_=cty(e.type,e),from=cty(ta.e.type,ta.e);
			bool flat(CTy t){ return t.kind==CTy.Kind.scalar||t.kind==CTy.Kind.bits; }
			BigInt cv;
			if(to_.kind==CTy.Kind.scalar&&to_.bits>0&&from.kind==CTy.Kind.scalar&&constValue(ta.e,cv)) return wrap(to_,intLiteral(low64(cv),to_));
			if(flat(to_)&&flat(from)){
				if((to_.kind==CTy.Kind.bits||from.kind==CTy.Kind.bits)&&to_.bits!=from.bits) unsupported(e,"bit-vector conversion of differing width");
				return wrap(to_,expr(ta.e));
			}
			return coerce(expr(ta.e),from,to_,e);
		}
		if(auto x=cast(AddExp)e) return binop(e,"slqAdd",x.e1,x.e2);
		if(auto x=cast(SubExp)e) return binop(e,"slqSub",x.e1,x.e2);
		if(auto x=cast(MulExp)e) return binop(e,"slqMul",x.e1,x.e2);
		if(auto x=cast(IDivExp)e) return binop(e,"slqFdiv",x.e1,x.e2);
		if(auto x=cast(ModExp)e) return binop(e,"slqFmod",x.e1,x.e2);
		if(auto x=cast(BitAndExp)e) return binop(e,"slqAnd",x.e1,x.e2);
		if(auto x=cast(BitOrExp)e) return binop(e,"slqOr",x.e1,x.e2);
		if(auto x=cast(BitXorExp)e) return binop(e,"slqXor",x.e1,x.e2);
		if(auto x=cast(UMinusExp)e) return arith(cty(e.type,e),"slqSub","0L",expr(x.e));
		if(auto x=cast(UNotExp)e) return "(cast(long)!("~expr(x.e)~"))";
		if(auto x=cast(LtExp)e) return cmp("<",x.e1,x.e2);
		if(auto x=cast(LeExp)e) return cmp("<=",x.e1,x.e2);
		if(auto x=cast(GtExp)e) return cmp(">",x.e1,x.e2);
		if(auto x=cast(GeExp)e) return cmp(">=",x.e1,x.e2);
		if(auto x=cast(EqExp)e) return equality("==",x.e1,x.e2);
		if(auto x=cast(NeqExp)e) return "(cast(long)!"~equality("==",x.e1,x.e2)~")";
		if(auto x=cast(NSubExp)e) return format("slqNSub(%s,%s)",expr(x.e1),expr(x.e2));
		if(auto ve=cast(VectorExp)e) return aggregate(e,ve.e);
		// Both operands are evaluated, as in the interpreter: no short circuit.
		if(auto x=cast(AndExp)e) return format("(cast(long)((%s)&(%s)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(OrExp)e) return format("(cast(long)((%s)|(%s)))",expr(x.e1),expr(x.e2));
		// `&&` and `||` are eager as well: the interpreter evaluates the right
		// operand even when the left decides the result (an out-of-range index
		// there is an error), so the D must not short-circuit either.
		if(auto x=cast(AndThenExp)e) return format("(cast(long)(((%s)!=0)&((%s)!=0)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(OrElseExp)e) return format("(cast(long)(((%s)!=0)|((%s)!=0)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(CatExp)e){
			auto t=cty(e.type,e),ta=cty(x.e1.type,x.e1),tb=cty(x.e2.type,x.e2);
			if(t.kind==CTy.Kind.array) return "("~exprAs(x.e1,t)~"~"~exprAs(x.e2,t)~")";
			if(t.kind!=CTy.Kind.bits||ta.kind!=CTy.Kind.bits||tb.kind!=CTy.Kind.bits) unsupported(e,"concatenation");
			enforce(ta.bits+tb.bits==t.bits,"concatenation width mismatch");
			return wrap(t,format("slqOr(%s,cast(long)(cast(ulong)(%s)<<%s))",expr(x.e1),expr(x.e2),ta.bits));
		}
		if(auto se=cast(SliceExp)e){
			auto t=cty(e.type,e),tb=cty(se.e.type,se.e);
			if(t.kind!=CTy.Kind.bits||tb.kind!=CTy.Kind.bits) unsupported(e,"slice");
			auto lo=cast(LiteralExp)se.l;
			if(!lo||!lo.asIntegerConstant()) unsupported(e,"slice with non-literal bound");
			auto l=lo.asIntegerConstant().get().toLong();
			enforce(0<=l&&l+t.bits<=tb.bits,"slice out of range");
			return wrap(t,format("cast(long)(cast(ulong)(%s)>>%s)",expr(se.e),l));
		}
		if(auto ie=cast(IndexExp)e){
			auto tb=cty(ie.e.type,ie.e);
			if(tb.kind==CTy.Kind.array) return format("slqAt(%s,%s)",expr(ie.e),expr(ie.a));
			if(tb.kind==CTy.Kind.tuple){
				BigInt k;
				if(!constValue(ie.a,k)||k<0||k>=tb.elems.length) unsupported(e,"tuple index that is not a constant in range");
				return "("~expr(ie.e)~").f"~text(k);
			}
			if(tb.bits==0) unsupported(e,"bit index into an unbounded integer");
			return format("slqBit(%s,%s,%s)",expr(ie.e),expr(ie.a),tb.bits);
		}
		if(auto te=cast(TupleExp)e) return aggregate(e,te.e);
		if(auto ie=cast(IteExp)e){
			auto t=cty(e.type,e);
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]=t.cname()~" "~tmp~";";
			line("if ("~expr(ie.cond)~") {"); indent++;
			line(tmp~" = "~blockValue(ie.then,t)~";"); indent--;
			line("} else {"); indent++;
			line(tmp~" = "~blockValue(ie.othw,t)~";"); indent--;
			line("}");
			return tmp;
		}
		if(auto le=cast(LetExp)e){
			foreach(s;le.s.s) stmt(s);
			return expr(le.e);
		}
		if(auto fe=cast(FieldExp)e){
			if(fe.f.name!="length"||cty(fe.e.type,fe.e).kind!=CTy.Kind.array) unsupported(e,"field access");
			return "cast(long)("~expr(fe.e)~").length";
		}
		if(auto ce=cast(CallExp)e) return call(ce);
		unsupported(e,"expression");
		assert(0);
	}
	// Value of a branch of a conditional expression: statements, then a result.
	string blockValue(CompoundExp c,CTy to){
		enforce(c&&c.s.length,"empty branch in conditional expression");
		foreach(s;c.s[0..$-1]) stmt(s);
		return exprAs(c.s[$-1],to);
	}

	string call(CallExp ce){
		auto target=unwrap(ce.e);
		if(auto sq=cast(CallExp)target) if(sq.isSquare){
			// `f[τ](args)`: only type arguments of primitives are understood so far.
			auto sid=cast(Identifier)unwrap(sq.e);
			auto sfd=sid?cast(FunctionDef)sid.meaning:null;
			auto prim=sfd?preludeBuiltin(sfd):null;
			if(prim) return primitive(ce,prim,ce.arg);
			auto inner=sfd?templateBody(sfd):null;
			if(!inner) unsupported(ce,"square-bracket call");
			request(sfd);
			string[] cargs;
			foreach(i,a;splitArgs(sfd,sq.arg)) if(!isUnit(sfd.params[i].vtype)) cargs~=exprAs(a,cty(sfd.params[i].vtype,a));
			foreach(i,a;splitArgs(inner,ce.arg)) if(!isUnit(inner.params[i].vtype)) cargs~=exprAs(a,cty(inner.params[i].vtype,a));
			return coerce(fname(sfd)~"("~cargs.join(",")~")",cty(inner.ftype.cod,ce),cty(ce.type,ce),ce);
		}
		auto id=cast(Identifier)target;
		if(!id) unsupported(ce,"call target");
		auto fd=cast(FunctionDef)id.meaning;
		if(!fd) unsupported(ce,"call of a non-function");
		if(auto prim=preludeBuiltin(fd)) return primitive(ce,prim,ce.arg);
		if(fd.isSquare||ce.isSquare) unsupported(ce,"square-bracket call");
		request(fd);
		auto args=splitArgs(fd,ce.arg);
		string[] cargs;
		foreach(i,a;args) if(!isUnit(fd.params[i].vtype)) cargs~=exprAs(a,cty(fd.params[i].vtype,a));
		return coerce(fname(fd)~"("~cargs.join(",")~")",cty(fd.ftype.cod,ce),cty(ce.type,ce),ce);
	}

	static Expression[] splitArgs(FunctionDef fd,Expression arg){
		Expression[] args;
		if(auto tpl=cast(TupleExp)arg){ if(fd.isTuple) args=tpl.e; else args=[arg]; }
		else args=[arg];
		enforce(args.length==fd.params.length,"argument count mismatch calling "~(fd.name?fd.name.name:"lambda"));
		return args;
	}
	// `def f[a:!ℕ,…](x,…){…}` is an outer square function whose whole body is
	// `return λ(x,…){…}`. Returns the inner function, or null for other shapes.
	static FunctionDef templateBody(FunctionDef fd){
		if(!fd.isSquare||!fd.body_||fd.body_.s.length!=1) return null;
		auto re=cast(ReturnExp)fd.body_.s[0];
		auto le=re?cast(LambdaExp)re.e:null;
		return le?le.fd:null;
	}
	// The prelude's `dup`, `vector`, `array` and `measure` are thin wrappers
	// around a nested extern `impl`; recognise the wrappers themselves.
	static string preludeBuiltin(FunctionDef fd){
		if(auto prim=isPrimitive(fd)) return prim;
		if(!isInPrelude(fd)) return null;
		switch(fd.name.name){
			case "dup","vector","array","measure": return fd.name.name;
			default: return null;
		}
	}
	string primitive(CallExp ce,string prim,Expression arg){
		auto t=cty(ce.type,ce);
		if(t.kind==CTy.Kind.array){
			if(prim=="dup") return "("~expr(arg)~").dup";
			if(prim=="array"||prim=="vector"){
				auto tpl=cast(TupleExp)arg;
				if(!tpl||tpl.e.length!=2) unsupported(ce,"array construction");
				return format("slqFill(%s,%s)",expr(tpl.e[0]),wrap(t.elems[0],expr(tpl.e[1])));
			}
		}
		// Every value here is a single basis value, so measuring it changes nothing.
		if(prim=="measure"||prim=="M") return expr(arg);
		if(prim=="dup"){
			if(t.kind==CTy.Kind.tuple&&!t.elems.all!(x=>x.kind!=CTy.Kind.tuple)) unsupported(ce,"dup of a nested aggregate");
			return expr(arg); // scalars, packed bits and flat structs are D values
		}
		if(prim=="X"){
			if(t.kind!=CTy.Kind.scalar||t.bits!=1) unsupported(ce,"X on a value that is not a single bit");
			return "(("~expr(arg)~")^1)"; // a bit flip maps basis values to basis values
		}
		if(prim=="vector"){
			auto tpl=cast(TupleExp)arg;
			if(t.kind!=CTy.Kind.bits||!tpl||tpl.e.length!=2) unsupported(ce,"vector construction");
			return wrap(t,format("slqSub(0,(%s)&1)",expr(tpl.e[1])));
		}
		unsupported(ce,"primitive `"~prim~"`");
		assert(0);
	}

	void assign(Expression lhs,string value,CTy vt,bool define){
		if(auto ie=cast(IndexExp)lhs){
			// Write-back of one bit: the base keeps its name across versions.
			auto bid=cast(Identifier)ie.e;
			if(!bid||!bid.meaning) unsupported(lhs,"component write target");
			auto tb=cty(ie.e.type,ie.e);
			if(tb.kind==CTy.Kind.array){
				line(format("slqSet(%s,%s,%s);",local(bid.meaning.getName,tb,false),expr(ie.a),wrap(tb.elems[0],value)));
				return;
			}
			if(tb.kind==CTy.Kind.tuple||tb.bits==0) unsupported(lhs,"component write into this type");
			auto base=local(bid.meaning.getName,tb,false);
			line(format("%s = %s;",base,wrap(tb,format("slqSetBit(%s,%s,%s,%s)",base,expr(ie.a),value,tb.bits))));
			return;
		}
		if(auto id=cast(Identifier)lhs){
			auto t=cty(lhs.type,lhs);
			auto name=id.meaning?id.meaning.getName:id.name;
			// An assignment can retype a classical variable (`p=N+2` turns a `!𝔹`
			// into a `!ℕ`), and this node still carries the old type. As in the
			// interpreter, the value is stored as computed, never wrapped to it.
			if(slotClass(vt)==slotClass(t)){ line(local(name,vt,true)~" = "~value~";"); return; }
			line(local(name,t,true)~" = "~coerce(value,vt,t,lhs)~";");
			return;
		}
		if(auto tpl=cast(TupleExp)lhs){
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]=vt.cname()~" "~tmp~";";
			line(tmp~" = "~value~";");
			if(vt.kind==CTy.Kind.bits){
				enforce(vt.bits==tpl.e.length,"bit pattern mismatch");
				foreach(i,x;tpl.e) assign(x,format("cast(long)((cast(ulong)%s>>%s)&1)",tmp,i),CTy(CTy.Kind.scalar,1,false),define);
				return;
			}
			enforce(vt.kind==CTy.Kind.tuple&&vt.elems.length==tpl.e.length,"tuple pattern mismatch");
			foreach(i,x;tpl.e) assign(x,format("%s.f%s",tmp,i),vt.elems[i],define);
			return;
		}
		unsupported(lhs,"assignment target");
	}

	// Defining a variable from an array binds a hidden classical witness to its
	// length (`a := array(4,x)` has type `τ^n` with `n` the witness). Other
	// kinds of union witness are not supported.
	string openWitnesses(Expression at,VarDecl[] witnesses,Expression[] opened,string value,CTy vt){
		if(!witnesses.length) return value;
		auto tmp=format("t%s",tmpCounter++);
		locals[tmp]=vt.cname()~" "~tmp~";";
		line(tmp~" = "~value~";");
		foreach(i,w;witnesses){
			Expression o=i<opened.length?opened[i]:null;
			while(o) if(auto ct=cast(ClassicalTy)o) o=ct.inner; else break;
			if(vt.kind!=CTy.Kind.array||!cast(ArrayTy)o) unsupported(at,"union witnesses");
			line(local(w.getName,CTy(CTy.Kind.scalar,0,true),true)~" = cast(long)"~tmp~".length;");
		}
		return tmp;
	}

	// A loop may widen the type of a variable from outside (`i:=0` is a `!𝔹`
	// that the loop turns into a `!ℕ`). The frontend records these on the loop
	// body; as in the interpreter, they are applied once before the loop.
	void loopEntry(CompoundExp bdy){
		auto bs=bdy?cast(BlockScope)bdy.blscope_:null;
		if(!bs) return;
		foreach(c;bs.entryConversions){
			auto from=cty(c[1],bdy),to=cty(c[2],bdy);
			// Within one representation the slot is shared and nothing needs doing.
			if(slotClass(from)!=slotClass(to)) unsupported(bdy,"loop that changes the representation of `"~c[0].getName~"`");
		}
	}

	void stmt(Expression e){
		if(auto ce=cast(CompoundExp)e){ foreach(s;ce.s) stmt(s); return; }
		if(auto de=cast(DefineExp)e){
			if(de.isSwap) unsupported(e,"swap");
			auto v=openWitnesses(e,de.witnesses,de.opened,expr(de.e2),cty(de.e2.type,de.e2));
			assign(de.e1,v,cty(de.e2.type,de.e2),true);
			return;
		}
		if(auto ae=cast(AssignExp)e){
			auto v=openWitnesses(e,ae.witnesses,ae.opened,expr(ae.e2),cty(ae.e2.type,ae.e2));
			assign(ae.e1,v,cty(ae.e2.type,ae.e2),true);
			return;
		}
		// `x op= y`: only plain variables so far; the result takes x's type.
		static foreach(pair;[["AddAssignExp","slqAdd"],["SubAssignExp","slqSub"],["MulAssignExp","slqMul"],
		                     ["IDivAssignExp","slqFdiv"],["ModAssignExp","slqFmod"],["BitAndAssignExp","slqAnd"],
		                     ["BitOrAssignExp","slqOr"],["BitXorAssignExp","slqXor"]]){
			if(auto ce=mixin("cast("~pair[0]~")e")){
				auto id=cast(Identifier)ce.e1;
				if(!id||!id.meaning) unsupported(e,"compound assignment target");
				// `r+=n` can retype a classical variable (a `!𝔹` becomes a `!ℕ`).
				// The result has the type of the variable's new declaration, which
				// the frontend records on the assignment; this node has the old one.
				Expression newType=ce.e1.type;
				foreach(r;ce.replacements) if(r.previous is id.meaning) if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) newType=nd.vtype;
				auto t=cty(newType,ce.e1);
				if(t.kind!=CTy.Kind.scalar) unsupported(e,"compound assignment on a non-scalar");
				auto v=local(id.meaning.getName,t,false);
				auto rhs=expr(ce.e2);
				line(v~" = "~arith(t,pair[1],v,rhs)~";");
				return;
			}
		}
		if(auto we=cast(WithExp)e){ stmt(we.trans); stmt(we.bdy); stmt(we.itrans); return; }
		if(cast(ForgetExp)e) return; // nothing to uncompute for basis values
		if(auto re=cast(ReturnExp)e){ auto v=exprAs(re.e,curRet); line("return "~v~";"); return; }
		if(auto ie=cast(IteExp)e){
			line("if ("~expr(ie.cond)~") {"); indent++;
			stmt(ie.then); indent--;
			if(ie.othw&&ie.othw.s.length){ line("} else {"); indent++; stmt(ie.othw); indent--; }
			line("}");
			return;
		}
		if(auto fe=cast(ForExp)e){
			auto r=fe.aggr.isRange();
			if(!r.left||!r.right||r.step||!fe.var) unsupported(e,"loop form");
			auto vt=CTy(CTy.Kind.scalar,0,true);
			auto v=local(fe.var.name,vt,true);
			auto lo=expr(r.left),hi=expr(r.right);
			loopEntry(fe.bdy);
			line(format("for (%s = %s%s; %s %s %s; %s++) {",v,lo,r.leftExclusive?"+1":"",v,r.rightExclusive?"<":"<=",hi,v));
			indent++; stmt(fe.bdy); indent--;
			line("}");
			return;
		}
		if(auto ae=cast(AssertExp)e){
			import std.path: baseName;
			auto where=ae.loc.source?format("%s:%s",baseName(ae.loc.source.name).replace("\\","/").replace("\"","'"),ae.loc.line):"?";
			line(format("slqAssert(%s,\"%s\");",expr(ae.e),where));
			return;
		}
		if(auto we=cast(WhileExp)e){
			// The condition is re-evaluated each time round, statements included.
			loopEntry(we.bdy);
			line("for (;;) {"); indent++;
			line("if (!("~expr(we.cond)~")) break;");
			stmt(we.bdy); indent--;
			line("}");
			return;
		}
		if(auto re=cast(RepeatExp)e){
			auto n=format("t%s",tmpCounter++),i=format("t%s",tmpCounter++);
			locals[n]="long "~n~";"; locals[i]="long "~i~";";
			line(n~" = "~expr(re.num)~";");
			loopEntry(re.bdy);
			line(format("for (%s = 0; %s < %s; %s++) {",i,i,n,i)); indent++;
			stmt(re.bdy); indent--;
			line("}");
			return;
		}
		if(auto ce=cast(CatAssignExp)e){
			auto id=cast(Identifier)ce.e1;
			auto t=cty(ce.e1.type,ce.e1);
			if(!id||!id.meaning||t.kind!=CTy.Kind.array) unsupported(e,"concatenating assignment");
			line(local(id.meaning.getName,t,false)~" ~= "~exprAs(ce.e2,t)~";");
			return;
		}
		if(auto ce=cast(CommaExp)e){ stmt(ce.e1); stmt(ce.e2); return; }
		if(auto ce=cast(CallExp)e){ line("cast(void)("~call(ce)~");"); return; }
		unsupported(e,"statement");
	}

	void request(FunctionDef fd){
		if(fd in done) return;
		done[fd]=true;
		pending~=fd;
	}
	void emit(FunctionDef fd){
		auto savedLocals=locals; auto savedLines=lines; auto savedIndent=indent; auto savedTmp=tmpCounter; auto savedClasses=nameClass;
		locals=null; lines=null; indent=1; tmpCounter=0; nameClass=null;
		scope(exit){ locals=savedLocals; lines=savedLines; indent=savedIndent; tmpCounter=savedTmp; nameClass=savedClasses; }
		if(!fd.ftype||!fd.body_) unsupported(fd,"function without a body");
		auto inner=templateBody(fd);
		if(fd.isSquare&&!inner) unsupported(fd,"square function that is not a plain template");
		auto bodyFd=inner?inner:fd;
		if(!bodyFd.ftype||!bodyFd.body_) unsupported(fd,"function without a body");
		auto ret=cty(bodyFd.ftype.cod,fd);
		auto savedRet=curRet; curRet=ret;
		scope(exit) curRet=savedRet;
		string[] ps;
		bool[string] isParam;
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params){
			if(isUnit(p.vtype)) continue;
			auto t=cty(p.vtype,p);
			auto key=slotKey(p.getName,t);
			nameClass[p.getName]=slotClass(t);
			if(key in isParam) unsupported(fd,"template whose round parameter shadows a square parameter");
			isParam[key]=true;
			locals[key]="";
			// `const` array parameters are const in D too, so a stray write is a compile error.
			ps~=(t.kind==CTy.Kind.array&&p.isConst?"const(long)[]":t.cname())~" "~key;
		}
		stmt(bodyFd.body_);
		auto sig=ret.cname()~" "~fname(fd)~"("~ps.join(", ")~")";
		auto b=sig~" {\n";
		foreach(k;locals.keys.sort()) if(k !in isParam) b~="\t"~locals[k]~"\n";
		b~=lines.join("\n")~"\n\tassert(0,\"slq: control reached the end of a function\");\n}\n";
		bodies~=b;
	}

	// Structural identity of a type for the bracket rule below: classical and
	// quantum versions of a type are the same, ℕ and ℤ are not.
	static string pkey(Expression t){
		if(auto ct=cast(ClassicalTy)t) return pkey(ct.inner);
		if(isBoolTy(t)) return "B";
		if(auto it=isFixedIntTy(t)) return (it.isSigned?"i":"u")~it.bits.toString();
		if(t==ℕt(true)) return "N";
		if(t==ℤt(true)) return "Z";
		if(auto at=cast(ArrayTy)t) return "A("~pkey(at.next)~")";
		if(auto vt=cast(VectorTy)t) return "V"~vt.num.toString()~"("~pkey(vt.next)~")";
		if(auto tt=t.isTupleTy()) return "T("~iota(tt.length).map!(i=>pkey(tt[i])).join(",")~")";
		return t.toString();
	}
	// Formats like `silq --run` for values the interpreter treats as classical:
	// arrays and vectors in brackets; a tuple in brackets if it has components
	// and they all have the same type, else in parentheses; booleans as 1/0;
	// uint[64] unsigned; no spaces.
	string printer(Expression type,string v){
		while(auto ct=cast(ClassicalTy)type) type=ct.inner;
		auto t=cty(type,type);
		if(t.kind==CTy.Kind.scalar) return format("printf(\"%s\",%s);",t.bits==64&&!t.signed?"%llu":"%lld",v);
		if(t.kind==CTy.Kind.bits) return format("slqPrintBits(%s,%s);",v,t.bits);
		if(t.kind==CTy.Kind.array&&t.elems[0].kind==CTy.Kind.bits) return format("slqPrintBitsArr(%s,%s);",v,t.elems[0].bits);
		if(t.kind==CTy.Kind.array) return format("slqPrintArr(%s,%s);",v,t.elems[0].bits==64&&!t.elems[0].signed?"true":"false");
		auto tt=type.isTupleTy();
		enforce(tt&&tt.length==t.elems.length,"slq2d: cannot print a value of type "~type.toString());
		bool uniform=cast(VectorTy)type!is null;
		if(!uniform&&tt.length) uniform=iota(tt.length).all!(i=>pkey(tt[i])==pkey(tt[0]));
		auto s="putchar('"~(uniform?"[":"(")~"');";
		foreach(i;0..tt.length){
			if(i) s~=" putchar(',');";
			s~=" "~printer(tt[i],format("%s.f%s",v,i));
		}
		return s~" putchar('"~(uniform?"]":")")~"');";
	}
}

immutable string runtime=q"EOD
// Generated by slq2d; do not edit.
module slqmain;
import core.stdc.stdio : printf, putchar, fprintf, stderr;
import core.checkedint : adds, subs, muls;

noreturn slqFail(string msg){ throw new Exception("slq: "~msg); }
noreturn slqIndexFail(long i,size_t n){
	fprintf(stderr,"slq: index %lld of %llu\n",i,cast(ulong)n);
	throw new Exception("slq: index out of bounds");
}
void slqAssert(long c,string where){ if(!c) slqFail("assertion failed at "~where); }
pragma(inline,true){
	long slqAdd(long a,long b){ return cast(long)(cast(ulong)a+cast(ulong)b); }
	long slqSub(long a,long b){ return cast(long)(cast(ulong)a-cast(ulong)b); }
	long slqMul(long a,long b){ return cast(long)(cast(ulong)a*cast(ulong)b); }
	long slqAnd(long a,long b){ return a&b; }
	long slqOr(long a,long b){ return a|b; }
	long slqXor(long a,long b){ return a^b; }
	long slqZx(long v,int n){ return cast(long)(cast(ulong)v&((1UL<<n)-1)); }
	long slqSx(long v,int n){ return cast(long)(cast(ulong)v<<(64-n))>>(64-n); }
}
long slqAddZ(long a,long b){ bool o; auto r=adds(a,b,o); if(o) slqFail("overflow in unbounded integer arithmetic"); return r; }
long slqSubZ(long a,long b){ bool o; auto r=subs(a,b,o); if(o) slqFail("overflow in unbounded integer arithmetic"); return r; }
long slqMulZ(long a,long b){ bool o; auto r=muls(a,b,o); if(o) slqFail("overflow in unbounded integer arithmetic"); return r; }
long slqAt(const(long)[] a,long i){
	if(i<0||i>=a.length) slqIndexFail(i,a.length);
	return a[cast(size_t)i];
}
void slqSet(long[] a,long i,long v){
	if(i<0||i>=a.length) slqIndexFail(i,a.length);
	a[cast(size_t)i]=v;
}
void slqCheckLength(const(long)[] a,long n){ if(a.length!=n) slqFail("array length does not match its fixed-length type"); }
long slqArrToBits(const(long)[] a,int n){
	slqCheckLength(a,n);
	long r=0;
	foreach(i,x;a) r|=cast(long)((cast(ulong)x&1)<<i);
	return r;
}
bool slqSameU64(long u,long s){ return s>=0&&u==s; }
long slqNSub(long a,long b){ if(a<b) slqFail("natural subtraction below zero"); return a-b; }
long[] slqFill(long n,long v){
	if(n<0) slqFail("negative array length");
	auto a=new long[cast(size_t)n];
	a[]=v;
	return a;
}
long slqBit(long v,long i,int n){
	if(i<0||i>=n) slqFail("bit index out of range");
	return cast(long)((cast(ulong)v>>cast(uint)i)&1);
}
long slqSetBit(long v,long i,long b,int n){
	if(i<0||i>=n) slqFail("bit index out of range");
	return cast(long)((cast(ulong)v&~(1UL<<cast(uint)i))|((cast(ulong)b&1)<<cast(uint)i));
}
void slqPrintBits(long v,int n){
	putchar('[');
	foreach(i;0..n){ if(i) putchar(','); putchar('0'+cast(int)((cast(ulong)v>>i)&1)); }
	putchar(']');
}
void slqPrintBitsArr(const(long)[] a,int n){
	putchar('[');
	foreach(i,x;a){ if(i) putchar(','); slqPrintBits(x,n); }
	putchar(']');
}
void slqPrintArr(const(long)[] a,bool unsigned64){
	putchar('[');
	foreach(i,x;a){ if(i) putchar(','); if(unsigned64) printf("%llu",x); else printf("%lld",x); }
	putchar(']');
}
long slqFdiv(long a,long b){
	if(b==0) slqFail("division by zero");
	if(b==-1) return slqSub(0,a);
	long q=a/b; if((a%b!=0)&&((a<0)!=(b<0))) q--; return q;
}
long slqFmod(long a,long b){
	if(b==0) slqFail("modulo by zero");
	if(b==-1) return 0;
	long r=a%b; if(r!=0&&((r<0)!=(b<0))) r+=b; return r;
}
EOD";

// The Silq library directory this binary was built against (see the Makefile).
enum defaultLibrary=import("slq2d_config.txt").strip;

immutable string usage="usage: slq2d [OPTIONS] FILE.slq ENTRY...
       slq2d [OPTIONS] --run=EXPR FILE.slq...

Emits a D program that prints the value of each zero-argument ENTRY, or of
EXPR evaluated with the given files imported, formatted like `silq --run`.

  --run=EXPR       evaluate EXPR instead of named entries
  -o FILE          write the D program to FILE instead of standard output
  --library=DIR    Silq library directory (default: $SILQ_LIBRARY, else the one
                   this binary was built against)
  --help           show this text
";

int main(string[] args){
	string runExp, outPath, library;
	string[] positional;
	for(size_t i=1;i<args.length;i++){
		auto a=args[i];
		if(a=="--help"){ write(usage); return 0; }
		else if(a.startsWith("--run=")) runExp=a["--run=".length..$];
		else if(a.startsWith("--library=")) library=a["--library=".length..$];
		else if(a=="-o"&&i+1<args.length) outPath=args[++i];
		else if(a.startsWith("-")&&a.length>1){ stderr.writeln("slq2d: unknown option ",a,"\n",usage); return 2; }
		else positional~=a;
	}
	if(!positional.length||(!runExp&&positional.length<2)){ stderr.write(usage); return 2; }
	if(!library){
		import std.process: environment;
		library=environment.get("SILQ_LIBRARY",defaultLibrary);
	}
	astopt.importPath~=library;
	ErrorHandler err=new VerboseErrorHandler();
	auto em=new Emitter;
	FunctionDef[] entries;
	if(runExp){
		// As `silq --run=EXPR`: a synthetic nullary function in a scope that imports the files.
		import ast.semantic_: makeLambdaBody, semantic;
		auto exp=parseExpression(new Source(".cli",runExp~"\0\0\0\0"),err);
		if(err.nerrors||!exp) return 1;
		auto toRun=new FunctionDef(new Identifier(Id.s!"`main"),[],true,null,makeLambdaBody(exp,exp.loc));
		toRun.loc=exp.loc;
		auto sc=new TopScope(".cli",err);
		sc.import_(getPreludeScope(err,toRun.loc));
		foreach(path;positional){
			Expression[] exprs; TopScope tsc;
			if(auto r=importModule(path,err,exprs,tsc,toRun.loc)) return r;
			if(tsc) sc.import_(tsc);
		}
		semantic([cast(Expression)toRun],sc);
		if(err.nerrors) return 1;
		entries=[toRun];
	}else{
		TopScope sc; Expression[] exprs;
		if(auto r=importModule(positional[0],err,exprs,sc,Location.init)) return r;
		if(err.nerrors) return 1;
		FunctionDef[string] byName;
		foreach(e;exprs) if(auto fd=cast(FunctionDef)e) byName[fd.name.name]=fd;
		foreach(name;positional[1..$]){
			auto pfd=name in byName;
			if(pfd is null){ stderr.writeln("slq2d: no such function: ",name); return 1; }
			entries~=*pfd;
		}
	}
	string mainBody;
	try{
		foreach(fd;entries){
			enforce(fd.params.all!(p=>Emitter.isUnit(p.vtype)),"slq2d: entry "~fd.name.name~" must take no arguments");
			em.request(fd);
			auto t=em.cty(fd.ftype.cod,fd);
			mainBody~=format("\t{ %s r = %s(); %s putchar('\\n'); }\n",t.cname(),Emitter.fname(fd),em.printer(fd.ftype.cod,"r"));
		}
		while(em.pending.length){
			auto fd=em.pending[0];
			em.pending=em.pending[1..$];
			em.emit(fd);
		}
	}catch(Exception ex){
		stderr.writeln(ex.msg);
		return 1;
	}
	auto o=outPath?File(outPath,"w"):stdout;
	o.write(runtime);
	foreach(x;em.structDecls) o.writeln(x);
	foreach(g;em.globalDecls) o.writeln(g);
	foreach(b;em.bodies) o.write(b);
	o.writeln("void main(){\n",mainBody,"}");
	return 0;
}
