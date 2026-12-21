// slq2c: translate type-checked, lifted Silq functions into C.
//
// A reference executor, not a general Silq backend. It links Silq's own
// frontend, so parsing, typing and lowering are Silq's; only the walk over the
// lowered tree and the C emission live here. Every value is treated as a
// computational-basis value, which is sound for lifted (classical-reversible)
// code. Gates, phases and measurement are rejected.
//
// Build against a Silq source checkout: `make SILQ_SRC=/path/to/silq`.
// Unsupported constructs are a hard error rather than a best-effort guess.

import std.stdio, std.conv, std.algorithm, std.array, std.string, std.format;
import std.exception: enforce;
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
	throw new Unsupported(format("slq2c: unsupported %s `%s` (%s)",what,e?shorten(e.toString()):"null",e?typeid(e).name:"null"),e);
}
string shorten(string s){
	s=s.replace("\n"," ");
	return s.length>60?s[0..60]~"…":s;
}

// C-side shape of a Silq type. Scalars all live in an int64_t and are wrapped
// to their declared width after each operation.
struct CTy{
	enum Kind{ scalar, tuple, bits, array } // bits: 𝔹^n packed LSB-first in one word; array: elems[0] is the element
	Kind kind;
	int bits;       // scalar: 1 for 𝔹, n for (u)int[n], 0 for unbounded classical ℕ/ℤ
	bool signed;
	CTy[] elems;    // tuple
	string cname()const{
		if(kind==Kind.array) return "struct slq_arr";
		if(kind!=Kind.tuple) return "int64_t";
		return "struct "~tupleName();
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
	string[] protos, bodies;
	bool[FunctionDef] done;
	FunctionDef[] pending;
	Expression[string] globalInit; // top-level table name -> initializer
	bool[string] globalDone;
	string[] globalDecls;

	static string intLiteral(BigInt v,CTy el){
		// Stored as the element's bit pattern in an int64_t.
		if(v>BigInt(long.max)) return "(int64_t)UINT64_C("~text(v)~")";
		if(v==BigInt(long.min)) return "INT64_MIN";
		return "INT64_C("~text(v)~")";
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
		if(t.kind!=CTy.Kind.array) unsupported(at,"non-array top-level variable");
		Expression init=*pinit;
		while(auto ta=cast(TypeAnnotationExp)init) init=ta.e;
		auto ve=cast(VectorExp)init;
		if(!ve) unsupported(at,"top-level initializer that is not an array literal");
		auto el=t.elems[0];
		auto d=appender!string;
		d.put("static const int64_t "~sym~"_data[] = {");
		foreach(i,x;ve.e){
			BigInt v;
			if(!constValue(x,v)) unsupported(x,"non-constant table entry");
			if(i) d.put(",");
			if(i%16==0) d.put("\n\t");
			d.put(intLiteral(v,el));
		}
		if(!ve.e.length) d.put("0");
		d.put(format("\n};\nstatic const struct slq_arr %s = { %s, (int64_t*)%s_data };",sym,ve.e.length,sym));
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
			auto r=CTy(CTy.Kind.tuple);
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
		if(!t.elems.length) s~=" char unit;";
		structDecls~=s~" };";
	}

	// Wrap an int64_t expression to the range of a scalar type.
	static string wrap(CTy t,string code){
		assert(t.kind!=CTy.Kind.tuple);
		if(t.bits==0||t.bits==64) return code;
		if(t.bits==1&&!t.signed) return "((int64_t)(("~code~")&1))";
		return format("%s(%s,%s)",t.signed?"SLQ_SX":"SLQ_ZX",code,t.bits);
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
	// in the interpreter, so locals are keyed by name and C type.
	string[string] locals; // key -> declaration
	string[] lines;
	int indent;
	int tmpCounter;
	void line(string s){ lines~="\t".replicate(indent)~s; }
	string local(string name,CTy t,bool define){
		auto key="v_"~mangle(name)~"__"~t.key();
		if(key !in locals){
			if(!define) throw new Exception("slq2c: read of `"~name~"` at C type "~t.key()~" before any definition at that type");
			locals[key]=t.cname()~" "~key~";";
		}
		return key;
	}

	string binop(Expression e,string op,Expression a,Expression b){
		auto t=cty(e.type,e);
		enforce(t.kind==CTy.Kind.scalar,"non-scalar arithmetic");
		return wrap(t,format("%s(%s,%s)",op,expr(a),expr(b)));
	}
	string cmp(string op,Expression a,Expression b){
		auto ta=cty(a.type,a),tb=cty(b.type,b);
		enforce(ta.kind==CTy.Kind.scalar&&tb.kind==CTy.Kind.scalar,"non-scalar comparison");
		// int64_t holds every supported value exactly except uint[64] above 2^63-1.
		if((ta.bits==64&&!ta.signed)||(tb.bits==64&&!tb.signed)) throw new Exception("slq2c: ordering comparison on uint[64] is not supported");
		return format("((int64_t)((%s)%s(%s)))",expr(a),op,expr(b));
	}

	string expr(Expression e){
		auto r=expr1(e);
		// Arrays are pointer+length in C: copy exactly where Silq duplicates.
		if(e.implicitDup&&e.type&&cty(e.type,e).kind==CTy.Kind.array) r="slq_array_dup("~r~")";
		return r;
	}
	string expr1(Expression e){
		if(auto le=cast(LiteralExp)e){
			auto v=le.asIntegerConstant();
			if(!v) unsupported(e,"literal");
			return "INT64_C("~text(v.get())~")";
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
			if(to_.kind!=CTy.Kind.tuple&&from.kind!=CTy.Kind.tuple){
				if((to_.kind==CTy.Kind.bits||from.kind==CTy.Kind.bits)&&to_.bits!=from.bits) unsupported(e,"bit-vector conversion of differing width");
				return wrap(to_,expr(ta.e));
			}
			if(to_.key()==from.key()) return expr(ta.e);
			unsupported(e,"conversion");
		}
		if(auto x=cast(AddExp)e) return binop(e,"SLQ_ADD",x.e1,x.e2);
		if(auto x=cast(SubExp)e) return binop(e,"SLQ_SUB",x.e1,x.e2);
		if(auto x=cast(MulExp)e) return binop(e,"SLQ_MUL",x.e1,x.e2);
		if(auto x=cast(IDivExp)e) return binop(e,"slq_fdiv",x.e1,x.e2);
		if(auto x=cast(ModExp)e) return binop(e,"slq_fmod",x.e1,x.e2);
		if(auto x=cast(BitAndExp)e) return binop(e,"SLQ_AND",x.e1,x.e2);
		if(auto x=cast(BitOrExp)e) return binop(e,"SLQ_OR",x.e1,x.e2);
		if(auto x=cast(BitXorExp)e) return binop(e,"SLQ_XOR",x.e1,x.e2);
		if(auto x=cast(UMinusExp)e) return wrap(cty(e.type,e),"SLQ_SUB(0,"~expr(x.e)~")");
		if(auto x=cast(UNotExp)e) return "((int64_t)!("~expr(x.e)~"))";
		if(auto x=cast(LtExp)e) return cmp("<",x.e1,x.e2);
		if(auto x=cast(LeExp)e) return cmp("<=",x.e1,x.e2);
		if(auto x=cast(GtExp)e) return cmp(">",x.e1,x.e2);
		if(auto x=cast(GeExp)e) return cmp(">=",x.e1,x.e2);
		if(auto x=cast(EqExp)e) return format("((int64_t)((%s)==(%s)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(NeqExp)e) return format("((int64_t)((%s)!=(%s)))",expr(x.e1),expr(x.e2));
		// Both operands are evaluated, as in the interpreter: no short circuit.
		if(auto x=cast(AndExp)e) return format("((int64_t)((%s)&(%s)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(OrExp)e) return format("((int64_t)((%s)|(%s)))",expr(x.e1),expr(x.e2));
		// `&&` and `||` are eager as well: the interpreter evaluates the right
		// operand even when the left decides the result (an out-of-range index
		// there is an error), so the C must not short-circuit either.
		if(auto x=cast(AndThenExp)e) return format("((int64_t)(((%s)!=0)&((%s)!=0)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(OrElseExp)e) return format("((int64_t)(((%s)!=0)|((%s)!=0)))",expr(x.e1),expr(x.e2));
		if(auto x=cast(CatExp)e){
			auto t=cty(e.type,e),ta=cty(x.e1.type,x.e1),tb=cty(x.e2.type,x.e2);
			if(t.kind!=CTy.Kind.bits||ta.kind!=CTy.Kind.bits||tb.kind!=CTy.Kind.bits) unsupported(e,"concatenation");
			enforce(ta.bits+tb.bits==t.bits,"concatenation width mismatch");
			return wrap(t,format("SLQ_OR(%s,(int64_t)((uint64_t)(%s)<<%s))",expr(x.e1),expr(x.e2),ta.bits));
		}
		if(auto se=cast(SliceExp)e){
			auto t=cty(e.type,e),tb=cty(se.e.type,se.e);
			if(t.kind!=CTy.Kind.bits||tb.kind!=CTy.Kind.bits) unsupported(e,"slice");
			auto lo=cast(LiteralExp)se.l;
			if(!lo||!lo.asIntegerConstant()) unsupported(e,"slice with non-literal bound");
			auto l=lo.asIntegerConstant().get().toLong();
			enforce(0<=l&&l+t.bits<=tb.bits,"slice out of range");
			return wrap(t,format("(int64_t)((uint64_t)(%s)>>%s)",expr(se.e),l));
		}
		if(auto ie=cast(IndexExp)e){
			auto tb=cty(ie.e.type,ie.e);
			if(tb.kind==CTy.Kind.array) return format("slq_at(%s,%s)",expr(ie.e),expr(ie.a));
			if(tb.kind==CTy.Kind.tuple) unsupported(e,"tuple index");
			if(tb.bits==0) unsupported(e,"bit index into an unbounded integer");
			return format("slq_bit(%s,%s,%s)",expr(ie.e),expr(ie.a),tb.bits);
		}
		if(auto te=cast(TupleExp)e){
			auto t=cty(e.type,e);
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]=t.cname()~" "~tmp~";";
			if(t.kind==CTy.Kind.bits){
				line(tmp~" = 0;");
				foreach(i,x;te.e) line(format("%s |= (int64_t)(((uint64_t)(%s)&1)<<%s);",tmp,expr(x),i));
				return tmp;
			}
			foreach(i,x;te.e) line(format("%s.f%s = %s;",tmp,i,expr(x)));
			return tmp;
		}
		if(auto ie=cast(IteExp)e){
			auto t=cty(e.type,e);
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]=t.cname()~" "~tmp~";";
			line("if ("~expr(ie.cond)~") {"); indent++;
			line(tmp~" = "~blockValue(ie.then)~";"); indent--;
			line("} else {"); indent++;
			line(tmp~" = "~blockValue(ie.othw)~";"); indent--;
			line("}");
			return tmp;
		}
		if(auto le=cast(LetExp)e){
			foreach(s;le.s.s) stmt(s);
			return expr(le.e);
		}
		if(auto fe=cast(FieldExp)e){
			if(fe.f.name!="length"||cty(fe.e.type,fe.e).kind!=CTy.Kind.array) unsupported(e,"field access");
			return "("~expr(fe.e)~").n";
		}
		if(auto ce=cast(CallExp)e) return call(ce);
		unsupported(e,"expression");
		assert(0);
	}
	// Value of a branch of a conditional expression: statements, then a result.
	string blockValue(CompoundExp c){
		enforce(c&&c.s.length,"empty branch in conditional expression");
		foreach(s;c.s[0..$-1]) stmt(s);
		return expr(c.s[$-1]);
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
			foreach(i,a;splitArgs(sfd,sq.arg)) if(!isUnit(sfd.params[i].vtype)) cargs~=expr(a);
			foreach(i,a;splitArgs(inner,ce.arg)) if(!isUnit(inner.params[i].vtype)) cargs~=expr(a);
			return fname(sfd)~"("~cargs.join(",")~")";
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
		foreach(i,a;args) if(!isUnit(fd.params[i].vtype)) cargs~=expr(a);
		return fname(fd)~"("~cargs.join(",")~")";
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
			case "dup","vector","array": return fd.name.name;
			default: return null;
		}
	}
	string primitive(CallExp ce,string prim,Expression arg){
		auto t=cty(ce.type,ce);
		if(t.kind==CTy.Kind.array){
			if(prim=="dup") return "slq_array_dup("~expr(arg)~")";
			if(prim=="array"||prim=="vector"){
				auto tpl=cast(TupleExp)arg;
				if(!tpl||tpl.e.length!=2) unsupported(ce,"array construction");
				return format("slq_array_fill(%s,%s)",expr(tpl.e[0]),wrap(t.elems[0],expr(tpl.e[1])));
			}
		}
		if(prim=="dup"){
			if(t.kind==CTy.Kind.tuple&&!t.elems.all!(x=>x.kind!=CTy.Kind.tuple)) unsupported(ce,"dup of a nested aggregate");
			return expr(arg); // scalars, packed bits and flat structs are C values
		}
		if(prim=="vector"){
			auto tpl=cast(TupleExp)arg;
			if(t.kind!=CTy.Kind.bits||!tpl||tpl.e.length!=2) unsupported(ce,"vector construction");
			return wrap(t,format("SLQ_SUB(0,(%s)&1)",expr(tpl.e[1])));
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
				line(format("slq_set(%s,%s,%s);",local(bid.meaning.getName,tb,false),expr(ie.a),wrap(tb.elems[0],value)));
				return;
			}
			if(tb.kind==CTy.Kind.tuple||tb.bits==0) unsupported(lhs,"component write into this type");
			auto base=local(bid.meaning.getName,tb,false);
			line(format("%s = %s;",base,wrap(tb,format("slq_setbit(%s,%s,%s,%s)",base,expr(ie.a),value,tb.bits))));
			return;
		}
		if(auto id=cast(Identifier)lhs){
			auto t=cty(lhs.type,lhs);
			enforce(t.key()==vt.key()||(t.kind==CTy.Kind.scalar&&vt.kind==CTy.Kind.scalar),"type mismatch in assignment to "~id.name);
			auto name=id.meaning?id.meaning.getName:id.name;
			line(local(name,t,true)~" = "~(t.kind==CTy.Kind.scalar||t.kind==CTy.Kind.bits?wrap(t,value):value)~";");
			return;
		}
		if(auto tpl=cast(TupleExp)lhs){
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]=vt.cname()~" "~tmp~";";
			line(tmp~" = "~value~";");
			if(vt.kind==CTy.Kind.bits){
				enforce(vt.bits==tpl.e.length,"bit pattern mismatch");
				foreach(i,x;tpl.e) assign(x,format("(int64_t)(((uint64_t)%s>>%s)&1)",tmp,i),CTy(CTy.Kind.scalar,1,false),define);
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
			line(local(w.getName,CTy(CTy.Kind.scalar,0,true),true)~" = "~tmp~".n;");
		}
		return tmp;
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
		static foreach(pair;[["AddAssignExp","SLQ_ADD"],["SubAssignExp","SLQ_SUB"],["MulAssignExp","SLQ_MUL"],
		                     ["IDivAssignExp","slq_fdiv"],["ModAssignExp","slq_fmod"],["BitAndAssignExp","SLQ_AND"],
		                     ["BitOrAssignExp","SLQ_OR"],["BitXorAssignExp","SLQ_XOR"]]){
			if(auto ce=mixin("cast("~pair[0]~")e")){
				auto id=cast(Identifier)ce.e1;
				if(!id||!id.meaning) unsupported(e,"compound assignment target");
				auto t=cty(ce.e1.type,ce.e1);
				if(t.kind!=CTy.Kind.scalar) unsupported(e,"compound assignment on a non-scalar");
				auto v=local(id.meaning.getName,t,false);
				auto rhs=expr(ce.e2);
				line(v~" = "~wrap(t,pair[1]~"("~v~","~rhs~")")~";");
				return;
			}
		}
		if(auto we=cast(WithExp)e){ stmt(we.trans); stmt(we.bdy); stmt(we.itrans); return; }
		if(cast(ForgetExp)e) return; // nothing to uncompute for basis values
		if(auto re=cast(ReturnExp)e){ line("return "~expr(re.e)~";"); return; }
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
			line(format("for (%s = %s%s; %s %s %s; %s++) {",v,lo,r.leftExclusive?"+1":"",v,r.rightExclusive?"<":"<=",hi,v));
			indent++; stmt(fe.bdy); indent--;
			line("}");
			return;
		}
		if(auto ae=cast(AssertExp)e){ line("SLQ_ASSERT("~expr(ae.e)~");"); return; }
		unsupported(e,"statement");
	}

	void request(FunctionDef fd){
		if(fd in done) return;
		done[fd]=true;
		pending~=fd;
	}
	void emit(FunctionDef fd){
		auto savedLocals=locals; auto savedLines=lines; auto savedIndent=indent; auto savedTmp=tmpCounter;
		locals=null; lines=null; indent=1; tmpCounter=0;
		scope(exit){ locals=savedLocals; lines=savedLines; indent=savedIndent; tmpCounter=savedTmp; }
		if(!fd.ftype||!fd.body_) unsupported(fd,"function without a body");
		auto inner=templateBody(fd);
		if(fd.isSquare&&!inner) unsupported(fd,"square function that is not a plain template");
		auto bodyFd=inner?inner:fd;
		if(!bodyFd.ftype||!bodyFd.body_) unsupported(fd,"function without a body");
		auto ret=cty(bodyFd.ftype.cod,fd);
		string[] ps;
		bool[string] isParam;
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params){
			if(isUnit(p.vtype)) continue;
			auto t=cty(p.vtype,p);
			auto key="v_"~mangle(p.getName)~"__"~t.key();
			if(key in isParam) unsupported(fd,"template whose round parameter shadows a square parameter");
			isParam[key]=true;
			locals[key]="";
			ps~=t.cname()~" "~key;
		}
		stmt(bodyFd.body_);
		auto sig="static "~ret.cname()~" "~fname(fd)~"("~(ps.length?ps.join(", "):"void")~")";
		protos~=sig~";";
		auto b=sig~" {\n";
		foreach(k;locals.keys.sort()) if(k !in isParam) b~="\t"~locals[k]~"\n";
		b~=lines.join("\n")~"\n\tslq_unreachable();\n}\n";
		bodies~=b;
	}

	string printer(CTy t,string v){
		if(t.kind==CTy.Kind.scalar) return format("printf(\"%%lld\",(long long)(%s));",v);
		if(t.kind==CTy.Kind.bits) return format("slq_print_bits(%s,%s);",v,t.bits);
		if(t.kind==CTy.Kind.array) return format("slq_print_arr(%s);",v);
		auto s="putchar('[');";
		foreach(i,x;t.elems){
			if(i) s~=" putchar(',');";
			s~=" "~printer(x,format("%s.f%s",v,i));
		}
		return s~" putchar(']');";
	}
}

immutable string runtime=q"C
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define SLQ_ADD(a,b) ((int64_t)((uint64_t)(a)+(uint64_t)(b)))
#define SLQ_SUB(a,b) ((int64_t)((uint64_t)(a)-(uint64_t)(b)))
#define SLQ_MUL(a,b) ((int64_t)((uint64_t)(a)*(uint64_t)(b)))
#define SLQ_AND(a,b) ((int64_t)((uint64_t)(a)&(uint64_t)(b)))
#define SLQ_OR(a,b)  ((int64_t)((uint64_t)(a)|(uint64_t)(b)))
#define SLQ_XOR(a,b) ((int64_t)((uint64_t)(a)^(uint64_t)(b)))
#define SLQ_ZX(v,n) ((int64_t)((uint64_t)(v)&((UINT64_C(1)<<(n))-1)))
#define SLQ_SX(v,n) ((int64_t)((uint64_t)(v)<<(64-(n)))>>(64-(n)))
#define SLQ_ASSERT(c) do{ if(!(c)){ fprintf(stderr,"slq: assertion failed\n"); abort(); } }while(0)
static void slq_unreachable(void){ fprintf(stderr,"slq: control reached the end of a function\n"); abort(); }
struct slq_arr { int64_t n; int64_t *p; };
static int64_t slq_at(struct slq_arr a,int64_t i){
	if(i<0||i>=a.n){ fprintf(stderr,"slq: index out of bounds (%lld of %lld)\n",(long long)i,(long long)a.n); abort(); }
	return a.p[i];
}
static void slq_set(struct slq_arr a,int64_t i,int64_t v){
	if(i<0||i>=a.n){ fprintf(stderr,"slq: index out of bounds (%lld of %lld)\n",(long long)i,(long long)a.n); abort(); }
	a.p[i]=v;
}
// Allocation is a plain malloc with no reclamation yet: adequate for small
// checks, to be replaced by a per-step arena before long runs.
static struct slq_arr slq_array_fill(int64_t n,int64_t v){
	if(n<0){ fprintf(stderr,"slq: negative array length\n"); abort(); }
	struct slq_arr a={n,(int64_t*)malloc((size_t)(n?n:1)*sizeof(int64_t))};
	if(!a.p){ fprintf(stderr,"slq: out of memory\n"); abort(); }
	for(int64_t i=0;i<n;i++) a.p[i]=v;
	return a;
}
static struct slq_arr slq_array_dup(struct slq_arr s){
	struct slq_arr a={s.n,(int64_t*)malloc((size_t)(s.n?s.n:1)*sizeof(int64_t))};
	if(!a.p){ fprintf(stderr,"slq: out of memory\n"); abort(); }
	for(int64_t i=0;i<s.n;i++) a.p[i]=s.p[i];
	return a;
}
static void slq_print_arr(struct slq_arr a){
	putchar('['); for(int64_t i=0;i<a.n;i++){ if(i) putchar(','); printf("%lld",(long long)a.p[i]); } putchar(']');
}
static int64_t slq_bit(int64_t v,int64_t i,int n){
	if(i<0||i>=n){ fprintf(stderr,"slq: bit index %lld out of range for width %d\n",(long long)i,n); abort(); }
	return (int64_t)(((uint64_t)v>>i)&1);
}
static int64_t slq_setbit(int64_t v,int64_t i,int64_t b,int n){
	if(i<0||i>=n){ fprintf(stderr,"slq: bit index %lld out of range for width %d\n",(long long)i,n); abort(); }
	return (int64_t)(((uint64_t)v&~(UINT64_C(1)<<i))|(((uint64_t)b&1)<<i));
}
static void slq_print_bits(int64_t v,int n){
	putchar('['); for(int i=0;i<n;i++){ if(i) putchar(','); putchar('0'+(int)(((uint64_t)v>>i)&1)); } putchar(']');
}
static int64_t slq_fdiv(int64_t a,int64_t b){
	if(b==0){ fprintf(stderr,"slq: division by zero\n"); abort(); }
	if(b==-1) return SLQ_SUB(0,a);
	int64_t q=a/b; if((a%b!=0)&&((a<0)!=(b<0))) q--; return q;
}
static int64_t slq_fmod(int64_t a,int64_t b){
	if(b==0){ fprintf(stderr,"slq: modulo by zero\n"); abort(); }
	if(b==-1) return 0;
	int64_t r=a%b; if(r!=0&&((r<0)!=(b<0))) r+=b; return r;
}
C";

int main(string[] args){
	if(args.length<4){
		stderr.writeln("usage: slq2c SILQ_LIBRARY_DIR FILE.slq ENTRY...\n  Emits C for each zero-argument ENTRY and a main that prints its result.");
		return 2;
	}
	astopt.importPath~=args[1];
	ErrorHandler err=new VerboseErrorHandler();
	TopScope sc; Expression[] exprs;
	if(auto r=importModule(args[2],err,exprs,sc,Location.init)) return r;
	if(err.nerrors) return 1;
	FunctionDef[string] byName;
	foreach(e;exprs) if(auto fd=cast(FunctionDef)e) byName[fd.name.name]=fd;
	auto em=new Emitter;
	foreach(e;exprs) if(auto de=cast(DefineExp)e) if(auto id=cast(Identifier)de.e1) if(id.meaning) em.globalInit[id.meaning.getName]=de.e2;
	string mainBody;
	try{
		foreach(name;args[3..$]){
			auto pfd=name in byName;
			enforce(pfd!is null,"no such function: "~name);
			auto fd=*pfd;
			enforce(fd.params.all!(p=>Emitter.isUnit(p.vtype)),"entry "~name~" must take no arguments");
			em.request(fd);
			auto t=em.cty(fd.ftype.cod,fd);
			mainBody~=format("\t{ %s r = %s(); %s putchar('\\n'); }\n",t.cname(),Emitter.fname(fd),em.printer(t,"r"));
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
	write(runtime);
	foreach(s;em.structDecls) writeln(s);
	foreach(g;em.globalDecls) writeln(g);
	foreach(p;em.protos) writeln(p);
	foreach(b;em.bodies) write(b);
	writeln("int main(void){\n",mainBody,"\treturn 0;\n}");
	return 0;
}
