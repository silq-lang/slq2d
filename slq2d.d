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
	string local(string name,CTy t,bool define,bool quantum=false){
		if(quantum&&branch){
			if(kernel is null) throw new Exception("slq2d: unsupported: quantum variable `"~name~"` used outside a per-branch statement");
			return column(name,t)~".v["~kernel~"]";
		}
		auto cls=slotClass(t);
		if(auto known=name in nameClass){
			if(*known!=cls) throw new Exception("slq2d: unsupported: variable `"~name~"` is used at two representations ("~*known~" and "~cls~") in one function");
		}else{
			if(!define) throw new Exception("slq2d: read of `"~name~"` before any definition");
			nameClass[name]=cls;
		}
		auto key=slotKey(name,t);
		if(kernel!is null){
			// A per-row statement may read the function's classical variables
			// and define its own, nothing else: a classical variable that a
			// quantum condition would turn quantum is not supported.
			if(define&&key in enclosing) throw new Exception("slq2d: unsupported: classical variable `"~name~"` assigned by a statement that runs once per branch");
			if(define&&name in quantumNames) throw new Exception("slq2d: unsupported: classical variable `"~name~"` that a quantum condition turns quantum");
			if(key !in locals&&key !in enclosing){ locals[key]=t.cname()~" "~key~";"; rowLocal[key]=true; }
			return key;
		}
		if(key !in locals){
			if(key in rowLocal&&!define) throw new Exception("slq2d: unsupported: classical variable `"~name~"` defined by a statement that runs once per branch");
			locals[key]=t.cname()~" "~key~";";
		}
		return key;
	}
	bool[string] quantumNames; // per function: names that are quantum variables somewhere in it
	bool[string] quantumBorn;  // per function: names defined as a quantum variable as a whole
	bool[string] rowLocal;     // per function: classical variables of per-row statements

	// ---- Superposition ----
	// A function that applies a gate, or that measures in a program where some
	// function applies one, is emitted in "branch mode": the state is a list
	// of rows (basis states with amplitudes), each of its quantum variables is
	// a column with one value per row, and a statement without gates runs as a
	// nested D function called once per row. Everything else is unchanged.
	bool branch;             // emitting a branch-mode function
	bool hasGates;           // some function reachable from an entry applies a gate
	string kernel;           // row index while emitting a per-row statement, else null
	string mask="null";      // column of the enclosing quantum conditions
	bool retQuantum;         // the function being emitted returns one value per row
	string[string] columns;  // column -> "" for a parameter, else non-empty
	string[string] enclosing;// the function's locals while a per-row statement is emitted
	int kernelCounter;
	int[FunctionDef] effectMemo;
	static bool isQuantum(Expression t){ return t!is null&&!t.isClassical(); }
	// Every node below and including `e`. The undo part of a `with` is not
	// among a node's components, but it is code that runs.
	static void walk(Expression e,scope void delegate(Expression) visit){
		if(!e) return;
		visit(e);
		if(auto we=cast(WithExp)e){ walk(we.trans,visit); walk(we.bdy,visit); walk(we.itrans,visit); return; }
		foreach(x;e.components) walk(x,visit);
	}
	static bool any(Expression e,scope bool delegate(Expression) test){
		bool found=false;
		walk(e,(x){ if(!found&&test(x)) found=true; });
		return found;
	}
	static Expression bare(Expression e){
		while(auto ta=cast(TypeAnnotationExp)e) e=ta.e;
		return e;
	}
	static string gateName(FunctionDef fd){
		auto prim=isPrimitive(fd);
		switch(prim){ case "H","Y","Z","P","rX","rY": return prim; default: }
		// The prelude's `rotZ` wraps its primitive in a nested function.
		return isInPrelude(fd)&&fd.name&&fd.name.name=="rotZ"?"rZ":null;
	}
	static bool measures(FunctionDef fd){ auto prim=preludeBuiltin(fd); return prim=="measure"||prim=="M"; }
	static FunctionDef callee(CallExp ce){
		auto target=unwrap(ce.e);
		if(auto sq=cast(CallExp)target) if(sq.isSquare) target=unwrap(sq.e);
		auto id=cast(Identifier)target;
		return id?cast(FunctionDef)id.meaning:null;
	}
	// Bit 0: applies a gate; bit 1: measures. Over everything the function
	// calls: a least fixed point, so that recursion cannot hide an effect.
	FunctionDef[][FunctionDef] callGraph;
	void explore(FunctionDef fd){
		if(fd in callGraph) return;
		callGraph[fd]=[];
		effectMemo[fd]=gateName(fd)?1:measures(fd)?2:0;
		if(effectMemo[fd]) return;
		auto inner=templateBody(fd);
		auto bdy=inner?inner.body_:fd.body_;
		if(!bdy) return;
		walk(bdy,(sub){ if(auto ce=cast(CallExp)sub) if(auto g=callee(ce)){ callGraph[fd]~=g; explore(g); } });
	}
	int effect(FunctionDef fd){
		if(fd !in callGraph){
			explore(fd);
			for(bool changed=true;changed;){
				changed=false;
				foreach(f,gs;callGraph){
					auto r=effectMemo[f];
					foreach(g;gs) r|=effectMemo[g];
					if(r!=effectMemo[f]){ effectMemo[f]=r; changed=true; }
				}
			}
		}
		return effectMemo[fd];
	}
	bool needsBranch(FunctionDef fd){ return hasGates&&effect(fd)!=0&&!gateName(fd)&&!preludeBuiltin(fd); }
	string column(string name,CTy t){
		if(slotClass(t)!="L") throw new Exception("slq2d: unsupported: quantum array or tuple variable `"~name~"` in a function that works on a superposition");
		auto key="q_"~mangle(name);
		if(key !in columns) columns[key]="local";
		return key;
	}
	string columnOf(Expression e){
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||cast(FunctionDef)id.meaning||!isQuantum(e.type)) unsupported(e,"quantum operand that is not a variable");
		return column(id.meaning.getName,cty(e.type,e));
	}
	bool isColumn(Expression e){
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||cast(FunctionDef)id.meaning||!isQuantum(e.type)) return false;
		return !(id.meaning.scope_&&cast(TopScope)id.meaning.scope_);
	}
	bool mentionsQuantum(Expression e){ return any(e,x=>isColumn(x)); }
	// A gate, measurement, forget or return of its own, as opposed to through a call.
	bool direct(Expression e){
		bool bad(Expression x){
			if(cast(ForgetExp)x||cast(ReturnExp)x) return true;
			if(auto ce=cast(CallExp)x) if(auto fd=callee(ce)) return gateName(fd)||measures(fd);
			return false;
		}
		return any(e,x=>bad(x));
	}
	// No gate, measurement, forget or return inside: can run row by row.
	bool rowwise(Expression e){
		bool bad(Expression x){
			if(cast(ForgetExp)x||cast(ReturnExp)x) return true;
			if(auto ce=cast(CallExp)x) if(auto fd=callee(ce)) return gateName(fd)||measures(fd)||needsBranch(fd);
			return false;
		}
		return !any(e,x=>bad(x));
	}
	// Emits `emitBody` as a nested function of the row index and runs it over
	// the rows of the current mask. Variables it introduces are its own.
	void kernelBlock(void delegate() emitBody){
		enforce(kernel is null,"slq2d: nested per-row statement");
		auto name=format("k%s",kernelCounter++);
		auto outerLocals=locals, outerLines=lines, outerEnclosing=enclosing;
		locals=null; lines=null; enclosing=outerLocals; kernel="qi"; indent++;
		scope(failure){ kernel=null; }
		emitBody();
		auto inner=locals, bodyLines=lines;
		locals=outerLocals; lines=outerLines; enclosing=outerEnclosing; kernel=null; indent--;
		line("void "~name~"(size_t qi){");
		foreach(k;inner.keys.sort()) if(inner[k].length) line("\t"~inner[k]);
		lines~=bodyLines;
		line("}");
		line("qFor("~mask~",&"~name~");");
	}
	// Which columns a statement leaves holding a variable: the last thing that
	// happens to each. A use that is not a const lookup consumes the variable.
	void events(Expression e,ref string[] keys,ref bool[] live){
		void note(Expression x,bool on){
			x=bare(x);
			if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) note(y,on); return; }
			if(isColumn(x)){ keys~=columnOf(x); live~=on; }
		}
		if(auto we=cast(WithExp)e){ events(we.trans,keys,live); events(we.bdy,keys,live); events(we.itrans,keys,live); return; }
		if(auto ce=cast(CompoundExp)e) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVarsOnEntry) if(auto key=declColumn(d)){ keys~=key; live~=false; }
		if(auto de=cast(DefineExp)e){ events(de.e2,keys,live); note(de.e1,true); return; }
		if(auto ae=cast(AssignExp)e){ events(ae.e2,keys,live); note(ae.e1,true); return; }
		if(auto fe=cast(ForgetExp)e){ note(fe.var,false); return; }
		if(auto id=cast(Identifier)e){ if(isColumn(e)&&!(id.constLookup||id.implicitDup)) note(e,false); return; }
		static foreach(name;["AddAssignExp","SubAssignExp","MulAssignExp","IDivAssignExp","ModAssignExp","BitAndAssignExp","BitOrAssignExp","BitXorAssignExp","CatAssignExp"]){
			if(auto ce=mixin("cast("~name~")e")){ events(ce.e2,keys,live); return; }
		}
		foreach(x;e.components) events(x,keys,live);
		if(auto ce=cast(CompoundExp)e) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(auto key=declColumn(d)){ keys~=key; live~=false; }
	}
	string declColumn(Declaration d){
		auto vd=cast(VarDecl)d;
		if(!vd||!vd.vtype||!isQuantum(vd.vtype)) return null;
		auto key="q_"~mangle(vd.getName);
		return key in columns?key:null;
	}
	void flags(Expression e){
		string[] keys; bool[] live;
		events(e,keys,live);
		bool[string] seen;
		foreach_reverse(i,k;keys){ if(k in seen) continue; seen[k]=true; line(k~".live="~(live[i]?"true":"false")~";"); }
	}
	// A classical real number, for gate angles.
	string realExpr(Expression e){
		if(auto ta=cast(TypeAnnotationExp)e) return realExpr(ta.e);
		if(auto id=cast(Identifier)e) if(id.name=="π"||id.name=="pi") return "PI";
		if(auto um=cast(UMinusExp)e) return "(-"~realExpr(um.e)~")";
		static foreach(pair;[["AddExp","+"],["SubExp","-"],["MulExp","*"],["DivExp","/"]]){
			if(auto be=mixin("cast("~pair[0]~")e")) return "("~realExpr(be.e1)~pair[1]~realExpr(be.e2)~")";
		}
		if(auto le=cast(LiteralExp)e) if(!le.asIntegerConstant()) return "(cast(double)"~le.lit.str~")";
		if(e.type&&e.type.isClassical()) if(cty(e.type,e).kind==CTy.Kind.scalar) return "(cast(double)("~expr(e)~"))";
		unsupported(e,"real-valued expression");
		assert(0);
	}
	void bstmt(Expression e){
		if(auto ce=cast(CompoundExp)e){
			if(ce.blscope_) foreach(d;ce.blscope_.forgottenVarsOnEntry) if(auto key=declColumn(d)){ line(key~".live=false;"); line("qCheckDistinct();"); }
			foreach(s;ce.s) bstmt(s);
			if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(auto key=declColumn(d)){ line(key~".live=false;"); line("qCheckDistinct();"); }
			return;
		}
		if(auto ce=cast(CommaExp)e){ bstmt(ce.e1); bstmt(ce.e2); return; }
		if(auto fe=cast(ForgetExp)e){
			bool plain(Expression x){
				x=bare(x);
				if(auto tpl=cast(TupleExp)x) return tpl.e.all!(y=>plain(y));
				auto id=cast(Identifier)x;
				return id&&id.meaning&&!cast(FunctionDef)id.meaning;
			}
			if(!plain(fe.var)||(fe.val&&!isColumn(bare(fe.var)))||(fe.val&&!rowwise(fe.val))) unsupported(e,"this form of forget on a superposition");
			if(fe.val){
				auto t=cty(fe.var.type,fe.var);
				kernelBlock((){ line("if ("~expr(fe.var)~" != "~exprAs(fe.val,t)~") slqFail(\"bad forget\");"); });
			}
			flags(e);
			line("qCheckDistinct();");
			return;
		}
		if(auto re=cast(ReturnExp)e){ breturn(re); return; }
		if(!mentionsQuantum(e)&&!direct(e)){ sstmt(e); return; }
		if(cast(ForExp)e||cast(WhileExp)e||cast(RepeatExp)e||cast(AssertExp)e){ sstmt(e); return; }
		if(auto ie=cast(IteExp)e) if(!isQuantum(ie.cond.type)){ sstmt(e); return; }
		if(rowwise(e)){ kernelBlock((){ sstmt(e); }); flags(e); return; }
		if(auto we=cast(WithExp)e){ bstmt(we.trans); bstmt(we.bdy); bstmt(we.itrans); return; }
		if(auto ie=cast(IteExp)e){
			// A block under a quantum condition: its rows are a mask column.
			auto m=format("qm%s",kernelCounter++);
			columns[m]="local";
			line(m~".v[]=0;");
			kernelBlock((){ line(m~".v[qi] = ("~expr(ie.cond)~")!=0;"); });
			auto saved=mask;
			mask=m; bstmt(ie.then);
			if(ie.othw&&ie.othw.s.length){
				auto m2=format("qm%s",kernelCounter++);
				columns[m2]="local";
				line(m2~".v[]=0;");
				mask=saved; kernelBlock((){ line(m2~".v[qi] = "~m~".v[qi]==0;"); });
				mask=m2; bstmt(ie.othw);
			}
			mask=saved;
			return;
		}
		if(auto de=cast(DefineExp)e){
			Expression rhs=de.e2;
			while(auto ta=cast(TypeAnnotationExp)rhs) rhs=ta.e;
			auto ce=cast(CallExp)rhs;
			auto fd=ce?callee(ce):null;
			if(fd){
				auto g=gateName(fd);
				if(g&&g!="P"){
					auto dst=columnOf(de.e1);
					gateInto(dst,ce,e);
					line(dst~".live=true;");
					return;
				}
				if(measures(fd)){
					if(mask!="qmask") unsupported(e,"measurement under a quantum condition");
					auto rt=cty(ce.type,ce);
					auto tmp=format("t%s",tmpCounter++);
					locals[tmp]=rt.cname()~"[] "~tmp~";";
					line(tmp~" = new "~rt.cname()~"[qN];");
					kernelBlock((){ line(tmp~"[qi] = "~exprAs(ce.arg,rt)~";"); });
					flags(ce.arg);
					auto v=openWitnesses(e,de.witnesses,de.opened,"qMeasure("~tmp~")",rt);
					assign(de.e1,v,rt,true);
					return;
				}
				if(needsBranch(fd)){
					auto code=bcall(ce,fd);
					auto inner=templateBody(fd);
					if(isQuantum((inner?inner:fd).ftype.cod)){
						if(cty(ce.type,ce).kind==CTy.Kind.tuple||cty(ce.type,ce).kind==CTy.Kind.array) unsupported(e,"quantum array or tuple result");
						auto dst=columnOf(de.e1);
						line("{ auto r = "~code~"; "~dst~".v[]=r[]; }");
						flags(ce.arg);
						line(dst~".live=true;");
					}else{
						auto rt=cty(ce.type,ce);
						auto v=openWitnesses(e,de.witnesses,de.opened,code,rt);
						assign(de.e1,v,rt,true);
						flags(ce.arg);
					}
					return;
				}
			}
			unsupported(e,"definition that mixes a gate or a measurement into a larger expression");
		}
		if(auto ce=cast(CallExp)e){
			if(auto fd=callee(ce)){
				if(gateName(fd)=="P"){ line(format("qPhase(%s,%s);",realExpr(ce.arg),mask)); return; }
				if(needsBranch(fd)){ line("cast(void)("~bcall(ce,fd)~");"); flags(ce.arg); return; }
			}
		}
		unsupported(e,"statement on a superposition");
	}
	// `dst := G(operand)`: the operand is computed into the column, row by row
	// or by another gate, and the gate is then applied in place.
	void gateInto(string dst,CallExp ce,Expression at){
		auto g=gateName(callee(ce));
		Expression operand=ce.arg; string matrix="q"~g;
		if(g=="rX"||g=="rY"||g=="rZ"){
			auto tpl=cast(TupleExp)ce.arg;
			if(!tpl||tpl.e.length!=2) unsupported(at,"rotation arguments");
			matrix=format("qRot%s(%s)",g[1..$],realExpr(tpl.e[0])); operand=tpl.e[1];
		}
		auto ot=cty(operand.type,operand);
		if(ot.kind!=CTy.Kind.scalar||ot.bits!=1) unsupported(at,"gate on a value that is not a single bit");
		Expression inner=operand;
		while(auto ta=cast(TypeAnnotationExp)inner) inner=ta.e;
		auto ice=cast(CallExp)inner;
		auto ifd=ice?callee(ice):null;
		if(ifd&&gateName(ifd)&&gateName(ifd)!="P") gateInto(dst,ice,at);
		else{
			if(!rowwise(operand)) unsupported(at,"gate operand that measures or calls into a superposition");
			if(!(isColumn(operand)&&columnOf(operand)==dst)) kernelBlock((){ line(dst~".v[qi] = "~expr(operand)~";"); });
			flags(operand);
		}
		line(format("qGate(%s,1,%s,%s);",dst,matrix,mask));
	}
	// Call of another branch-mode function: quantum arguments are its columns.
	string bcall(CallExp ce,FunctionDef fd){
		auto target=unwrap(ce.e);
		if(fd.isSquare||ce.isSquare||cast(CallExp)target) unsupported(ce,"square-bracket call of a function that works on a superposition");
		request(fd);
		string[] cargs;
		foreach(i,a;splitArgs(fd,ce.arg)){
			if(isUnit(fd.params[i].vtype)) continue;
			if(isQuantum(fd.params[i].vtype)) cargs~=columnOf(a);
			else cargs~=exprAs(a,cty(fd.params[i].vtype,a));
		}
		cargs~=mask;
		return fname(fd)~"("~cargs.join(",")~")";
	}
	void breturn(ReturnExp re){
		Expression rhs=re.e;
		while(auto ta=cast(TypeAnnotationExp)rhs) rhs=ta.e;
		auto ce=cast(CallExp)rhs;
		auto fd=ce?callee(ce):null;
		auto rname=format("t%s",tmpCounter++);
		// Each branch of a quantum condition would return for its own rows only.
		if(mask!="qmask") unsupported(re,"return under a quantum condition");
		if(fd&&measures(fd)){
			if(mask!="qmask") unsupported(re,"measurement under a quantum condition");
			if(retQuantum) unsupported(re,"measurement returned as a quantum value");
			auto rt=cty(ce.type,ce);
			locals[rname]=rt.cname()~"[] "~rname~";";
			line(rname~" = new "~rt.cname()~"[qN];");
			kernelBlock((){ line(rname~"[qi] = "~exprAs(ce.arg,rt)~";"); });
			flags(ce.arg);
			line("return "~coerce("qMeasure("~rname~")",rt,curRet,re)~";");
			return;
		}
		if(fd&&needsBranch(fd)){
			auto inner=templateBody(fd);
			auto calleeQuantum=isQuantum((inner?inner:fd).ftype.cod);
			if(calleeQuantum!=retQuantum||cty((inner?inner:fd).ftype.cod,re)!=curRet) unsupported(re,"returning the result of this call");
			line("{ auto r = "~bcall(ce,fd)~";");
			flags(ce.arg);
			line("return r; }");
			return;
		}
		if(!rowwise(re.e)) unsupported(re,"return that mixes a gate or a measurement into a larger expression");
		if(!retQuantum){
			if(mentionsQuantum(re.e)) unsupported(re,"classical result computed from quantum variables");
			sstmt(re);
			return;
		}
		locals[rname]=curRet.cname()~"[] "~rname~";";
		line(rname~" = new "~curRet.cname()~"[qN];");
		kernelBlock((){ line(rname~"[qi] = "~exprAs(re.e,curRet)~";"); });
		flags(re.e);
		line("return "~rname~";");
	}
	// Order of two values of a type, as the interpreter sorts the terms of a state.
	string lessCode(Expression type,string a,string b){
		while(auto ct=cast(ClassicalTy)type) type=ct.inner;
		auto t=cty(type,type);
		if(t.kind==CTy.Kind.scalar) return t.bits==64&&!t.signed?format("(cast(ulong)%s<cast(ulong)%s)",a,b):format("(%s<%s)",a,b);
		if(t.kind==CTy.Kind.bits) return format("(slqRev(%s,%s)<slqRev(%s,%s))",a,t.bits,b,t.bits);
		if(t.kind==CTy.Kind.array) return format("slqLessArr(%s,%s)",a,b);
		auto tt=type.isTupleTy();
		enforce(tt&&tt.length==t.elems.length,"slq2d: cannot order values of type "~type.toString());
		string r="false";
		foreach_reverse(i;0..tt.length){
			auto x=format("%s.f%s",a,i), y=format("%s.f%s",b,i);
			r=format("(%s||(%s==%s&&%s))",lessCode(tt[i],x,y),x,y,r);
		}
		return r;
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
			return local(id.meaning.getName,cty(e.type,e),false,isQuantum(e.type));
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
			if(branch&&kernel!is null&&isQuantum(ie.e.type)&&!(ie.constLookup||ie.implicitDup)){
				// The bit is moved out of the vector, not copied: rows must not
				// stay distinguishable by a stale copy while a gate acts on it.
				auto base=expr(ie.e), index=expr(ie.a);
				auto tmp=format("t%s",tmpCounter++);
				locals[tmp]="long "~tmp~";";
				line(format("%s = slqBit(%s,%s,%s);",tmp,base,index,tb.bits));
				line(format("%s = %s;",base,wrap(tb,format("slqSetBit(%s,%s,0,%s)",base,index,tb.bits))));
				return tmp;
			}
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
			if(needsBranch(sfd)) unsupported(ce,"square-bracket call of a function that works on a superposition");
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
		if(gateName(fd)) unsupported(ce,"gate inside a larger expression");
		if(needsBranch(fd)){
			if(kernel!is null) unsupported(ce,"call of a function that works on a superposition from a statement that runs once per branch");
			if(isQuantum(fd.ftype.cod)) unsupported(ce,"quantum result of a function that works on a superposition inside a larger expression");
			return coerce(bcall(ce,fd),cty(fd.ftype.cod,ce),cty(ce.type,ce),ce);
		}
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
		// In a function that never sees a superposition every value is a single
		// basis value, so measuring it changes nothing.
		if(prim=="measure"||prim=="M"){
			if(branch) unsupported(ce,"measurement inside a larger expression");
			return expr(arg);
		}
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
				auto arr=local(bid.meaning.getName,tb,false,isQuantum(ie.e.type));
				if(kernel!is null&&arr in enclosing) unsupported(lhs,"classical array written by a statement that runs once per branch");
				line(format("slqSet(%s,%s,%s);",arr,expr(ie.a),wrap(tb.elems[0],value)));
				return;
			}
			if(tb.kind==CTy.Kind.tuple||tb.bits==0) unsupported(lhs,"component write into this type");
			// `x[i]:=H(x[i])` on a classical vector makes the vector quantum:
			// its other components would have to move into a column here.
			if(branch&&isQuantum(ie.e.type)&&bid.meaning.getName !in quantumBorn) unsupported(lhs,"classical vector that a component write turns quantum");
			auto base=local(bid.meaning.getName,tb,false,isQuantum(ie.e.type));
			if(kernel!is null&&base in enclosing) unsupported(lhs,"classical value written by a statement that runs once per branch");
			line(format("%s = %s;",base,wrap(tb,format("slqSetBit(%s,%s,%s,%s)",base,expr(ie.a),value,tb.bits))));
			return;
		}
		if(auto id=cast(Identifier)lhs){
			auto t=cty(lhs.type,lhs);
			auto name=id.meaning?id.meaning.getName:id.name;
			// An assignment can retype a classical variable (`p=N+2` turns a `!𝔹`
			// into a `!ℕ`), and this node still carries the old type. As in the
			// interpreter, the value is stored as computed, never wrapped to it.
			if(slotClass(vt)==slotClass(t)){ line(local(name,vt,true,isQuantum(lhs.type))~" = "~value~";"); return; }
			line(local(name,t,true,isQuantum(lhs.type))~" = "~coerce(value,vt,t,lhs)~";");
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
		if(branch&&kernel is null) bstmt(e); else sstmt(e);
	}
	void sstmt(Expression e){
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
				auto v=local(id.meaning.getName,t,false,isQuantum(newType));
				if(kernel!is null&&v in enclosing) unsupported(e,"classical variable updated by a statement that runs once per branch");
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
			if(ie.othw&&(ie.othw.s.length||(branch&&kernel is null))){ line("} else {"); indent++; stmt(ie.othw); indent--; }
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
		auto savedBranch=branch, savedColumns=columns, savedMask=mask, savedKernel=kernel, savedEnclosing=enclosing, savedRetQuantum=retQuantum, savedKernels=kernelCounter;
		locals=null; lines=null; indent=1; tmpCounter=0; nameClass=null;
		branch=needsBranch(fd); columns=null; mask=branch?"qmask":"null"; kernel=null; enclosing=null; kernelCounter=0;
		auto savedNames=quantumNames, savedRowLocal=rowLocal, savedBorn=quantumBorn;
		quantumNames=null; rowLocal=null; quantumBorn=null;
		scope(exit){ quantumNames=savedNames; rowLocal=savedRowLocal; quantumBorn=savedBorn; }
		scope(exit){
			locals=savedLocals; lines=savedLines; indent=savedIndent; tmpCounter=savedTmp; nameClass=savedClasses;
			branch=savedBranch; columns=savedColumns; mask=savedMask; kernel=savedKernel; enclosing=savedEnclosing; retQuantum=savedRetQuantum; kernelCounter=savedKernels;
		}
		if(!fd.ftype||!fd.body_) unsupported(fd,"function without a body");
		auto inner=templateBody(fd);
		if(fd.isSquare&&!inner) unsupported(fd,"square function that is not a plain template");
		auto bodyFd=inner?inner:fd;
		if(!bodyFd.ftype||!bodyFd.body_) unsupported(fd,"function without a body");
		auto ret=cty(bodyFd.ftype.cod,fd);
		retQuantum=branch&&isQuantum(bodyFd.ftype.cod);
		auto savedRet=curRet; curRet=ret;
		scope(exit) curRet=savedRet;
		string[] ps;
		bool[string] isParam;
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params){
			if(isUnit(p.vtype)) continue;
			auto t=cty(p.vtype,p);
			if(branch&&isQuantum(p.vtype)){
				quantumBorn[p.getName]=true;
				auto qkey=column(p.getName,t);
				columns[qkey]="";
				ps~="Col "~qkey;
				continue;
			}
			auto key=slotKey(p.getName,t);
			nameClass[p.getName]=slotClass(t);
			if(key in isParam) unsupported(fd,"template whose round parameter shadows a square parameter");
			isParam[key]=true;
			locals[key]="";
			// `const` array parameters are const in D too, so a stray write is a compile error.
			ps~=(t.kind==CTy.Kind.array&&p.isConst?"const(long)[]":t.cname())~" "~key;
		}
		if(branch){
			ps~="Col qmask";
			void born(Expression x){
				if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) born(y); return; }
				if(isColumn(x)) quantumBorn[(cast(Identifier)x).meaning.getName]=true;
			}
			walk(bodyFd.body_,(sub){
				if(isColumn(sub)) quantumNames[(cast(Identifier)sub).meaning.getName]=true;
				if(auto de=cast(DefineExp)sub) born(de.e1);
				if(auto ae=cast(AssignExp)sub) born(ae.e1);
			});
		}
		stmt(bodyFd.body_);
		auto sig=ret.cname()~(retQuantum?"[]":"")~" "~fname(fd)~"("~ps.join(", ")~")";
		auto b=sig~" {\n";
		foreach(k;locals.keys.sort()) if(k !in isParam) b~="\t"~locals[k]~"\n";
		string[] own;
		foreach(k;columns.keys.sort()) if(columns[k].length){ b~="\tCol "~k~" = qNew();\n"; own~="qRelease("~k~");"; }
		if(own.length) b~="\tscope(exit){ "~own.join(" ")~" }\n";
		b~=lines.join("\n")~"\n\tassert(0,\"slq: control reached the end of a function\");\n}\n";
		bodies~=b;
	}

	// Structural identity of a type for the bracket rule below: classical and
	// quantum versions of a type are the same, ℕ and ℤ are not.
	static string pkey(Expression t,bool exact=false){
		if(exact) return t.toString();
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
	// In a printed state (`exact`) the components keep their own types, so a
	// pair of a quantum and a classical bit is a tuple there, not a vector.
	string printer(Expression type,string v,bool exact=false){
		while(auto ct=cast(ClassicalTy)type) type=ct.inner;
		auto t=cty(type,type);
		if(t.kind==CTy.Kind.scalar) return format("printf(\"%s\",%s);",t.bits==64&&!t.signed?"%llu":"%lld",v);
		if(t.kind==CTy.Kind.bits){
			// Bits of mixed classicality are a tuple in a printed state.
			auto bt=exact&&!cast(VectorTy)type?type.isTupleTy():null;
			bool mixed=bt&&bt.length&&!iota(bt.length).all!(i=>pkey(bt[i],true)==pkey(bt[0],true));
			return format("slqPrintBits(%s,%s,%s);",v,t.bits,mixed);
		}
		if(t.kind==CTy.Kind.array&&t.elems[0].kind==CTy.Kind.bits) return format("slqPrintBitsArr(%s,%s);",v,t.elems[0].bits);
		if(t.kind==CTy.Kind.array) return format("slqPrintArr(%s,%s);",v,t.elems[0].bits==64&&!t.elems[0].signed?"true":"false");
		auto tt=type.isTupleTy();
		enforce(tt&&tt.length==t.elems.length,"slq2d: cannot print a value of type "~type.toString());
		bool uniform=cast(VectorTy)type!is null;
		if(!uniform&&tt.length) uniform=iota(tt.length).all!(i=>pkey(tt[i],exact)==pkey(tt[0],exact));
		auto s="putchar('"~(uniform?"[":"(")~"');";
		foreach(i;0..tt.length){
			if(i) s~=" putchar(',');";
			s~=" "~printer(tt[i],format("%s.f%s",v,i),exact);
		}
		return s~" putchar('"~(uniform?"]":")")~"');";
	}
}

immutable string runtime=q"EOD
// Generated by slq2d; do not edit.
module slqmain;
import core.stdc.stdio : cprintf=printf, cputchar=putchar, fprintf, stderr, snprintf, fwrite, stdout;
import core.stdc.math : cos, sin, sqrt, atan2, floor, log10, pow, fabs;
import core.checkedint : adds, subs, muls;

// All output goes through these two, so that a value can also be formatted
// into a buffer (the basis states of a printed superposition are aligned).
__gshared bool slqCapture;
__gshared char[] slqBuf;
void putchar(int c){ if(slqCapture) slqBuf~=cast(char)c; else cputchar(c); }
void printf(A...)(const(char)* f,A a){
	if(!slqCapture){ cprintf(f,a); return; }
	char[80] tmp;
	auto n=snprintf(tmp.ptr,tmp.length,f,a);
	slqBuf~=tmp[0..n];
}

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
void slqPrintBits(long v,int n,bool tuple=false){
	putchar(tuple?'(':'[');
	foreach(i;0..n){ if(i) putchar(','); putchar('0'+cast(int)((cast(ulong)v>>i)&1)); }
	putchar(tuple?')':']');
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

// ---- Superposition ----
// The state is a list of rows: basis states with complex amplitudes. A quantum
// variable of a branch-mode function is a column, one value per row. Rows are
// told apart by the live columns only; a column that holds no variable at the
// moment keeps stale values that nothing reads.
enum double PI=3.14159265358979323846264338327950288;
final class Col{ long[] v; bool live; size_t slot; }
__gshared size_t qN=1;
__gshared double[] qRe=[1.0], qIm=[0.0];
__gshared Col[] qCols;
void qReset(){ qConfigure(); qN=1; qRe=[1.0]; qIm=[0.0]; qCols=null; }
Col qNew(){ auto c=new Col; c.v=new long[qN]; c.slot=qCols.length; qCols~=c; return c; }
void qRelease(Col c){
	auto last=qCols[$-1];
	qCols[c.slot]=last; last.slot=c.slot;
	qCols=qCols[0..$-1]; qCols.assumeSafeAppend();
}
// Large states are processed in parallel: per-row statements, hashing,
// diagonal gates, and the pairing of rows inside hash buckets. SLQ_THREADS
// sets the number of threads (default: one per CPU) and SLQ_PARALLEL_ROWS the
// number of rows from which loops are split (default 4096).
__gshared size_t qThreads=0, qParallelRows=4096, qWanted=0;
__gshared bool qConfigured;
// Reads the settings; the thread pool itself starts only when a state gets
// large enough to use it, so a program without superposition never pays for it.
void qConfigure(){
	import core.stdc.stdlib : getenv, strtoul;
	if(qConfigured) return;
	qConfigured=true;
	if(auto e=getenv("SLQ_THREADS")) qWanted=strtoul(e,null,10);
	if(auto e=getenv("SLQ_PARALLEL_ROWS")) qParallelRows=strtoul(e,null,10);
}
void qInit(){
	import std.parallelism : defaultPoolThreads, taskPool;
	if(qWanted>=1) defaultPoolThreads=cast(uint)(qWanted-1);
	qThreads=taskPool.size+1;
}
// Calls part(lo, hi) for consecutive pieces of [0, n), on several threads
// when there are enough rows. Pieces never overlap.
void qChunks(size_t n,scope void delegate(size_t,size_t) part){
	import std.parallelism : parallel;
	import std.range : iota;
	if(n<qParallelRows){ part(0,n); return; }
	if(!qThreads) qInit();
	if(qThreads==1){ part(0,n); return; }
	immutable pieces=qThreads*4, step=(n+pieces-1)/pieces;
	foreach(k;parallel(iota(pieces),1)){
		immutable lo=k*step;
		if(lo<n) part(lo,lo+step<n?lo+step:n);
	}
}
void qFor(Col mask,scope void delegate(size_t) row){
	qChunks(qN,(lo,hi){
		if(mask is null){ foreach(i;lo..hi) row(i); }
		else foreach(i;lo..hi) if(mask.v[i]) row(i);
	});
}
pragma(inline,true) ulong qMix(ulong h,ulong v){
	v*=0x9E3779B97F4A7C15UL; v^=v>>32;
	return (h^v)*0xD6E8FEB86659FD93UL+0x2545F4914F6CDD1DUL;
}
// Hash of every row over the live columns, with only the bits `keep` of `skip`.
ulong[] qHashes(Col skip,long keep){
	auto h=new ulong[qN];
	qChunks(qN,(lo,hi){
		foreach(col;qCols) if(col.live){
			if(col is skip){ if(keep!=0) foreach(i;lo..hi) h[i]=qMix(h[i],cast(ulong)(col.v[i]&keep)); }
			else foreach(i;lo..hi) h[i]=qMix(h[i],cast(ulong)col.v[i]);
		}
	});
	return h;
}
bool qSame(size_t i,size_t j,Col skip,long keep){
	foreach(col;qCols) if(col.live){
		if(col is skip){ if(((col.v[i]^col.v[j])&keep)!=0) return false; }
		else if(col.v[i]!=col.v[j]) return false;
	}
	return true;
}
// Drops rows whose amplitude is at most 1e-15 in magnitude, like the interpreter.
void qCompact(){
	immutable n=qN;
	size_t w=0;
	while(w<n&&qRe[w]*qRe[w]+qIm[w]*qIm[w]>1e-30) w++;
	if(w==n) return;
	// The rows that stay, in order; every column then moves them up by itself.
	auto keep=new size_t[n-w-1];
	size_t kept=0;
	foreach(i;w+1..n) if(qRe[i]*qRe[i]+qIm[i]*qIm[i]>1e-30) keep[kept++]=i;
	keep=keep[0..kept];
	foreach(k,i;keep){ qRe[w+k]=qRe[i]; qIm[w+k]=qIm[i]; }
	void move(Col col){
		foreach(k,i;keep) col.v[w+k]=col.v[i];
		col.v=col.v[0..w+kept]; col.v.assumeSafeAppend();
	}
	qColumns(n,&move);
	qRe=qRe[0..w+kept]; qRe.assumeSafeAppend(); qIm=qIm[0..w+kept]; qIm.assumeSafeAppend();
	qN=w+kept;
}
// Does something to every column, several at a time for a large state.
void qColumns(size_t rows,scope void delegate(Col) each){
	import std.parallelism : parallel;
	if(rows>=qParallelRows&&!qThreads) qInit();
	if(rows<qParallelRows||qThreads==1||qCols.length<2){ foreach(col;qCols) each(col); return; }
	foreach(col;parallel(qCols,1)) each(col);
}
// Matrices are [m00, m01, m10, m11] as (re, im) pairs: a value s gets
// m[s][0] times the amplitude of 0 plus m[s][1] times the amplitude of 1.
immutable double[8] qH=[0.70710678118654752440,0, 0.70710678118654752440,0, 0.70710678118654752440,0, -0.70710678118654752440,0];
immutable double[8] qY=[0,0, 0,-1, 0,1, 0,0];
immutable double[8] qZ=[1,0, 0,0, 0,0, -1,0];
double[8] qRotX(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,0, 0,-s, 0,-s, c,0]; }
double[8] qRotY(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,0, -s,0, s,0, c,0]; }
double[8] qRotZ(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,-s, 0,0, 0,0, c,s]; }
void qPhase(double phi,Col mask){
	immutable c=cos(phi), s=sin(phi);
	qChunks(qN,(lo,hi){
		foreach(i;lo..hi){
			if(mask !is null&&!mask.v[i]) continue;
			immutable re=qRe[i]*c-qIm[i]*s, im=qRe[i]*s+qIm[i]*c;
			qRe[i]=re; qIm[i]=im;
		}
	});
}
// A one-qubit gate on the bit `tm` of a column, on the rows of `mask`. Rows
// that agree on everything else are found by hashing and combined in pairs; a
// row without a partner gets one if the gate gives its other value an amplitude.
void qGate(Col c,long tm,const double[8] m,Col mask){
	import std.parallelism : parallel;
	import std.range : iota;
	immutable n=qN;
	immutable diag=m[2]==0&&m[3]==0&&m[4]==0&&m[5]==0, anti=m[0]==0&&m[1]==0&&m[6]==0&&m[7]==0;
	if(diag||anti){
		qChunks(n,(lo,hi){
			foreach(i;lo..hi){
				if(mask !is null&&!mask.v[i]) continue;
				immutable s=(c.v[i]&tm)!=0?1:0, t=diag?s:1-s, k=2*(2*t+s);
				immutable re=qRe[i]*m[k]-qIm[i]*m[k+1], im=qRe[i]*m[k+1]+qIm[i]*m[k];
				qRe[i]=re; qIm[i]=im;
				if(anti) c.v[i]^=tm;
			}
		});
		qCompact();
		return;
	}
	auto h=qHashes(c,~tm);
	// Partners share a hash, so rows are first spread over buckets by the top
	// bits of the hash and each bucket is then paired and updated on its own.
	// On one thread a single bucket is fastest: partitioning costs more than
	// the smaller tables save.
	if(n>=qParallelRows&&!qThreads) qInit();
	int bits=0;
	if(n>=qParallelRows&&qThreads>1) while(bits<16&&(1UL<<bits)<qThreads*16&&(n>>bits)>qParallelRows/16) bits++;
	immutable buckets=cast(size_t)1<<bits;
	auto start=new size_t[buckets+1];
	size_t bucketOf(size_t i){ return bits?cast(size_t)(h[i]>>(64-bits)):0; }
	foreach(i;0..n) if(mask is null||mask.v[i]) start[bucketOf(i)+1]++;
	foreach(b;0..buckets) start[b+1]+=start[b];
	auto order=new size_t[start[buckets]];
	auto fill=start[0..buckets].dup;
	foreach(i;0..n) if(mask is null||mask.v[i]) order[fill[bucketOf(i)]++]=i;
	auto partner=new size_t[n];
	partner[]=size_t.max;
	auto clones=new size_t[][buckets];
	auto cre=new double[][buckets], cim=new double[][buckets];
	void bucket(size_t b){
		auto rows=order[start[b]..start[b+1]];
		if(!rows.length) return;
		size_t cap=4;
		while(cap<2*rows.length+2) cap<<=1;
		auto table=new size_t[cap];
		foreach(i;rows){
			auto p=cast(size_t)(h[i]>>7)&(cap-1);
			for(;;){
				immutable e=table[p];
				if(!e){ table[p]=i+1; break; }
				immutable j=e-1;
				if(h[j]==h[i]&&partner[j]==size_t.max&&qSame(i,j,c,~tm)){ partner[i]=j; partner[j]=i; break; }
				p=(p+1)&(cap-1);
			}
		}
		foreach(i;rows){
			immutable j=partner[i];
			immutable s=(c.v[i]&tm)!=0?1:0;
			if(j==size_t.max){
				immutable ar=qRe[i], ai=qIm[i], ks=2*(2*s+s), kt=2*(2*(1-s)+s);
				qRe[i]=ar*m[ks]-ai*m[ks+1]; qIm[i]=ar*m[ks+1]+ai*m[ks];
				immutable xr=ar*m[kt]-ai*m[kt+1], xi=ar*m[kt+1]+ai*m[kt];
				if(xr*xr+xi*xi>1e-30){ clones[b]~=i; cre[b]~=xr; cim[b]~=xi; }
			}else if(i<j){
				immutable i0=s?j:i, i1=s?i:j;
				immutable a0r=qRe[i0], a0i=qIm[i0], a1r=qRe[i1], a1i=qIm[i1];
				qRe[i0]=a0r*m[0]-a0i*m[1]+a1r*m[2]-a1i*m[3]; qIm[i0]=a0r*m[1]+a0i*m[0]+a1r*m[3]+a1i*m[2];
				qRe[i1]=a0r*m[4]-a0i*m[5]+a1r*m[6]-a1i*m[7]; qIm[i1]=a0r*m[5]+a0i*m[4]+a1r*m[7]+a1i*m[6];
			}
		}
	}
	if(buckets==1) bucket(0);
	else foreach(b;parallel(iota(buckets),1)) bucket(b);
	// New rows are appended in bucket order, so the result does not depend on timing.
	size_t[] clone;
	foreach(b;0..buckets){ clone~=clones[b]; qRe~=cre[b]; qIm~=cim[b]; }
	if(clone.length){
		void grow(Col col){
			col.v.length=n+clone.length;
			foreach(k,i;clone) col.v[n+k]=col is c?col.v[i]^tm:col.v[i];
		}
		qColumns(n,&grow);
		qN=n+clone.length;
	}
	qCompact();
}
// A variable was dropped: no two rows may have become the same basis state.
void qCheckDistinct(){
	immutable n=qN;
	if(n<2) return;
	auto h=qHashes(null,0);
	size_t cap=4;
	while(cap<2*n+2) cap<<=1;
	auto table=new size_t[cap];
	foreach(i;0..n){
		auto p=cast(size_t)(h[i]>>20)&(cap-1);
		for(;;){
			immutable e=table[p];
			if(!e){ table[p]=i+1; break; }
			if(h[e-1]==h[i]&&qSame(i,e-1,null,0)) slqFail("bad forget");
			p=(p+1)&(cap-1);
		}
	}
}
// Measures a value given per row: picks a row by probability, keeps the rows
// with the same value and renormalises.
T qMeasure(T)(T[] vals){
	import std.random : uniform01;
	double total=0;
	foreach(i;0..qN) total+=qRe[i]*qRe[i]+qIm[i]*qIm[i];
	auto x=uniform01()*total;
	size_t pick=qN-1;
	foreach(i;0..qN){ x-=qRe[i]*qRe[i]+qIm[i]*qIm[i]; if(x<0){ pick=i; break; } }
	auto chosen=vals[pick];
	double kept=0;
	foreach(i;0..qN){
		if(vals[i]==chosen) kept+=qRe[i]*qRe[i]+qIm[i]*qIm[i];
		else{ qRe[i]=0; qIm[i]=0; }
	}
	immutable scale=sqrt(total/kept);
	foreach(i;0..qN){ qRe[i]*=scale; qIm[i]*=scale; }
	qCompact();
	return chosen;
}
long slqRev(long v,int n){ ulong r=0; foreach(i;0..n) if((v>>i)&1) r|=1UL<<(n-1-i); return cast(long)r; }
bool slqLessArr(const(long)[] a,const(long)[] b){
	foreach(i;0..(a.length<b.length?a.length:b.length)) if(a[i]!=b[i]) return a[i]<b[i];
	return a.length<b.length;
}
// Prints the state of a value given per row, in the layout of `silq --run`:
// one term per line, sorted by value, as sign, sqrt of the probability, the
// phase if any term has one, and the basis state.
void qPrintState(T)(T[] vals,scope void delegate(T) show,scope bool delegate(T,T) less){
	import std.format : format;
	import std.algorithm : sort;
	if(!qN){ cputchar('0'); return; }
	auto order=new size_t[qN];
	foreach(i,ref o;order) o=i;
	order.sort!((a,b)=>less(vals[a],vals[b]));
	static double argNorm(double a){ if(a<=-PI) a+=2*PI; else if(a>PI) a-=2*PI; return a; }
	static bool argClose(double a,double b){ immutable d=argNorm(a-b); return fabs(d)<1e-6||fabs(d-2*PI)<1e-6; }
	bool anyArg=false;
	double maxAbs=0;
	foreach(i;order){
		immutable a=sqrt(qRe[i]*qRe[i]+qIm[i]*qIm[i]);
		if(a>maxAbs) maxAbs=a;
		immutable th=atan2(qIm[i],qRe[i]);
		if(!(argClose(0.0,th)||argClose(PI,th))) anyArg=true;
	}
	double scale=1.0;
	string suffix="";
	immutable maxSq=maxAbs*maxAbs;
	if(maxSq>0.0){
		immutable ex=cast(int)floor(-log10(maxSq));
		if(ex>0){ scale=pow(10.0,ex); suffix=format("e-%s",ex); }
	}
	string[] c1,c2,c3;
	foreach(k,i;order){
		immutable r=sqrt(qRe[i]*qRe[i]+qIm[i]*qIm[i]);
		double va=argNorm(atan2(qIm[i],qRe[i]));
		bool neg=false;
		if(va>PI/2+1e-15){ neg=true; va-=PI; }
		else if(va<=-PI/2+1e-15){ neg=true; va+=PI; }
		if(!anyArg&&fabs(va)<1e-5) va=0;
		c1~=(neg?"-":k==0?" ":"+")~format("√%.07f%s",(r*r)*scale,suffix);
		c2~=anyArg?format("%.7f",va):"";
		slqCapture=true; show(vals[i]); slqCapture=false;
		c3~=" · |"~slqBuf.idup~"⟩";
		slqBuf.length=0; slqBuf.assumeSafeAppend();
	}
	size_t w1,w2,w3;
	foreach(k;0..c1.length){
		if(c1[k].length>w1) w1=c1[k].length;
		if(c2[k].length>w2) w2=c2[k].length;
		if(c3[k].length>w3) w3=c3[k].length;
	}
	void put(string s){ fwrite(s.ptr,1,s.length,stdout); }
	void pad(size_t count){ foreach(_;0..count) cputchar(' '); }
	foreach(k;0..c1.length){
		pad(w1-c1[k].length); put(c1[k]);
		if(w2>0){ put("∠"); pad(w2-c2[k].length); put(c2[k]); }
		put(c3[k]); pad(w3-c3[k].length);
		if(k+1<c1.length) cputchar('\n');
	}
}
EOD";

// The Silq library directory this binary was built against (see the Makefile).
enum defaultLibrary=import("slq2d_config.txt").strip;

immutable string usage="usage: slq2d [OPTIONS] FILE.slq ENTRY...
       slq2d [OPTIONS] --run=EXPR... FILE.slq...

Emits a D program that prints `measure(ENTRY())` for each zero-argument ENTRY,
or each EXPR evaluated with the given files imported, exactly as `silq
--run=EXPR` prints it: an unmeasured quantum value is printed as a state.

  --run=EXPR       evaluate EXPR instead of named entries; may be repeated
  -o FILE          write the D program to FILE instead of standard output
  --library=DIR    Silq library directory (default: $SILQ_LIBRARY, else the one
                   this binary was built against)
  --help           show this text
";

int main(string[] args){
	string[] runExps;
	string outPath, library;
	string[] positional;
	for(size_t i=1;i<args.length;i++){
		auto a=args[i];
		if(a=="--help"){ write(usage); return 0; }
		else if(a.startsWith("--run=")) runExps~=a["--run=".length..$];
		else if(a.startsWith("--library=")) library=a["--library=".length..$];
		else if(a=="-o"&&i+1<args.length) outPath=args[++i];
		else if(a.startsWith("-")&&a.length>1){ stderr.writeln("slq2d: unknown option ",a,"\n",usage); return 2; }
		else positional~=a;
	}
	if(!positional.length||(!runExps.length&&positional.length<2)){ stderr.write(usage); return 2; }
	if(!library){
		import std.process: environment;
		library=environment.get("SILQ_LIBRARY",defaultLibrary);
	}
	astopt.importPath~=library;
	ErrorHandler err=new VerboseErrorHandler();
	auto em=new Emitter;
	FunctionDef[] entries;
	Expression[FunctionDef] printTypes;
	if(runExps.length){
		// As `silq --run=EXPR`: a synthetic nullary function in a scope that imports the files.
		import ast.semantic_: makeLambdaBody, semantic;
		auto sc=new TopScope(".cli",err);
		sc.import_(getPreludeScope(err,Location.init));
		foreach(path;positional){
			Expression[] exprs; TopScope tsc;
			if(auto r=importModule(path,err,exprs,tsc,Location.init)) return r;
			if(tsc) sc.import_(tsc);
		}
		foreach(i,runExp;runExps){
			auto exp=parseExpression(new Source(".cli",runExp~"\0\0\0\0"),err);
			if(err.nerrors||!exp) return 1;
			auto toRun=new FunctionDef(new Identifier(Id.intern(i?text("`main",i):"`main")),[],true,null,makeLambdaBody(exp,exp.loc));
			toRun.loc=exp.loc;
			semantic([cast(Expression)toRun],sc);
			if(err.nerrors) return 1;
			entries~=toRun;
			// The interpreter prints a tuple by the type it was built with,
			// which the type of the expression matches more often than the
			// (normalised) result type of the function wrapped around it.
			printTypes[toRun]=exp.type?exp.type:toRun.ftype.cod;
		}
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
		foreach(fd;entries) if(em.effect(fd)&1) em.hasGates=true;
		foreach(fd;entries){
			enforce(fd.params.all!(p=>Emitter.isUnit(p.vtype)),"slq2d: entry "~fd.name.name~" must take no arguments");
			em.request(fd);
			auto t=em.cty(fd.ftype.cod,fd);
			auto inBranch=em.needsBranch(fd);
			auto call=Emitter.fname(fd)~(inBranch?"(null)":"()");
			auto n=t.cname();
			if(runExps.length&&Emitter.isQuantum(fd.ftype.cod)){
				// An unmeasured result is printed as a state, as `silq --run` does.
				mainBody~=format("\t{ qReset(); %s[] r = %s; qPrintState!(%s)(r,(%s v){ %s },(%s a,%s b)=>%s); putchar('\\n'); }\n",
					n,inBranch?call:"["~call~"]",n,n,em.printer(printTypes[fd],"v",true),n,n,em.lessCode(fd.ftype.cod,"a","b"));
			}else{
				// A named entry prints `measure(entry())`: a plain value.
				if(inBranch&&Emitter.isQuantum(fd.ftype.cod)) call="qMeasure("~call~")";
				mainBody~=format("\t{ qReset(); %s r = %s; %s putchar('\\n'); }\n",n,call,em.printer(fd.ftype.cod,"r"));
			}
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
