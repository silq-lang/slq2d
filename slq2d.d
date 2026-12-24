// slq2d: run Silq programs by translating them to D.
//
// It links Silq's own frontend, so parsing, typing and lowering are Silq's;
// the walk over the lowered tree, the D that is emitted and the runtime of the
// emitted programs live here. A function without gates works on basis values,
// one that applies a gate on a list of basis states with amplitudes. The
// driver at the end takes the simulator's command line, builds the D program
// with the compiler of the Silq checkout and runs it.
//
// Build with `make`; see the README. What is not translated is a hard error
// that names the construct, never a best-effort guess.

import std.stdio, std.conv, std.algorithm, std.array, std.string, std.format;
import std.exception: enforce;
import std.range: iota, enumerate;
import std.bigint: BigInt;
import core.exception: AssertError;
import ast.lexer, ast.parser, ast.expression, ast.declaration, ast.error, ast.type;
import ast.scope_, ast.modules, ast.semantic_;
import ast.reverse: reverseFunction, reverseCallRewriter;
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

// D-side shape of a Silq type.
struct CTy{
	// scalar: 𝔹 and (u)int[n] for a literal n of at most 64, in a long that is
	// wrapped to the width after each operation; bits: 𝔹^n packed LSB-first in
	// one word; big: ℕ and ℤ; wide: (u)int[n] for any other n; rat, real_, cplx
	// and mod: ℚ, ℝ, ℂ, and ℤmod[n] or ℤstar[n]; array: elems[0] is the element.
	// sum: a type that a value picks among several, `[!ℕ,𝔹][i]`: a value of one
	// of the types in elems, and which it is.
	enum Kind{ scalar, tuple, bits, array, big, wide, rat, real_, cplx, mod, fn, sum }
	Kind kind;
	int bits;
	bool signed;
	CTy[] elems;
	bool vec;         // tuple kind only: a fixed-length vector type, printed with brackets
	Expression param; // wide: the width, mod: the modulus, sum: the type; expressions of the program
	bool star;        // mod: only the units
	bool truth;       // scalar: 𝔹 rather than uint[1], so that a conversion to it asks whether a number is not zero
	bool never;       // tuple kind, no components: the type ⊥, which has no value; what has it fails when it is computed
	bool typeVal;     // tuple kind, no components: a type as a value, which is the text that it is printed as
	bool pair;        // tuple kind: a value of a union type (`param`) and its witness, where the value does not say what that is
	Expression outer; // pair: the type with the unions around `param` whose witnesses the value does say, if there are any
	int fn=-1;        // fn: the number of the shape of the closure; its value is what the closure captured
	string cname()const{
		final switch(kind){
			case Kind.fn: return "C"~to!string(fn);
			case Kind.scalar,Kind.bits: return "long";
			case Kind.big,Kind.wide: return "Z";
			case Kind.rat: return "Q";
			case Kind.real_: return "R";
			case Kind.cplx: return "X";
			case Kind.mod: return "Mod";
			case Kind.array: return elems[0].cname()~"[]";
			case Kind.tuple,Kind.sum: return tupleName();
		}
	}
	string tupleName()const{ return never?"Never":typeVal?"SlqType":(kind==Kind.sum?"S_":pair?"W_":"T_")~elems.map!(e=>e.key()).join("_")~"_E"; }
	// One bit as a truth value: an element of 𝔹^n, a bit of an integer, a condition.
	static CTy bit(){ auto r=CTy(Kind.scalar,1,false); r.truth=true; return r; }
	string key()const{
		final switch(kind){
			case Kind.fn: return "f"~to!string(fn);
			case Kind.scalar: return (signed?"s":"u")~to!string(bits);
			case Kind.bits: return "b"~to!string(bits);
			case Kind.big: return "z";
			case Kind.wide: return signed?"ws":"wu";
			case Kind.rat: return "q";
			case Kind.real_: return "r";
			case Kind.cplx: return "x";
			case Kind.mod: return "m";
			case Kind.array: return "a"~elems[0].key();
			case Kind.tuple,Kind.sum: return tupleName();
		}
	}
	bool word()const{ return kind==Kind.scalar||kind==Kind.bits; } // lives in a long
	bool integral()const{ return kind==Kind.scalar||kind==Kind.big||kind==Kind.wide; }
}

// ---- Function values ----
// Which function a function value is, is known where it is used: a closure has
// a shape, the definition together with the environment of the function that
// made it, and every function is emitted once per instance, a shape together
// with what its parameters that are types or functions were given. What is
// left of a closure at run time is the values it captured.
final class Env{
	Env parent;
	FunctionDef owner;             // the function whose instance this belongs to
	Shape[Declaration] fns;        // variables and parameters that hold functions
	Expression[Declaration] types; // parameters that are types
	Expression[Declaration] constants; // parameters that pick a type, and the constants that they were given (see `Emitter.picks`)
	Shape[Declaration] bound;      // the types that unions bind, where they are opened (see `Emitter.bindType`)
	VarDecl[] values;              // what those types say about values of the caller: see `Emitter.closedType`
	bool hasTypes;
	Expression[void*] resolved;    // types with the parameters replaced
	uint epoch;                    // when that was (see `Emitter.bindType`)
	this(Env parent,FunctionDef owner){ this.parent=parent; this.owner=owner; hasTypes=parent&&parent.hasTypes; }
	@property bool knowsTypes(){ for(auto x=this;x;x=x.parent) if(x.hasTypes) return true; return false; }
	// A variable that holds functions inside a tuple or an array: which
	// function is where (see `Emitter.fnPlaces`).
	Shape[string][Declaration] parts;
	// What a declaration was bound to itself.
	Shape own(Declaration d,string place){
		for(auto e=this;e;e=e.parent){
			if(!place.length){ if(auto p=d in e.fns) return *p; }
			else if(auto p=d in e.parts) if(auto q=place in *p) return *q;
		}
		return null;
	}
	// (`top`: not a function that is known, see `Emitter.lookAt`.)
	static Shape top;
	// (`none`: no function at all, as in an array of functions that is empty.)
	static Shape none;
}
final class Shape{
	FunctionDef fd;
	Env env;
	int id;
	// One of several functions (see `Emitter.join`): then there is no
	// definition, and a value says which of them it is.
	Shape[] alts;
	bool isSet; // (also of no function at all: what an empty array of functions holds)
	Expression type; // no function but a type: the witness of a union (see `Emitter.typeShape`)
	this(FunctionDef fd,Env env,int id){ this.fd=fd; this.env=env; this.id=id; }
}
final class Inst{
	Shape shape;
	Env env;       // of the body: the shape's, with this instance's own parameters
	bool merged;   // a template `def f[…](…)` emitted as one function of both parameter lists
	string name;
	int state;     // 0: new, 1: its calls are being collected, 2: done
	Shape ret;     // the shape of the function it returns, if it returns one
	Shape[string] retParts; // the functions inside the tuple or array that it returns, by where they are
	bool[string] retClash;  // places where it returns different functions
	this(Shape shape,Env env,bool merged){ this.shape=shape; this.env=env; this.merged=merged; }
	@property FunctionDef fd(){ return shape.fd; }
}

// ---- Calls that run backwards ----
// `f(c,y) := x` defines `y` as what `f` would have to be given, beside `c`,
// to give `x`. The frontend reverses a function into a function (in
// ast.reverse); here the definition becomes a call of that one, with the
// arguments arranged as the simulator arranges them when it gets there. Two
// kinds of node stand for what the frontend has no expression for.
// A function run backwards: it stands for the function of a reversed call.
final class ReversedExp: Expression{
	Expression f;
	this(Expression f){ this.f=f; }
	override ReversedExp copyImpl(CopyArgs args){ return new ReversedExp(f.copy(args)); }
	override string toString(){ return "reverse("~f.toString()~")"; }
	override @property string kind(){ return "reversed function"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(f); }
}
// A value that is one of several functions (see `Emitter.join`), taken as
// the `k`-th of them: what a call of such a value calls, if the value is
// that one. And whether the value is the `k`-th of its functions.
final class AltExp: Expression{
	Expression f;
	size_t k;
	this(Expression f,size_t k){ this.f=f; this.k=k; }
	override AltExp copyImpl(CopyArgs args){ return new AltExp(f.copy(args),k); }
	override string toString(){ return format("alt%s(%s)",k,f.toString()); }
	override @property string kind(){ return "function"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(f); }
}
final class TagExp: Expression{
	Expression f;
	size_t k;
	this(Expression f,size_t k){ this.f=f; this.k=k; }
	override TagExp copyImpl(CopyArgs args){ return new TagExp(f.copy(args),k); }
	override string toString(){ return format("is%s(%s)",k,f.toString()); }
	override @property string kind(){ return "test"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(f); }
}
// A call of a value that is no function at all: what gives the value fails
// before the call (an index into an array that is empty).
final class NoCallExp: Expression{
	Expression f,arg;
	this(Expression f,Expression arg){ this.f=f; this.arg=arg; }
	override NoCallExp copyImpl(CopyArgs args){ return new NoCallExp(f.copy(args),arg.copy(args)); }
	override string toString(){ return "nocall("~f.toString()~")"; }
	override @property string kind(){ return "call"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(f)) return r;
		return dg(arg);
	}
}
// A value that is computed once, `held`, before `body`, in which a
// `HeldExp` stands for it: the function of a call of one of several
// functions, which the call asks which it is and then calls.
final class HoldExp: Expression{
	Expression held,body;
	this(Expression held,Expression body){ this.held=held; this.body=body; }
	override HoldExp copyImpl(CopyArgs args){ assert(0,"a held value is not copied"); }
	override string toString(){ return "hold("~held.toString()~"; "~body.toString()~")"; }
	override @property string kind(){ return "held value"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(held)) return r;
		return dg(body);
	}
}
final class HeldExp: Expression{
	HoldExp owner;
	this(){}
	override HeldExp copyImpl(CopyArgs args){ auto r=new HeldExp; r.owner=owner; return r; }
	override string toString(){ return "held"; }
	override @property string kind(){ return "held value"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
}
// A statement that fails when it is reached, as the simulator does where it
// finds out during the run that something cannot be done.
final class FailExp: Expression{
	string message;
	string said; // what the frontend said about it, which is said first
	this(string message,string said=null){ this.message=message; this.said=said; }
	override FailExp copyImpl(CopyArgs args){ return new FailExp(message,said); }
	override string toString(){ return "fail(\""~message~"\")"; }
	override @property string kind(){ return "failure"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
}
// A statement that fails unless what `as` has classical is the same in the
// value `e` of every basis state (`classicalize` in qsim.d).
final class SameExp: Expression{
	Expression e,as;
	this(Expression e,Expression as){ this.e=e; this.as=as; }
	override SameExp copyImpl(CopyArgs args){ return new SameExp(e.copy(args),as); }
	override string toString(){ return "same("~e.toString()~" as "~as.toString()~")"; }
	override @property string kind(){ return "check"; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(e); }
}

// ---- Values that are handed over ----
// Where a function uses a variable for the last time: nothing that runs after
// that reads what the variable holds then. Such a use can have the value as it
// is, where any other one needs a copy, and a function that is handed such a
// value for a `const` parameter can change it where it lies (see
// `Emitter.handsOver`). This is found once per function, on what the frontend made
// of it, from its end to its start.
//
// A variable counts by its name, as it does in the D program. A use counts as
// the last one only if the variable occurs nowhere else in the statement, but
// for what is computed before in any case: the condition of a conditional
// value around the use, and the other arguments of the same call. So it does
// not matter in which order the D program computes the parts of a statement.
final class LastUses{
	bool[void*] last;   // the uses: a variable, or a component of one
	bool[string] names; // the variables of these
	ulong[void*] needed; // uses of a whole tuple of which only some components, these, are used again
	// What is used up while something that is computed earlier, and not done
	// yet, refers to it: `b` in `f(a,b)` where both are `w` and the first
	// parameter is `const`, or `w` in `w[g(w)]`. The frontend takes it for
	// the last use of a value that nobody has any more.
	bool[void*] besides;
	static struct Names{ // some of the variables, and of the components of those that are tuples, by their numbers
		ulong[8] w;
		bool any() const{ foreach(x;w) if(x) return true; return false; }
		bool meets(const Names b) const{ foreach(i,x;w) if(x&b.w[i]) return true; return false; }
		void add(int i){ w[i/64]|=1UL<<(i%64); }
		Names or(const Names b) const{ Names r; foreach(i,ref x;r.w) x=w[i]|b.w[i]; return r; }
		Names and(const Names b) const{ Names r; foreach(i,ref x;r.w) x=w[i]&b.w[i]; return r; }
		Names without(const Names b) const{ Names r; foreach(i,ref x;r.w) x=w[i]&~b.w[i]; return r; }
	}
	private{
		int[2][string] numbers; // the first one, and how many
		int count;
		bool[string] barred;    // read where a use does not show: in a function made with them, in a type
		bool[void*] seenTypes, met;
		Names[void*] inside;    // what occurs in an expression
		bool marking=true;
	}
	this(FunctionDef fd){
		bar(fd.body_);
		foreach(p;fd.params) barType(p.vtype);
		beside(fd.body_);
		flow(fd.body_,Names.init);
		inside=null; seenTypes=null; met=null;
	}
	// The variable that an expression is or is a component of, and which
	// component that is (-1: not known, or several); null if it is neither.
	static Identifier root(Expression e,ref long[] path){
		path=null;
		for(;;){
			while(auto ta=cast(TypeAnnotationExp)e) e=ta.e;
			if(auto id=cast(Identifier)e) return id;
			if(auto ie=cast(IndexExp)e){
				long at=-1;
				if(ie.a){
					auto k=ie.a.asIntegerConstant();
					if(k) if(k.get()>=0&&k.get()<1<<20) at=k.get().toLong();
				}
				path=[at]~path;
				e=ie.e;
			}else if(auto se=cast(SliceExp)e){ path=[-1L]~path; e=se.e; }
			else return null;
		}
	}
private:
	static bool mayStore(Expression t){
		while(auto ct=cast(ClassicalTy)t) t=ct.inner;
		if(!t) return true;
		if(auto tt=cast(TupleTy)t) return tt.types.any!(x=>mayStore(x));
		return !t.isLeafType()&&!isFixedIntTy(t);
	}
	// How many components a variable has that are looked at apart: those of a tuple.
	static int partsOf(Expression t){
		while(auto ct=cast(ClassicalTy)t) t=ct.inner;
		auto tt=cast(TupleTy)t;
		return tt&&tt.length&&tt.length<=16?cast(int)tt.length:1;
	}
	// The numbers of a variable, or of the component of it that a path leads to or into.
	Names numbersOf(Identifier id,long[] path){
		Names r;
		auto d=id.meaning;
		if(!d||cast(FunctionDef)d||cast(DatDecl)d) return r;
		auto n=d.getName;
		if(n in barred) return r;
		immutable parts=partsOf(id.type);
		auto p=n in numbers;
		if(!p){
			if(count+parts>512||!mayStore(id.type)) return r;
			numbers[n]=[count,parts];
			count+=parts;
			p=n in numbers;
		}
		// (Another variable of that name can have another type.)
		if(path.length&&path[0]>=0&&parts>1&&(*p)[1]==parts&&path[0]<parts){ r.add((*p)[0]+cast(int)path[0]); return r; }
		foreach(i;0..(*p)[1]) r.add((*p)[0]+i);
		return r;
	}
	void barAll(FunctionDef fd){ foreach(d;fd.capturedDecls) barred[d.getName]=true; }
	void barType(Expression t){
		if(!t||cast(void*)t in seenTypes) return;
		seenTypes[cast(void*)t]=true;
		foreach(id;t.freeIdentifiers) if(id.meaning&&mayStore(id.type)) barred[id.meaning.getName]=true;
	}
	static bool makesFunctions(Expression e){
		if(!e) return false;
		if(cast(LambdaExp)e||cast(FunctionDef)e) return true;
		if(auto we=cast(WithExp)e) if(makesFunctions(we.itrans)) return true;
		if(auto ve=cast(VectorForExp)e) if(ve.fd&&makesFunctions(ve.fd.body_)) return true;
		foreach(x;e.components) if(makesFunctions(x)) return true;
		return false;
	}
	void bar(Expression e){
		if(!e) return;
		if(auto fd=cast(FunctionDef)e){ barAll(fd); return; }
		if(auto le=cast(LambdaExp)e){ barAll(le.fd); return; }
		if(auto ve=cast(VectorForExp)e) if(ve.fd&&makesFunctions(ve.fd.body_)) barAll(ve.fd);
		if(auto id=cast(Identifier)e) barType(id.type);
		if(auto ta=cast(TypeAnnotationExp)e) barType(ta.t);
		if(auto we=cast(WithExp)e) bar(we.itrans);
		foreach(x;e.components) bar(x);
	}
	void beside(Expression e){
		if(!e||cast(Type)e) return;
		// (Of one variable, but for two components that are apart.)
		static bool sameStorage(Expression x,Expression y){
			long[] p,q;
			auto a=root(x,p), b=root(y,q);
			if(!a||!b||!a.meaning||!b.meaning||a.meaning.getName!=b.meaning.getName) return false;
			foreach(i;0..min(p.length,q.length)) if(p[i]>=0&&q[i]>=0&&p[i]!=q[i]) return false;
			return true;
		}
		void usedUp(Expression x,Expression held){
			if(!x||x is held||cast(Type)x||cast(FunctionDef)x||cast(LambdaExp)x) return;
			long[] path;
			if(root(x,path)&&!x.constLookup&&!x.implicitDup&&mayStore(x.type)&&sameStorage(x,held)) besides[cast(void*)x]=true;
			if(auto le=cast(LetExp)x){ foreach(y;le.s.s) usedUp(y,held); usedUp(le.e,held); return; }
			foreach(y;x.components) usedUp(y,held);
		}
		void refersTo(Expression a){
			while(auto ta=cast(TypeAnnotationExp)a) a=ta.e;
			if(auto tpl=cast(TupleExp)a){ foreach(x;tpl.e) refersTo(x); return; }
			if(auto ve=cast(VectorExp)a){ foreach(x;ve.e) refersTo(x); return; }
			long[] path;
			if(a&&a.constLookup&&mayStore(a.type)&&root(a,path)) usedUp(e,a);
		}
		if(auto ce=cast(CallExp)e) refersTo(ce.arg);
		else if(cast(DefineExp)e||cast(AAssignExp)e){}
		else if(auto be=cast(ABinaryExp)e){ refersTo(be.e1); refersTo(be.e2); }
		else if(auto ie=cast(IndexExp)e){ auto b=ie.e; long[] path; if(root(b,path)&&mayStore(b.type)) usedUp(ie.a,b); }
		else if(auto se=cast(SliceExp)e){ auto b=se.e; long[] path; if(root(b,path)&&mayStore(b.type)){ usedUp(se.l,b); usedUp(se.r,b); } }
		if(auto fd=cast(FunctionDef)e) return;
		if(auto le=cast(LambdaExp)e) return;
		if(auto le=cast(LetExp)e){ foreach(x;le.s.s) beside(x); beside(le.e); return; }
		if(auto we=cast(WithExp)e) beside(we.itrans);
		foreach(x;e.components) beside(x);
	}
	Names occ(Expression e){
		if(!e) return Names.init;
		if(auto p=cast(void*)e in inside) return *p;
		Names r;
		long[] path;
		if(auto id=root(e,path)){
			r=numbersOf(id,path);
			for(Expression x=e;x !is id;){
				if(auto ta=cast(TypeAnnotationExp)x){ r=r.or(occ(ta.t)); x=ta.e; }
				else if(auto ie=cast(IndexExp)x){ r=r.or(occ(ie.a)); x=ie.e; }
				else if(auto se=cast(SliceExp)x){ r=r.or(occ(se.l)).or(occ(se.r)); x=se.e; }
				else assert(0);
			}
		}else if(cast(FunctionDef)e){} // (what it uses is barred)
		else{
			if(auto we=cast(WithExp)e) r=occ(we.itrans);
			foreach(x;e.components) r=r.or(occ(x));
		}
		return inside[cast(void*)e]=r;
	}
	// What a definition gives a value as a whole, and what occurs in the rest of its left side.
	void targets(Expression lhs,ref Names whole,ref Names rest){
		while(auto ta=cast(TypeAnnotationExp)lhs) lhs=ta.e;
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) targets(x,whole,rest); return; }
		if(auto ve=cast(VectorExp)lhs){ foreach(x;ve.e) targets(x,whole,rest); return; }
		if(auto ce=cast(CatExp)lhs){ targets(ce.e1,whole,rest); targets(ce.e2,whole,rest); return; }
		if(auto id=cast(Identifier)lhs){ whole=whole.or(numbersOf(id,null)); return; }
		rest=rest.or(occ(lhs));
	}
	static bool calls(Expression lhs){
		while(auto ta=cast(TypeAnnotationExp)lhs) lhs=ta.e;
		if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!(x=>calls(x));
		return cast(CallExp)lhs!is null;
	}
	// What is read from a statement on, given what is read after it.
	Names flow(Expression e,Names after){
		if(!e) return after;
		if(auto ce=cast(CompoundExp)e){ foreach_reverse(x;ce.s) after=flow(x,after); return after; }
		if(auto ce=cast(CommaExp)e) return flow(ce.e1,flow(ce.e2,after));
		if(auto ie=cast(IteExp)e) return value(ie.cond,flow(ie.then,after).or(flow(ie.othw,after)));
		if(auto fe=cast(ForExp)e){
			auto at=rounds(after,(Names n)=>flow(fe.bdy,n));
			Names r=at;
			fe.aggr.componentsImpl((Expression x){ if(x) r=r.or(occ(x)); return 0; });
			return r;
		}
		if(auto re=cast(RepeatExp)e) return rounds(after,(Names n)=>flow(re.bdy,n)).or(occ(re.num));
		if(auto we=cast(WhileExp)e) return rounds(Names.init,(Names n)=>value(we.cond,after.or(flow(we.bdy,n))));
		if(auto dw=cast(DoWhileExp)e) return rounds(Names.init,(Names n)=>flow(dw.bdy,value(dw.cond,after.or(flow(dw.reset,n)))));
		if(auto we=cast(WithExp)e) return flow(we.trans,flow(we.bdy,flow(we.itrans,after)));
		if(auto re=cast(ReturnExp)e) return value(re.e,Names.init);
		if(auto de=cast(DefineExp)e) return define(de,after);
		if(auto ae=cast(AssignExp)e) return define(ae,after);
		if(auto ae=cast(AAssignExp)e){
			auto l=occ(ae.e1);
			visit(ae.e2,l,after);
			return after.or(l).or(occ(ae.e2));
		}
		// (What is forgotten is not looked at, in a function that works on one
		// state, unless the program says what it is.)
		if(auto fe=cast(ForgetExp)e) return fe.val?after.or(occ(e)):after;
		if(cast(FunctionDef)e) return after.or(occ(e));
		return value(e,after);
	}
	Names define(ABinaryExp de,Names after){
		// (A function on the left side runs backwards: see `loweredReverse`.)
		if(calls(de.e1)) return after.or(occ(de));
		Names whole, rest;
		targets(de.e1,whole,rest);
		after=after.without(whole);
		visit(de.e2,rest,after);
		return after.or(rest).or(occ(de.e2));
	}
	Names value(Expression e,Names after){
		if(!e) return after;
		visit(e,Names.init,after);
		return after.or(occ(e));
	}
	// A loop: `round` gives what is read before a round, given what is read
	// after it. (What is read before the next round counts as read after one.)
	Names rounds(Names after,scope Names delegate(Names) round){
		immutable was=marking;
		marking=false;
		Names at=after;
		for(;;){
			auto n=at.or(round(at));
			if(n==at) break;
			at=n;
		}
		marking=was;
		if(marking) round(at);
		return at;
	}
	// (`again`: what is used elsewhere in the statement or after it.)
	void mark(Expression e,Names what,bool ends,Names again){
		if(!marking) return;
		auto key=cast(void*)e;
		// (Met twice, it is two places in the program: it counts for neither.)
		immutable twice=(key in met)!is null;
		met[key]=true;
		last.remove(key); needed.remove(key);
		if(twice||!what.any) return;
		long[] path;
		auto name=root(e,path).meaning.getName;
		if(ends){ last[key]=true; names[name]=true; return; }
		if(path.length) return;
		auto p=name in numbers;
		if(!p||(*p)[1]<2) return;
		ulong parts=0, all=0;
		foreach(i;0..(*p)[1]){
			Names one;
			one.add((*p)[0]+i);
			all|=1UL<<i;
			if(one.meets(again)) parts|=1UL<<i;
		}
		if(parts!=all){ needed[key]=parts; names[name]=true; }
	}
	// Finds the last uses in an expression. `outside`: what occurs elsewhere
	// in the statement, `after`: what is read after it.
	void visit(Expression e,Names outside,Names after){
		if(!e||!marking) return;
		if(auto ta=cast(TypeAnnotationExp)e){ visit(ta.e,outside,after); return; }
		if(auto ie=cast(IteExp)e){
			// The condition is computed before one of the blocks, and only one of them.
			visit(ie.cond,outside.or(occ(ie.then)).or(occ(ie.othw)),after);
			foreach(b;[ie.then,ie.othw]) if(b&&b.s.length==1) visit(b.s[0],outside,after);
			return;
		}
		if(cast(AndThenExp)e||cast(OrElseExp)e){
			auto be=cast(ABinaryExp)e;
			visit(be.e1,outside.or(occ(be.e2)),after);
			visit(be.e2,outside,after);
			return;
		}
		if(auto le=cast(LetExp)e){
			// One statement after the other. What the rest of the statement
			// reads may come before or after them: it counts as read after.
			flow(le.s,value(le.e,after.or(outside)));
			return;
		}
		if(cast(CompoundExp)e||cast(LambdaExp)e||cast(FunctionDef)e||cast(VectorForExp)e||cast(DefineExp)e||cast(AAssignExp)e||cast(Type)e) return;
		if(auto ce=cast(CallExp)e){
			// What it is lent, until it is done, and what is computed before it runs.
			static struct Lent{ Expression e; Names what; long[] path; }
			Lent[] lent;
			Expression[] others;
			void gather(Expression a){
				auto x=a;
				while(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
				if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) gather(y); return; }
				if(auto ve=cast(VectorExp)x){ foreach(y;ve.e) gather(y); return; }
				long[] path;
				if(x.constLookup&&mayStore(x.type)) if(auto id=root(x,path)){ lent~=Lent(x,numbersOf(id,path),path); return; }
				others~=x;
			}
			if(ce.arg) gather(ce.arg);
			auto callee=occ(ce.e);
			foreach(i,ref l;lent){
				bool ends=!l.what.meets(outside)&&!l.what.meets(after)&&!l.what.meets(callee);
				auto again=outside.or(after).or(callee);
				foreach(j,ref m;lent) if(i!=j&&l.what.meets(m.what)){
					// (Two components that are apart are two values.)
					bool apart=false;
					foreach(n;0..min(l.path.length,m.path.length)) if(l.path[n]>=0&&m.path[n]>=0&&l.path[n]!=m.path[n]) apart=true;
					if(!apart){ ends=false; again=again.or(m.what); }
				}
				mark(l.e,l.what,ends,again);
			}
			Names all;
			foreach(ref l;lent) all=all.or(occ(l.e));
			foreach(i,x;others){
				auto o=outside.or(callee).or(all);
				foreach(j,y;others) if(i!=j) o=o.or(occ(y));
				visit(x,o,after);
			}
			visit(ce.e,outside.or(occ(ce.arg)),after);
			return;
		}
		long[] path;
		if(auto id=root(e,path)){
			auto what=numbersOf(id,path);
			mark(e,what,!what.meets(outside)&&!what.meets(after),outside.or(after));
			return;
		}
		Expression[] parts;
		foreach(x;e.components) parts~=x;
		foreach(i,x;parts){
			auto o=outside;
			foreach(j,y;parts) if(i!=j) o=o.or(occ(y));
			visit(x,o,after);
		}
	}
}

// Where the variables of a function get their values, by the names under which
// slq2d stores them: from what expression, or as the counter of which loop.
// `unclear`: also from elsewhere, or nobody knows.
final class Definitions{
	static struct Definition{
		Expression value;
		ForExp loop;
		int parameter=-1;     // which one, of those of all `fds`
		ForExp[string] loops; // around it, by the names of their counters: see `plainCounter`
	}
	Definition[][string] of;
	bool[string] unclear;
	// The same for what is stored: a value, and the variable that it is given
	// to, or the variables that its components are given to.
	static struct Given{ Expression value; Identifier[] targets; bool whole; }
	Given[] givens;
	bool[string] written;  // something is written into them, or they get what they are in another way
	bool[string] captured; // a function that is made here uses them up
	bool[string] held;     // … or holds copies of them
	private ForExp[string] around;
	private bool[void*] plain;
	static string counterName(ForExp fe){ return fe.loopVar?fe.loopVar.getName:fe.var?fe.var.name:null; }
	// Whether the name of the counter means the counter everywhere in the
	// loop: nothing in there is defined by that name.
	bool plainCounter(ForExp fe){
		if(auto p=cast(void*)fe in plain) return *p;
		auto name=counterName(fe);
		bool defined=false;
		void target(Expression lhs){
			if(!lhs||defined) return;
			if(auto id=cast(Identifier)lhs){ if(id.meaning&&id.meaning.getName==name||id.name==name) defined=true; return; }
			if(auto ie=cast(IndexExp)lhs) return target(ie.e);
			if(auto se=cast(SliceExp)lhs) return target(se.e);
			foreach(x;lhs.components) target(x);
		}
		void look(Expression e){
			if(!e||defined) return;
			if(auto de=cast(DefineExp)e) target(de.e1);
			if(auto ae=cast(AAssignExp)e) target(ae.e1);
			if(auto inner=cast(ForExp)e){
				if(counterName(inner)==name||inner.pattern){ defined=true; return; }
				inner.aggr.componentsImpl((Expression x){ look(x); return 0; });
				look(inner.bdy);
				return;
			}
			if(auto ve=cast(VectorForExp)e) if(ve.fd){ foreach(p;ve.fd.params) if(p.getName==name) defined=true; look(ve.fd.body_); }
			if(auto we=cast(WithExp)e) look(we.itrans);
			if(cast(FunctionDef)e||cast(LambdaExp)e||cast(Type)e) return;
			if(auto le=cast(LetExp)e){ foreach(x;le.s.s) look(x); look(le.e); return; } // (`components` can leave out what it defines)
			foreach(x;e.components) look(x);
		}
		look(fe.bdy);
		return plain[cast(void*)fe]=name.length&&!defined;
	}
	this(FunctionDef[] fds){
		int k=0;
		foreach(fd;fds){
			foreach(p;fd.params) of[p.getName]~=Definition(null,null,k++);
			visit(fd.body_);
		}
	}
private:
	void into(Expression lhs){
		if(!lhs) return;
		if(auto id=cast(Identifier)lhs){ written[id.meaning?id.meaning.getName:id.name]=true; return; }
		if(auto ie=cast(IndexExp)lhs) return into(ie.e);
		if(auto se=cast(SliceExp)lhs) return into(se.e);
		if(auto ta=cast(TypeAnnotationExp)lhs) return into(ta.e);
		foreach(x;lhs.components) into(x);
	}
	static bool names(Expression lhs,ref Identifier[] targets){
		while(auto ta=cast(TypeAnnotationExp)lhs) lhs=ta.e;
		if(auto id=cast(Identifier)lhs){ targets~=id; return id.meaning!is null; }
		if(cast(WildcardExp)lhs) return true;
		if(auto tpl=cast(TupleExp)lhs) return tpl.e.all!(x=>names(x,targets));
		if(auto ve=cast(VectorExp)lhs) return ve.e.all!(x=>names(x,targets));
		if(auto ce=cast(CatExp)lhs) return names(ce.e1,targets)&&names(ce.e2,targets); // (`for x in xs` is `[x]~rest:=rest`)
		return false;
	}
	void none(Expression lhs){
		if(!lhs) return;
		if(auto id=cast(Identifier)lhs){ unclear[id.meaning?id.meaning.getName:id.name]=true; return; }
		// (The place in `a[i]` is only read.)
		if(auto ie=cast(IndexExp)lhs) return none(ie.e);
		if(auto se=cast(SliceExp)lhs) return none(se.e);
		if(auto ta=cast(TypeAnnotationExp)lhs) return none(ta.e);
		foreach(x;lhs.components) none(x);
	}
	void define(Expression lhs,Expression rhs){
		while(auto ta=cast(TypeAnnotationExp)lhs) lhs=ta.e;
		if(auto id=cast(Identifier)lhs) if(id.meaning){
			of[id.meaning.getName]~=Definition(rhs,null,-1,around);
			givens~=Given(rhs,[id],true);
			return;
		}
		static Expression[] parts(Expression e){
			while(auto ta=cast(TypeAnnotationExp)e) e=ta.e;
			if(auto tpl=cast(TupleExp)e) return tpl.e;
			if(auto ve=cast(VectorExp)e) return ve.e;
			return null;
		}
		auto l=parts(lhs),r=rhs?parts(rhs):null;
		if(l.length&&l.length==r.length){ foreach(i,x;l) define(x,r[i]); return; }
		none(lhs);
		Identifier[] targets;
		if(names(lhs,targets)) givens~=Given(rhs,targets);
		else into(lhs);
	}
	// A type can have blocks in it, whose variables have names, too: `𝔹^(let { r := dup(n); r += 1; } in r)`.
	private bool[void*] typesSeen;
	void inType(Expression t){
		if(!t||t.isLeafType()||cast(void*)t in typesSeen) return;
		typesSeen[cast(void*)t]=true;
		void look(Expression x){
			if(!x||x.isLeafType()) return;
			if(cast(LetExp)x) return visit(x);
			foreach(y;x.components) look(y);
		}
		look(t);
	}
	void visit(Expression e){
		if(!e) return;
		inType(e.type);
		if(auto ta=cast(TypeAnnotationExp)e) inType(ta.t);
		if(auto de=cast(DefineExp)e){
			foreach(w;de.witnesses) unclear[w.getName]=true;
			define(de.e1,de.e2);
			if(de.isSwap) into(de.e1);
			visit(de.e1); visit(de.e2);
			return;
		}
		if(auto ae=cast(AssignExp)e){ foreach(w;ae.witnesses) unclear[w.getName]=true; define(ae.e1,ae.e2); visit(ae.e1); visit(ae.e2); return; }
		if(auto ae=cast(AAssignExp)e){ none(ae.e1); into(ae.e1); visit(ae.e2); return; }
		if(auto fe=cast(ForExp)e){
			auto name=counterName(fe);
			auto outside=around;
			if(fe.pattern){ none(fe.pattern); into(fe.pattern); }
			if(name.length){
				if(!fe.aggr.isRange()) unclear[name]=true;
				else{
					of[name]~=Definition(null,fe,-1,around);
					if(plainCounter(fe)){ around=around.dup; around[name]=fe; } // (what it is there: this and nothing else)
				}
			}
			visit(fe.bdy);
			around=outside;
			fe.aggr.componentsImpl((Expression x){ visit(x); return 0; });
			return;
		}
		if(auto ve=cast(VectorForExp)e) if(ve.fd){ foreach(p;ve.fd.params) unclear[p.getName]=written[p.getName]=true; visit(ve.fd.body_); }
		if(auto we=cast(WithExp)e) visit(we.itrans);
		if(auto oe=cast(OpenExp)e) if(oe.declares) foreach(w;oe.witnesses) unclear[w.getName]=true;
		void holds(FunctionDef fd){ foreach(d;fd.capturedDecls) if(d !in fd.captures||fd.isConsumedCapture(d)) captured[d.getName]=true; else held[d.getName]=true; }
		if(auto fd=cast(FunctionDef)e) holds(fd);
		if(auto le=cast(LambdaExp)e) holds(le.fd);
		if(cast(FunctionDef)e||cast(LambdaExp)e||cast(Type)e) return;
		if(auto le=cast(LetExp)e){
			// (`components` can leave out what it defines. And `let x := v in x`
			// is `v`, which is given to whatever the whole is given to.)
			immutable before=givens.length;
			foreach(k,x;le.s.s){ visit(x); if(!k&&le.isForward(true)) givens.length=before; }
			visit(le.e);
			return;
		}
		foreach(x;e.components) visit(x);
	}
}

final class Emitter{
	alias K=CTy.Kind;
	// The instance being emitted, and the root of all environments.
	Inst cur;
	Env env;
	Env rootEnv;
	this(){
		rootEnv=new Env(null,null); env=rootEnv;
		Env.top=new Shape(null,null,-1);
		Env.none=new Shape(null,null,0);
		Env.none.isSet=true;
		shapeList~=Env.none;
	}
	// What holds one function or another holds one of the two: a shape
	// whose values carry a tag that says which of its functions they are,
	// with what that one holds (`struct C<id> { int tag; C<a> c0; C<b> c1; }`).
	// A call of such a value is a call of the function that it is (see
	// `dispatch`). More than a handful of functions is taken for a mistake.
	Shape[string] setTable;
	Shape join(Shape a,Shape b){
		if(a is null) return b;
		if(b is null||a is b) return a;
		if(a is Env.top||b is Env.top) return Env.top;
		if(a is Env.none) return b;
		if(b is Env.none) return a;
		Shape[] ms;
		foreach(x;(a.alts.length?a.alts:[a])~(b.alts.length?b.alts:[b])) if(!ms.canFind!(m=>m is x)) ms~=x;
		ms.sort!((x,y)=>x.id<y.id);
		if(ms.length>24) return Env.top;
		if(a.alts.length==ms.length) return a;
		if(b.alts.length==ms.length) return b;
		auto key=ms.map!(m=>to!string(m.id)).join(",");
		if(auto p=key in setTable) return *p;
		auto r=new Shape(null,null,cast(int)shapeList.length);
		r.alts=ms; r.isSet=true;
		shapeList~=r;
		return setTable[key]=r;
	}
	// A call of a value that is one of several functions is a call of the
	// function that it is: `if is0(f) then alt0(f)(x) else alt1(f)(x)`, a
	// conditional value on what is classical, each of whose calls is a
	// call of one function like any other (a gate, a function without
	// gates that runs row by row, a function that works on a
	// superposition). What looks at calls looks at this instead of the
	// call. The function and the argument are written once per function
	// that the value can be, as copies: nothing in them may define a
	// variable, which would then be defined on one way only.
	Expression[string] dispatchMemo;
	string[void*] heldCode;
	Expression dispatch(CallExp ce){
		if(!ce||cast(AltExp)ce.e) return null;
		auto key=format("%s|%s",cast(void*)env,cast(void*)ce);
		if(auto p=key in dispatchMemo) return *p;
		Shape sh=null;
		try sh=shapeOf(ce.e); catch(Unsupported){ return null; }
		if(!sh||!sh.isSet) return null;
		if(sh is Env.none){
			// No function at all (a component of an array of functions that is always empty): the call never happens.
			auto nc=new NoCallExp(ce.e,ce.arg);
			nc.type=ce.type; nc.loc=ce.loc; nc.constLookup=ce.constLookup;
			nc.setSemCompleted();
			return dispatchMemo[key]=nc;
		}
		bool defines(Expression e){
			bool found=false;
			void rec(Expression x){
				if(!x||found) return;
				if(cast(OpenExp)x||cast(LetExp)x||cast(CompoundExp)x||cast(IteExp)x||cast(DefineExp)x||cast(AAssignExp)x||cast(VectorForExp)x||cast(FunctionDef)x||cast(ForgetExp)x||cast(WithExp)x||cast(ReturnExp)x||cast(HoldExp)x||cast(AssertExp)x){ found=true; return; }
				if(auto c=cast(CallExp)x) if(c.newFunctionVar){ found=true; return; }
				foreach(y;x.components) rec(y);
			}
			rec(e);
			return found;
		}
		if(ce.newFunctionVar) unsupported(ce,"only call of a function that is one of several");
		Expression.CopyArgs cargs={preserveSemantic:true};
		// The function is computed once, unless it is a variable; so is an
		// argument that cannot be written twice.
		HoldExp[] holds;
		Expression once(Expression x){
			auto h=new HeldExp;
			h.type=x.type; h.loc=x.loc; h.constLookup=true;
			h.setSemCompleted();
			auto ho=new HoldExp(x,null);
			ho.type=ce.type; ho.loc=ce.loc; ho.constLookup=ce.constLookup;
			ho.setSemCompleted();
			h.owner=ho;
			holds~=ho;
			return h;
		}
		Expression fun=ce.e, arg=ce.arg;
		if(!cast(Identifier)bare(fun)) fun=once(fun);
		if(defines(arg)){
			if(!arg.type) unsupported(ce,"call of one of several functions with an argument without a type");
			arg=once(arg);
		}
		Expression chain=null;
		foreach_reverse(k;0..sh.alts.length){
			immutable last=k+1==sh.alts.length;
			auto alt=new AltExp(last?fun:fun.copy(cargs),k);
			alt.type=ce.e.type; alt.loc=ce.e.loc; alt.constLookup=ce.e.constLookup;
			alt.setSemCompleted();
			auto call=new CallExp(alt,last?arg:arg.copy(cargs),ce.isSquare,ce.isClassical_);
			call.type=ce.type; call.loc=ce.loc; call.constLookup=ce.constLookup; call.byRef=ce.byRef; call.implicitDup=ce.implicitDup;
			call.checkReverse=ce.checkReverse; call.argumentsFirst=ce.argumentsFirst;
			call.setSemCompleted();
			if(last){ chain=call; continue; }
			auto tag=new TagExp(fun.copy(cargs),k);
			tag.type=Bool(true); tag.loc=ce.loc; tag.constLookup=true;
			tag.setSemCompleted();
			auto then=new CompoundExp([cast(Expression)call]), othw=new CompoundExp([chain]);
			then.type=ce.type; then.loc=ce.loc; then.setSemCompleted();
			othw.type=ce.type; othw.loc=ce.loc; othw.setSemCompleted();
			auto ite=new IteExp(tag,then,othw);
			ite.type=ce.type; ite.loc=ce.loc; ite.constLookup=ce.constLookup;
			ite.setSemCompleted();
			chain=ite;
		}
		foreach_reverse(ho;holds){ ho.body=chain; chain=ho; }
		return dispatchMemo[key]=chain;
	}
	// Whether a value of the shape is anything at run time: a function that
	// holds nothing is not, unless the value has to say which function it is.
	bool carries(Shape s){ return s.isSet||fieldsOf(s).length!=0; }
	static size_t altIndex(Shape set,Shape member){
		foreach(i,a;set.alts) if(a is member) return i;
		return size_t.max;
	}
	// A function as one of several, or one of several as one of more.
	string[string] widenings;
	string widen(string code,Shape from,Shape to,Expression at){
		if(from is to) return code;
		fieldsOf(from); fieldsOf(to);
		// (There is no value that is no function: this is never computed.)
		if(from is Env.none) return format("C%s.init",to.id);
		if(!to.alts.length) unsupported(at,format("conversion from f%s to f%s",from.id,to.id));
		if(!from.isSet){
			immutable k=altIndex(to,from);
			if(k==size_t.max) unsupported(at,format("conversion from f%s to f%s",from.id,to.id));
			return format("C%s.of%s(%s)",to.id,k,carriesNothing(from)?format("C%s()",from.id):code);
		}
		foreach(a;from.alts) if(altIndex(to,a)==size_t.max) unsupported(at,format("conversion from f%s to f%s",from.id,to.id));
		auto name=format("slqWiden%sTo%s",from.id,to.id);
		if(name !in widenings){
			auto d=format("C%s %s(C%s v){ final switch(v.tag){",to.id,name,from.id);
			foreach(i,a;from.alts) d~=format(" case %s: return C%s.of%s(%s);",i,to.id,altIndex(to,a),altOf(from,"v",i));
			widenings[name]=d~" } }";
		}
		return name~"("~code~")";
	}
	bool carriesNothing(Shape s){ return !s.isSet&&!fieldsOf(s).length; }
	// A variable is bound to a function: beside what it was bound to
	// before, if the statement can run again with another function. The
	// functions are collected over the whole program before anything is
	// translated (`changed`: something was found that was not there in the
	// last round); afterwards nothing can be added.
	bool changed,frozen;
	void bindFn(Declaration d,Shape sh){ bindIn(d,null,sh); }
	void bindPart(Declaration d,string place,Shape sh){ bindIn(d,place,sh); }
	void bindIn(Declaration d,string place,Shape sh){
		if(!sh) return;
		Shape old=null;
		if(!place.length){ if(auto p=d in env.fns) old=*p; }
		else if(auto p=d in env.parts) if(auto q=place in *p) old=*q;
		auto j=join(old,sh);
		if(j is old) return;
		if(frozen) unsupported(null,"function that a variable turns out to hold after its uses were translated (`"~d.getName~"`)");
		if(!place.length) env.fns[d]=j; else env.parts[d][place]=j;
		changed=true;
	}
	// The functions are collected again, with what the last round found.
	void newRound(){
		changed=false;
		callGraph=null; effectMemo=null; effectsSettled=false; hasGates=false; printsReferences=false;
		inQuantumBlocks=null; saysInQuantumBlock=false; afterReturns=null; assertsItself=null;
		targetMemo=null; dispatchMemo=null; reverseMemo=null;
		fieldTable=null; fieldBusy=null; boxed=null; structDecls=null; structSeen=null; widenings=null;
		foreach(_,inst;instTable){ inst.state=0; inst.retClash=null; }
	}
	// A type as it is in the instance being emitted: with the type parameters
	// of the functions around replaced by what they were given.
	Expression rtIn(Env e,Expression t){
		if(t is null) return t;
		// A variable of a function that holds a type (`a := 𝔹^n; x := v
		// coerce a`) stands for the type that it was given, as it does for
		// the frontend: the type is what its definition says, with the
		// variables that the definition mentions.
		if(e is null||!e.knowsTypes){
			if(auto k=cast(void*)t in sizesKnown) return *k;
			auto saved=env;
			env=e;
			scope(exit) env=saved;
			return sizesKnown[cast(void*)t]=knownSizes(unfoldTypeVariables(t));
		}
		if(e.epoch!=typeEpoch){ e.epoch=typeEpoch; e.resolved=null; }
		if(auto p=cast(void*)t in e.resolved) return *p;
		MapSX!(Id,Expression) subst;
		bool[Id] several;
		void replace(Declaration d,Expression by){
			if(!d.name) return;
			if(d.name.id !in subst) subst[d.name.id]=by;
			else if(subst[d.name.id] !is by) several[d.name.id]=true;
			// (Also under the name that the frontend gave it where the one that is written was taken: `T'`.)
			auto renamed=Id.intern(d.getName);
			if(renamed !in subst) subst[renamed]=by;
		}
		for(auto x=e;x;x=x.parent){
			foreach(d,type;x.types) replace(d,type);
			foreach(d,value;x.constants) replace(d,value);
		}
		// (Of two parameters of one name, one inside the other, the one that is meant: a function can hold a
		// variable whose type says the outer one.)
		if(several.length) foreach(id;t.freeIdentifiers) if(id.id in several&&id.meaning) for(auto x=e;x;x=x.parent){
			auto by=id.meaning in x.types;
			if(!by) by=id.meaning in x.constants;
			if(by){ subst[id.id]=*by; break; }
		}
		auto r=unfoldTypeVariables(t).substitute(subst);
		// (What a type is made of can be computed once it is known: `∏ τ` for a `τ` that is three types.)
		if(r !is t&&r.isSemCompleted()) r=r.eval();
		r=unfoldTypeVariables(r);
		{
			auto saved=env;
			env=e;
			scope(exit) env=saved;
			r=knownSizes(r);
		}
		e.resolved[cast(void*)t]=r;
		return r;
	}
	Expression rt(Expression t){ return rtIn(env,t); }
	// The type with the types that the function was given, but not the
	// constants (see `picks`): `[!ℕ,𝔹][i]` in an instance for the constant 1
	// is `𝔹`, which no longer says that it is the one at `i`, the witness of
	// a `⋃[i:!ℕ]. [!ℕ,𝔹][i]`. Null where there is no such constant.
	Expression beforeConstants(Expression t){
		if(!t) return null;
		bool any=false;
		for(auto x=env;x;x=x.parent) if(x.constants.length) any=true;
		if(!any) return null;
		Expression[Declaration][] saved;
		for(auto x=env;x;x=x.parent){ saved~=x.constants; x.constants=null; }
		auto resolved=env.resolved;
		env.resolved=null;
		scope(exit){
			env.resolved=resolved;
			size_t i=0;
			for(auto x=env;x;x=x.parent) x.constants=saved[i++];
		}
		return rtIn(env,t);
	}
	Expression ty(Expression e){ return e?rt(e.type):null; }
	Expression vty(VarDecl d){ return d?rt(d.vtype):null; }

	// ---- Shapes, instances and calls ----
	Shape[string] shapeTable;
	Shape[] shapeList;
	Inst[string] instTable;
	static bool isFunTy(Expression t){ return cast(ProductTy)t !is null; }
	// (⊥ is a subtype of every type, of the type of types too: it is no type for that.)
	static bool isTypeTy(Expression t){ return t&&!cast(BottomTy)unclassical(t)&&ast.type.isTypeTy(t); }
	// The type of a parameter that is given a type, or types (`τ:*[]` for a
	// `∏ τ`, a kind of numbers): what it is given is part of the instance.
	static bool typeLike(Expression t){
		if(!t) return false;
		if(isTypeTy(t)) return true;
		t=unclassical(t);
		if(cast(QNumericTy)t) return true;
		if(auto at=cast(ArrayTy)t) return typeLike(at.next);
		if(auto vt=cast(VectorTy)t) return typeLike(vt.next);
		if(auto tt=t.isTupleTy()){
			if(!tt.length) return false;
			foreach(i;0..tt.length) if(!typeLike(tt[i])) return false;
			return true;
		}
		// (What makes a type of a number: `uint` for a `w: !ℕ → *`.)
		if(auto pt=cast(ProductTy)t) return typeLike(pt.cod);
		return false;
	}
	static bool isType(Expression e){ return e&&e.type&&isTypeTy(e.type); }
	int[void*] shapesMade;
	Shape shapeFor(FunctionDef fd,Env e){
		auto key=format("%s|%s",cast(void*)fd,cast(void*)e);
		if(auto p=key in shapeTable) return *p;
		// A function that holds the function it was before, round after
		// round of a loop, is another function each time: there is no end
		// to the functions that would have to be emitted.
		if(++shapesMade[cast(void*)fd]>300) unsupported(fd,"function that is made again and again with what it was before");
		heldAccesses(fd);
		auto s=new Shape(fd,e,cast(int)shapeList.length);
		shapeList~=s;
		return shapeTable[key]=s;
	}
	// A function that reads a component of a variable around it while
	// another component of that variable is taken out (`with t:=X(x[0]){
	// k:=[dup(x[i]) for i in 1..10]; }`) does not hold the variable: the
	// frontend gives it the component, or the slice that its reads stay in,
	// as something that it holds under a name of its own (`x[1..10]`,
	// see `ast.semantic_.captureComponent`), and marks the reads. A read
	// in such a function is made a read of what the function holds, once,
	// in the function's own text: everything that looks at the function
	// then sees a variable like any other.
	bool[void*] heldSeen, heldDone;
	Declaration[][int] rebuiltOf; // the shape of a function turned around -> the variables that it puts together from components
	// (What was changed, so that a function is printed as it was written: see `writtenText`.)
	static struct HeldChange{ Expression node,e,a,r,ne,na,nr; }
	HeldChange[] heldChanges;
	void heldAsWritten(bool written){
		foreach(ref h;heldChanges){
			if(auto ie=cast(IndexExp)h.node){ ie.e=written?h.e:h.ne; ie.a=written?h.a:h.na; }
			else if(auto se=cast(SliceExp)h.node){ se.e=written?h.e:h.ne; se.l=written?h.a:h.na; se.r=written?h.r:h.nr; }
		}
	}
	string writtenText(FunctionDef fd){
		if(!heldChanges.length) return fd.toString();
		heldAsWritten(true);
		scope(exit) heldAsWritten(false);
		return fd.toString();
	}
	void heldAccesses(FunctionDef fd){
		if(!fd||!fd.body_||!fd.componentCaptures.length||cast(void*)fd in heldSeen) return;
		heldSeen[cast(void*)fd]=true;
		void rec(Expression x){
			if(!x) return;
			heldAccess(x);
			if(cast(FunctionDef)x||cast(LambdaExp)x) return; // (a function inside holds what it reads itself)
			if(auto we=cast(WithExp)x){ rec(we.trans); rec(we.bdy); rec(we.itrans); return; }
			foreach(c;x.components) rec(c);
		}
		rec(fd.body_);
	}
	void heldAccess(Expression e){
		auto ie=cast(IndexExp)e;
		auto se=cast(SliceExp)e;
		if(!ie&&!se) return;
		auto c=ie?ie.componentCapture:se.componentCapture;
		if(!c||cast(void*)e in heldDone) return;
		// (The function of the variable itself reads the variable.)
		Expression root=e;
		for(;;){
			if(auto i2=cast(IndexExp)root) root=i2.e;
			else if(auto s2=cast(SliceExp)root) root=s2.e;
			else break;
		}
		auto rid=cast(Identifier)root;
		if(!rid||!rid.scope_) return;
		auto nf=rid.scope_.getFunction();
		if(!nf||!nf.componentCaptures.canFind!(x=>x is c)) return;
		heldDone[cast(void*)e]=true;
		heldChanges~=ie?HeldChange(e,ie.e,ie.a,null):HeldChange(e,se.e,se.l,se.r);
		scope(exit){ auto h=&heldChanges[$-1]; if(ie){ h.ne=ie.e; h.na=ie.a; }else{ h.ne=se.e; h.na=se.l; h.nr=se.r; } }
		Identifier held(){
			auto id=new Identifier(c.name.id);
			id.meaning=c; id.type=c.vtype; id.loc=e.loc; id.scope_=rid.scope_; id.constLookup=true;
			id.setSemCompleted();
			return id;
		}
		if(ie){
			if(ie.componentIndex){ ie.e=held(); ie.a=ie.componentIndex; return; }
			// (What it holds is the component itself: `(c,)[0]`.)
			auto tpl=new TupleExp([cast(Expression)held()]);
			tpl.type=tupleTy([c.vtype]); tpl.loc=e.loc; tpl.constLookup=true;
			tpl.setSemCompleted();
			auto zero=LiteralExp.makeInteger(0);
			zero.loc=e.loc;
			ie.e=tpl; ie.a=zero;
			return;
		}
		// (What it holds is the slice itself: all of it.)
		auto zero=LiteralExp.makeInteger(0);
		zero.loc=e.loc;
		auto len=new FieldExp(held(),new Identifier("length"));
		len.type=ℕt(true); len.loc=e.loc;
		len.setSemCompleted();
		se.e=held(); se.l=zero; se.r=len;
	}
	CTy fnTy(Shape s){ fieldsOf(s); auto r=CTy(K.fn); r.fn=s.id; return r; }
	// The environment a function is defined in, seen from the instance being
	// emitted: that of the instance of the function around the definition.
	Env definingEnv(FunctionDef fd){
		if(!fd.scope_) return env; // made up by the frontend where it is used
		auto outer=fd.scope_.getFunction();
		if(!outer) return rootEnv;
		for(auto e=env;e;e=e.parent) if(e.owner is outer) return e;
		// A function that is defined inside a type (`𝔹^(let{ def h(…){…} … } in r)`) is
		// defined where the type is computed: the statement that defines it runs there.
		if(auto p=cast(void*)fd in definedHere) for(auto e=env;e;e=e.parent) if(e is *p) return e;
		return null;
	}
	Env[void*] definedHere;
	int letDepth; // inside the statements of a `let` that is being computed
	// The shape of the function that an expression gives: null if it is not
	// a function, or if which function it is is not known here.
	Shape shapeOf(Expression e){
		if(!e) return null;
		if(auto ta=cast(TypeAnnotationExp)e) return shapeOf(ta.e);
		if(auto id=cast(Identifier)e){
			if(!id.meaning) return null;
			if(auto sh=heldAt(id.meaning,null)) return sh;
			// The name of a function, also where a branch or a loop has its own declaration of it.
			for(auto d=id.meaning;d;d=d.splitFrom) if(auto fd=cast(FunctionDef)d){
				auto de=definingEnv(fd);
				return de?shapeFor(fd,de):null;
			}
			// A top-level variable is the function that it was defined as.
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) if(auto init=id.getInitializer()) if(init !is e) return shapeOf(init);
			return null;
		}
		if(auto le=cast(LambdaExp)e) return le.fd?shapeFor(le.fd,env):null;
		if(auto le=cast(LetExp)e) return shapeOf(le.e);
		if(auto oe=cast(OpenExp)e) return shapeOf(oe.e);
		// A component of a tuple or an array that holds functions.
		if(auto ie=cast(IndexExp)e) return shapeAtIndex(ie,null);
		if(auto re=cast(ReversedExp)e){
			auto s=shapeOf(re.f);
			return s?reversedShape(s):null;
		}
		if(auto ae=cast(AltExp)e){
			auto sh=shapeOf(ae.f);
			return sh&&ae.k<sh.alts.length?sh.alts[ae.k]:null;
		}
		if(auto ho=cast(HoldExp)e) return shapeOf(ho.body);
		if(auto he=cast(HeldExp)e) return shapeOf(he.owner.held);
		if(auto ce=cast(CallExp)e){
			if(auto d=dispatch(ce)) return shapeOf(d);
			auto t=target(ce);
			if(t.inst) return retShape(t.inst);
			// A function of the prelude for types that it is given, `measure[𝔹]`.
			if(auto inst=preludeInstance(ce,t)) return retShape(inst);
			// A copy of a function is that function.
			if(t.fd&&(preludeBuiltin(t.fd)=="dup"||measures(t.fd))) return shapeOf(ce.arg);
			return null;
		}
		if(auto ie=cast(IteExp)e){
			// One function or the other.
			static Expression last(CompoundExp c){ return c&&c.s.length?c.s[$-1]:null; }
			return known(join2(shapeOf(last(ie.then)),shapeOf(last(ie.othw))));
		}
		return null;
	}
	// Two ways to a value: what both give, if both are known.
	Shape join2(Shape a,Shape b){ return a&&b?join(a,b):null; }
	static Shape known(Shape s){ return s is Env.top?null:s; }
	// What a call calls. `inst` is the instance that runs, null for a
	// primitive or a gate (then `fd` names it) and for a function that is not
	// known (then `fd` is null too). `args` are the arguments that are passed
	// at run time, with their parameters: an argument that is a type is not.
	static struct Target{
		Inst inst;
		FunctionDef fd;
		Expression fun;       // gives the closure
		Expression[] args;
		Parameter[] params;
		Expression packed;    // one value that holds all arguments, instead of `args`
		Expression[] given;   // the values that the types among the arguments mention, see `closedType`
		size_t square;        // how many of `args` are in square brackets (a template that is one function)
	}
	Target[string] targetMemo;
	Target target(CallExp ce){
		auto key=format("%s|%s",cast(void*)env,cast(void*)ce);
		if(auto p=key in targetMemo) return *p;
		auto t=resolveTarget(ce);
		if(t.fd) targetMemo[key]=t; // what is not known yet may be known later
		return t;
	}
	// (A call of one of several functions is no call of a function that is known by its definition.)
	FunctionDef calleeFd(CallExp ce){ return dispatch(ce)?null:target(ce).fd; }
	// A parameter can pick a type: `i` where something in the function is of
	// the type `[!ℕ,𝔹][i]`, `ns` for a `∏[!𝔹^n for n in ns]`, `b` for an `if b
	// then 𝔹 else !𝔹`. Where a call gives a constant for such a parameter, the
	// function is emitted for that constant, in which the types are known.
	// The same for one that is the width of an integer, the length of a
	// vector of quantum values, or a modulus: a `𝔹^n` is a word, in one
	// column, if `n` is known, and otherwise a column for each qubit. (Not
	// where another variable of that name is around: a type mentions names.)
	bool[Id][FunctionDef] pickers;
	bool[Id][FunctionDef] sizers; // those that are nothing but a width or a length
	bool[Id][void*] pickedIn; // by a type
	bool knownWidths=true; // (SLQ2D_WIDTHS=0, for tests of the others)
	bool picks(FunctionDef fd,Parameter p){
		auto have=fd in pickers;
		if(!have){
			pickers[fd]=null; sizers[fd]=null;
			DefineExp[] defines;
			int[Id] times;
			bool[Id] names, written, sized, twice;
			bool[Id][void*] sizedIn;
			// (What is a width or a length in it.)
			void size(Expression t){
				if(!knownWidths||!t) return;
				if(auto c=cast(void*)t in sizedIn){ foreach(n,_;*c) sized[n]=true; return; }
				bool[Id] own;
				void of(Expression n){
					if(!n) return;
					// (Not in one that is computed by statements, which the frontend analyzes again when something in it is replaced.)
					bool statements=false;
					walk(n,(x){ if(cast(LetExp)x||cast(CompoundExp)x||cast(FunctionDef)x||cast(LambdaExp)x) statements=true; });
					foreach(id;n.freeIdentifiers){ own[id.id]=true; if(statements) twice[id.id]=true; }
				}
				void look(Expression t){
					if(!t||isTypeTy(t)) return;
					if(auto it=isFixedIntTy(t)) return of(it.bits);
					if(auto zm=isℤmodTy(t)) return of(zm.N);
					if(auto ct=cast(ClassicalTy)t) return look(ct.inner);
					if(auto ut=cast(UnionTy)t) return look(ut.cod);
					if(auto pt=cast(ProductTy)t){ look(pt.dom); look(pt.cod); return; }
					if(auto vt=cast(VectorTy)t){ if(isQuantum(vt)) of(vt.num); return look(vt.next); }
					if(auto at=cast(ArrayTy)t) return look(at.next);
					if(auto tt=cast(TupleTy)t) foreach(x;tt.types) look(x);
				}
				look(t);
				sizedIn[cast(void*)t]=own;
				foreach(n,_;own) sized[n]=true;
			}
			void type(Expression t){
				if(!t) return;
				size(t);
				if(auto c=cast(void*)t in pickedIn){ foreach(n,_;*c) names[n]=true; return; }
				bool[Id] own;
				void look(Expression t){
					if(!t) return;
					if(auto ct=cast(ClassicalTy)t) return look(ct.inner);
					if(auto ut=cast(UnionTy)t) return look(ut.cod);
					if(auto pt=cast(ProductTy)t){ look(pt.dom); look(pt.cod); return; }
					if(auto vt=cast(VectorTy)t) return look(vt.next);
					if(auto at=cast(ArrayTy)t) return look(at.next);
					if(auto tt=cast(TupleTy)t){ foreach(x;tt.types) look(x); return; }
					if(auto ta=cast(TypeAnnotationExp)t) return look(ta.e);
					if(auto vt=cast(VariadicTy)t) t=vt.next;
					else if(!cast(IndexExp)t&&!cast(IteExp)t&&!cast(LetExp)t) return;
					foreach(id;t.freeIdentifiers) own[id.id]=true;
				}
				look(t);
				pickedIn[cast(void*)t]=own;
				foreach(n,_;own) names[n]=true;
			}
			void assigned(Expression x){
				if(!x) return;
				if(auto id=cast(Identifier)x){ written[id.id]=true; times[id.id]=times.get(id.id,0)+1; }
				// (Not what says which component it is.)
				if(auto ie=cast(IndexExp)x) return assigned(ie.e);
				if(auto se=cast(SliceExp)x) return assigned(se.e);
				if(auto ta=cast(TypeAnnotationExp)x) return assigned(ta.e);
				foreach(y;x.components) assigned(y);
			}
			// (As it is written: what the calls in it call is not known here.)
			void look(Expression x){
				void inside(FunctionDef f){
					if(!f) return;
					if(f !is fd) foreach(q;f.params) if(q.name) twice[q.name.id]=true;
					foreach(q;f.params) type(q.vtype);
					if(f.ftype) type(f.ftype.cod);
					look(f.body_);
				}
				if(!x) return;
				if(auto g=cast(FunctionDef)x) return inside(g);
				if(auto le=cast(LambdaExp)x) return inside(le.fd);
				if(auto vfe=cast(VectorForExp)x) inside(vfe.fd);
				if(auto we=cast(WithExp)x){ look(we.trans); look(we.bdy); look(we.itrans); return; }
				if(auto de=cast(DefineExp)x){
					assigned(de.e1);
					if(auto id=cast(Identifier)de.e1) if(id.type&&isInteger(id)&&unclassical(id.type) !is id.type) defines~=de;
				}else if(auto ae=cast(AAssignExp)x) assigned(ae.e1);
				if(auto fe=cast(ForExp)x){ if(fe.var) twice[fe.var.id]=true; if(fe.loopVar&&fe.loopVar.name) twice[fe.loopVar.name.id]=true; }
				if(x.type&&!isTypeTy(x.type)) type(x.type);
				foreach(y;x.components) look(y);
			}
			look(fd);
			// (The type of a variable from around the function says it with the names from there.)
			foreach(d;fd.capturedDecls) if(auto vd=cast(VarDecl)d) if(vd.vtype) foreach(id;vd.vtype.freeIdentifiers) twice[id.id]=true;
			foreach(n,_;sized) if(n !in twice&&n !in names) names[n]=sizers[fd][n]=true;
			foreach(p2;fd.params) if(p2.name) times[p2.name.id]=times.get(p2.name.id,0)+1;
			foreach(de;defines){
				auto id=cast(Identifier)de.e1;
				if(id.id in sized&&id.id !in twice&&times.get(id.id,0)==1) localSizes[fd]~=de;
			}
			// (What the function changes is not the constant that it was given.)
			foreach(n;written.keys) names.remove(n);
			pickers[fd]=names;
			have=fd in pickers;
		}
		return p&&p.name&&(p.name.id in *have)!is null;
	}
	// The value of an argument, if that is written out: a number, or an array or a tuple of numbers.
	// (`computed`: or if it is computed from such numbers, which it then says.)
	Expression constantOf(Expression e,bool* computed=null){
		auto b=e;
		while(auto ta=cast(TypeAnnotationExp)b) b=ta.e;
		if(auto id=cast(Identifier)b){
			// (What has the name in a loop or a block is another declaration of the same variable, which nothing changes: see `picks`.)
			for(auto x=env;x;x=x.parent) for(auto d=id.meaning;d;d=d.splitFrom) if(auto c=d in x.constants) return *c;
			if(knownWidths) if(auto vd=cast(VarDecl)id.meaning) if(vd.scope_&&cast(TopScope)vd.scope_&&vd.initializer&&!cast(Identifier)vd.initializer) return constantOf(vd.initializer);
			return null;
		}
		BigInt v;
		if(cast(LiteralExp)b) return constValue(b,v)?b:null;
		if(computed&&knownWidths) if(auto be=cast(ABinaryExp)b){
			if(!be.type||!isInteger(be)) return null;
			BigInt x,y;
			bool number(Expression e,ref BigInt v){ auto c=constantOf(e,computed); return c&&constValue(c,v); }
			if(!cast(AddExp)be&&!cast(SubExp)be&&!cast(NSubExp)be&&!cast(MulExp)be&&!cast(IDivExp)be&&!cast(PowExp)be) return null;
			if(!number(be.e1,x)||!number(be.e2,y)) return null;
			if(cast(AddExp)be) x+=y;
			else if(cast(SubExp)be) x-=y;
			else if(cast(NSubExp)be) x-=y;
			else if(cast(MulExp)be) x*=y;
			else if(cast(IDivExp)be){ if(x<0||y<=0) return null; x/=y; }
			else{ if(y<0||y>64) return null; x=x^^y.toLong(); }
			if(x<0||x>=(BigInt(1)<<64)) return null; // (what a width or a modulus can be, and no more)
			if(!constAs(be.type,x)) return null;
			*computed=true;
			auto r=LiteralExp.makeInteger(ℤ(text(x)));
			r.loc=be.loc;
			r.type=be.type; r.setSemCompleted();
			return r;
		}
		if(computed&&knownWidths&&(cast(CallExp)b||cast(IteExp)b)&&b.type&&isInteger(b)&&calculated(b,v)&&v>=0&&v<(BigInt(1)<<64)){
			*computed=true;
			return numberExp(v,b);
		}
		auto parts=cast(VectorExp)b?(cast(VectorExp)b).e:cast(TupleExp)b?(cast(TupleExp)b).e:null;
		return parts.length&&parts.all!(x=>constantOf(x)!is null)?b:null;
	}
	static Expression numberExp(BigInt v,Expression at){
		auto r=LiteralExp.makeInteger(ℤ(text(v)));
		r.loc=at.loc;
		r.type=at.type; r.setSemEvaluated();
		return r;
	}
	// ---- What functions of the program give for numbers that are known ----
	// `uint[log₂(n)]` for a known `n` is as good as `uint[10]`. So what a call gives is found out here if its arguments are
	// known, and it is made of integers and truth values, definitions, assignments, conditionals, loops and calls of
	// functions that are, too. What takes many steps, or fails, or needs anything else is left to the running program.
	static class Beyond: Exception{ this(){ super("slq2d: left to the program"); } }
	static struct Calculation{ BigInt[string] vars; bool returned; BigInt result; }
	int calcSteps, calcDepth;
	BigInt[string] calcDone;
	bool[string] calcNot;
	bool calculated(Expression e,ref BigInt v){
		calcSteps=0; calcDepth=0;
		try{ Calculation c; v=calc(e,c); return true; }
		catch(Beyond){ return false; }
	}
	static void beyond(){ throw new Beyond; }
	// A number as a value of the type, if that is one of integers or truth values.
	BigInt calcAs(Expression t,BigInt v){
		t=t?unclassical(t):null;
		if(!t||!(isBoolTy(t)||t==ℕt(true)||t==ℤt(true)||t==ℕt(false)||t==ℤt(false)||isFixedIntTy(t))||!constAs(t,v)) beyond();
		return v;
	}
	BigInt calc(Expression e,ref Calculation c){
		if(!e||++calcSteps>20000) beyond();
		if(auto ta=cast(TypeAnnotationExp)e) return calcAs(ta.type,calc(ta.e,c));
		if(!e.type||!isInteger(e)&&!isBoolTy(ty(e))) beyond();
		BigInt v;
		if(cast(LiteralExp)e){
			if(isBoolTy(ty(e))&&e.toString()=="true") return BigInt(1);
			if(isBoolTy(ty(e))&&e.toString()=="false") return BigInt(0);
			if(!constValue(e,v)) beyond();
			return v;
		}
		if(auto id=cast(Identifier)e){
			if(!id.meaning) beyond();
			if(auto p=id.meaning.getName in c.vars) return *p;
			auto k=constantOf(id);
			if(!k||!constValue(k,v)) beyond();
			return v;
		}
		static BigInt truth(bool b){ return BigInt(b?1:0); }
		if(auto x=cast(UMinusExp)e) return calcAs(ty(e),-calc(x.e,c));
		if(auto x=cast(UNotExp)e) return truth(calc(x.e,c)==0);
		if(auto x=cast(AndThenExp)e) return truth(calc(x.e1,c)!=0&&calc(x.e2,c)!=0);
		if(auto x=cast(OrElseExp)e) return truth(calc(x.e1,c)!=0||calc(x.e2,c)!=0);
		if(auto ie=cast(IteExp)e){
			auto b=calc(ie.cond,c)!=0?ie.then:ie.othw;
			if(!b||!b.s.length) beyond();
			foreach(x;b.s[0..$-1]){ calcRun(x,c); if(c.returned) beyond(); }
			return calc(b.s[$-1],c);
		}
		if(auto le=cast(LetExp)e){
			foreach(x;le.s.s){ calcRun(x,c); if(c.returned) beyond(); }
			return calc(le.e,c);
		}
		if(auto x=cast(ABinaryExp)e){
			if(cast(AAssignExp)e) beyond();
			auto a=calc(x.e1,c), b=calc(x.e2,c);
			if(cast(EqExp)e) return truth(a==b);
			if(cast(NeqExp)e) return truth(a!=b);
			if(cast(LtExp)e) return truth(a<b);
			if(cast(LeExp)e) return truth(a<=b);
			if(cast(GtExp)e) return truth(a>b);
			if(cast(GeExp)e) return truth(a>=b);
			if(cast(AndExp)e) return truth(a!=0&&b!=0);
			if(cast(OrExp)e) return truth(a!=0||b!=0);
			return calcAs(ty(e),calcOp(e,a,b));
		}
		if(auto ce=cast(CallExp)e) return calcCall(ce,c);
		beyond();
		assert(0);
	}
	static BigInt calcOp(Expression e,BigInt a,BigInt b){
		if(cast(AddExp)e||cast(AddAssignExp)e) return a+b;
		if(cast(SubExp)e||cast(SubAssignExp)e) return a-b;
		if(cast(MulExp)e||cast(MulAssignExp)e){ if(a.uintLength+b.uintLength>64) beyond(); return a*b; }
		if(cast(NSubExp)e||cast(NSubAssignExp)e){ if(a<b) beyond(); return a-b; }
		if(cast(IDivExp)e||cast(IDivAssignExp)e){ if(a<0||b<=0) beyond(); return a/b; }
		if(cast(ModExp)e||cast(ModAssignExp)e){ if(a<0||b<=0) beyond(); return a%b; }
		if(cast(PowExp)e||cast(PowAssignExp)e){ if(b<0||b>1024||a.uintLength>1&&b>32) beyond(); return a^^b.toLong(); }
		beyond();
		assert(0);
	}
	BigInt calcCall(CallExp ce,ref Calculation c){
		auto id=cast(Identifier)bare(ce.e);
		auto fd=id?cast(FunctionDef)id.meaning:null;
		if(!fd||ce.isSquare) beyond();
		if(auto prim=preludeBuiltin(fd)){ if(prim!="dup") beyond(); return calc(ce.arg,c); }
		if(fd.isSquare||!fd.body_||fd.isNested||inPrelude(fd)||!fd.ftype||saysCalls(fd)) beyond();
		auto args=cast(TupleExp)ce.arg&&fd.isTuple?(cast(TupleExp)ce.arg).e:[ce.arg];
		if(args.length!=fd.params.length) beyond();
		Calculation d;
		string key=format("%s",cast(void*)fd);
		foreach(i,p;fd.params){
			auto v=calcAs(p.vtype,calc(args[i],c));
			d.vars[p.getName]=v;
			key~=","~text(v);
		}
		if(auto r=key in calcDone) return *r;
		if(key in calcNot||++calcDepth>300) beyond();
		scope(exit) calcDepth--;
		scope(failure) calcNot[key]=true;
		// (Its names are its own: none of this function is known by one.)
		calcRun(fd.body_,d);
		if(!d.returned) beyond();
		auto cod=cast(FunTy)fd.ftype;
		return calcDone[key]=calcAs(cod?cod.cod:null,d.result);
	}
	void calcRun(Expression e,ref Calculation c){
		if(!e||++calcSteps>20000) beyond();
		void put(Expression to,BigInt v){
			to=bare(to);
			if(cast(WildcardExp)to) return;
			auto id=cast(Identifier)to;
			if(!id||!id.meaning) beyond();
			c.vars[id.meaning.getName]=v;
		}
		void define(Expression to,Expression from){
			auto a=cast(TupleExp)bare(to), b=cast(TupleExp)bare(from);
			if(!a){ put(to,calc(from,c)); return; }
			if(!b||a.e.length!=b.e.length) beyond();
			auto vs=b.e.map!(x=>calc(x,c)).array;
			foreach(i,x;a.e) put(x,vs[i]);
		}
		if(auto ce=cast(CompoundExp)e){ foreach(x;ce.s){ calcRun(x,c); if(c.returned) return; } return; }
		if(auto ce=cast(CommaExp)e){ calcRun(ce.e1,c); if(!c.returned) calcRun(ce.e2,c); return; }
		if(auto re=cast(ReturnExp)e){ c.result=calc(re.e,c); c.returned=true; return; }
		if(auto de=cast(DefineExp)e){ if(de.isSwap||de.witnesses.length) beyond(); define(de.e1,de.e2); return; }
		if(auto ae=cast(AssignExp)e){ if(ae.witnesses.length) beyond(); define(ae.e1,ae.e2); return; }
		if(auto ae=cast(AAssignExp)e){
			auto id=cast(Identifier)bare(ae.e1);
			if(!id||!id.type) beyond();
			auto a=calc(id,c), b=calc(ae.e2,c);
			c.vars[id.meaning.getName]=calcAs(ty(id),calcOp(e,a,b));
			return;
		}
		if(auto ie=cast(IteExp)e){ if(calc(ie.cond,c)!=0) calcRun(ie.then,c); else if(ie.othw) calcRun(ie.othw,c); return; }
		if(auto we=cast(WhileExp)e){ while(calc(we.cond,c)!=0){ calcRun(we.bdy,c); if(c.returned) return; } return; }
		if(auto re=cast(RepeatExp)e){ auto n=calc(re.num,c); for(auto i=BigInt(0);i<n;i+=1){ calcRun(re.bdy,c); if(c.returned) return; } return; }
		if(auto fe=cast(ForExp)e){
			auto r=fe.aggr.isRange();
			if(!r||!r.left||!r.right||r.step||fe.pattern) beyond();
			auto lo=calc(r.left,c), hi=calc(r.right,c);
			if(r.leftExclusive) lo+=1;
			if(r.rightExclusive) hi-=1;
			auto name=fe.loopVar?fe.loopVar.getName:null;
			for(auto i=lo;i<=hi;i+=1){ if(name.length) c.vars[name]=i; calcRun(fe.bdy,c); if(c.returned) return; }
			return;
		}
		if(auto we=cast(WithExp)e){ foreach(x;[we.trans,we.bdy,we.itrans]) if(x&&!c.returned) calcRun(x,c); return; }
		if(auto fe=cast(ForgetExp)e) return;
		if(auto ae=cast(AssertExp)e){ if(calc(ae.e,c)==0) beyond(); return; }
		beyond();
	}
	// The type with such numbers for its widths, lengths and moduli.
	Expression[void*] sizesKnown; // (of types in functions of which nothing else is known)
	Expression knownSizes(Expression t){
		if(!knownWidths||!t||!t.type||!isTypeTy(t.type)||!t.isSemEvaluated()) return t;
		Expression number(Expression n){
			bool computed;
			if(!n||cast(LiteralExp)n||!any(n,x=>cast(CallExp)x!is null)) return n;
			auto k=constantOf(n,&computed);
			return k?k:n;
		}
		if(auto ct=cast(ClassicalTy)t){ auto i=knownSizes(ct.inner); return i is ct.inner?t:i.getClassical(); }
		if(isBoolTy(t)||isFunTy(t)) return t;
		if(auto it=isFixedIntTy(t)){ auto n=number(it.bits); return n is it.bits?t:getFixedIntTy(n,it.isSigned,it.isClassical,t.loc,preludeTyScope(t)); }
		if(auto zm=isℤmodTy(t)){ auto n=number(zm.N); return n is zm.N?t:getℤmodTy(n,zm.isStar,zm.isClassical,t.loc,preludeTyScope(t)); }
		if(auto vt=cast(VectorTy)t){ auto n=number(vt.num), i=knownSizes(vt.next); return n is vt.num&&i is vt.next?t:vectorTy(i,n); }
		if(auto at=cast(ArrayTy)t){ auto i=knownSizes(at.next); return i is at.next?t:arrayTy(i); }
		if(auto ut=cast(UnionTy)t){ auto i=knownSizes(ut.cod); return i is ut.cod?t:unionTy(ut.name,ut.dom,i); }
		if(auto tt=cast(TupleTy)t){ auto ts=tt.types.map!(x=>knownSizes(x)).array; return equal!((a,b)=>a is b)(ts,tt.types)?t:tupleTy(ts); }
		return t;
	}
	// Whether a condition is about numbers that are known here (`n≠0`, for a known width `n`), and whether it holds.
	bool decided(Expression e,out bool holds){
		if(!knownWidths||!e||!e.type||isQuantum(ty(e))) return false;
		e=bare(e);
		bool number(Expression x,ref BigInt v){ bool computed; if(!x.type||!isInteger(x)) return false; auto c=constantOf(x,&computed); return c&&constValue(c,v); }
		bool a,b;
		if(auto ne=cast(UNotExp)e){ if(!decided(ne.e,a)) return false; holds=!a; return true; }
		auto be=cast(ABinaryExp)e;
		if(!be) return false;
		if(cast(AndThenExp)e||cast(AndExp)e){
			immutable x=decided(be.e1,a), y=decided(be.e2,b);
			if(x&&!a||x&&y&&!b){ holds=false; return cast(AndThenExp)e||x&&y; }
			holds=true;
			return x&&y;
		}
		if(cast(OrElseExp)e||cast(OrExp)e){
			immutable x=decided(be.e1,a), y=decided(be.e2,b);
			if(x&&a||x&&y&&b){ holds=true; return cast(OrElseExp)e||x&&y; }
			holds=false;
			return x&&y;
		}
		BigInt v,w;
		if(!(cast(EqExp)e||cast(NeqExp)e||cast(LtExp)e||cast(LeExp)e||cast(GtExp)e||cast(GeExp)e)) return false;
		if(!number(be.e1,v)||!number(be.e2,w)) return false;
		holds=cast(EqExp)e?v==w:cast(NeqExp)e?v!=w:cast(LtExp)e?v<w:cast(LeExp)e?v<=w:cast(GtExp)e?v>w:v>=w;
		return true;
	}
	// A loop that has no rounds for the numbers that are known here (`for i in 0..n` for `n=0`): its
	// body can say what makes no sense for them. What it makes of the variables before it starts stays.
	bool noRounds(Expression e){
		bool computed, holds;
		if(auto fe=cast(ForExp)e){
			auto r=fe.aggr.isRange();
			if(!r||!r.left||!r.right||r.step) return false;
			BigInt lo, hi;
			auto a=constantOf(r.left,&computed), b=constantOf(r.right,&computed);
			if(!knownWidths||!a||!b||!isInteger(r.left)||!isInteger(r.right)||!constValue(a,lo)||!constValue(b,hi)) return false;
			if(r.leftExclusive) lo+=1;
			if(r.rightExclusive) hi-=1;
			if(lo<=hi) return false;
			loopEntry(fe.bdy);
			return true;
		}
		if(auto re=cast(RepeatExp)e){
			BigInt n;
			auto c=knownWidths&&isInteger(re.num)?constantOf(re.num,&computed):null;
			if(!c||!constValue(c,n)||n>0) return false;
			loopEntry(re.bdy);
			return true;
		}
		if(auto we=cast(WhileExp)e){
			if(!decided(we.cond,holds)||holds) return false;
			loopEntry(we.bdy);
			return true;
		}
		return false;
	}
	// A template `def f[a,…](x,…)` is one function of both parameter lists
	// where every parameter is a value and nothing around it is used.
	bool mergeable(FunctionDef sfd,FunctionDef inner){
		if(sfd.capturedDecls.length) return false;
		foreach(pfd;[sfd,inner]) foreach(p;pfd.params) if(p.vtype&&(typeLike(p.vtype)||holdsFunctions(p.vtype))) return false;
		foreach(d;inner.capturedDecls) if(!sfd.params.canFind!(p=>cast(Declaration)p is d)) return false;
		return true;
	}
	Inst intern(string key,Shape s,bool merged,scope Env delegate() make){
		if(auto p=key in instTable) return *p;
		auto inst=new Inst(s,make(),merged);
		inst.name=fname(s.fd);
		localConstants(merged?templateBody(s.fd):s.fd,inst.env);
		variants[s.fd]=variants.get(s.fd,0)+1;
		return instTable[key]=inst;
	}
	// How many instances there are of a function. A function that calls itself
	// with a number that it computes has only so many for these numbers.
	int[FunctionDef] variants;
	bool[string] computedFor;
	enum mostVariants=4;
	// The widths and lengths that a function gives a name itself: `n := 16; x := 0:uint[n];`.
	void localConstants(FunctionDef fd,Env e){
		if(!knownWidths||!fd||!fd.body_) return;
		picks(fd,null);
		auto names=fd in localSizes;
		if(!names||!(*names).length) return;
		auto savedEnv=env;
		env=e;
		scope(exit) env=savedEnv;
		foreach(de;*names){
			auto id=cast(Identifier)de.e1;
			bool computed;
			auto c=constantOf(de.e2,&computed);
			BigInt v;
			if(c&&id.meaning&&constValue(c,v)){ e.constants[id.meaning]=c; e.hasTypes=true; }
		}
	}
	DefineExp[][FunctionDef] localSizes; // (see `picks`)
	// The instance of a function none of whose parameters is a type or a function.
	Inst instanceOf(FunctionDef fd){
		auto de=definingEnv(fd);
		if(!de) unsupported(fd,"function that is used outside the function it is defined in");
		auto s=shapeFor(fd,de);
		return intern(format("%s|",s.id),s,false,()=>new Env(s.env,fd));
	}
	// `dup[𝔹]`, `measure[𝔹^2]`, `vector[!ℕ]` as a value: a call of a template
	// of the prelude, whose instance is not needed where the function is
	// called right away.
	static bool preludeTemplate(CallExp ce,Target t){ return ce.isSquare&&t.fd&&!t.inst&&preludeBuiltin(t.fd)&&templateBody(t.fd); }
	Inst preludeInstance(CallExp ce,Target t){ return preludeTemplate(ce,t)?resolveTarget(ce,true).inst:null; }
	Target resolveTarget(CallExp ce,bool inside=false){
		Target t;
		auto f=unwrap(ce.e);
		if(auto sq=cast(CallExp)f) if(sq.isSquare&&!ce.isSquare){
			auto sid=cast(Identifier)unwrap(sq.e);
			auto sfd=sid?cast(FunctionDef)sid.meaning:null;
			if(sfd&&preludeBuiltin(sfd)){ t.fd=sfd; return t; }
			auto inner=sfd?templateBody(sfd):null;
			// (`def impl[m:!ℕ](n:!ℕ,x:int[m]) @[extern="primitive.…"]: uint[n];`: the primitive is what is inside.)
			if(inner&&isPrimitive(inner)){ t.fd=inner; return t; }
			// Not with arguments that come as the components of one value.
			static bool packed(FunctionDef fd,Expression arg){ return fd.isTuple&&fd.params.length!=1&&!cast(TupleExp)arg; }
			// Nor where a parameter picks a type and is given a constant: there is an instance for that.
			bool picked(FunctionDef fd,Expression arg){
				if(!fd.params.any!(p=>picks(fd,p))) return false;
				foreach(i,a;splitArgs(fd,arg)) if(picks(fd,fd.params[i])&&constantOf(a)) return true;
				return false;
			}
			if(inner&&mergeable(sfd,inner)&&!packed(sfd,sq.arg)&&!packed(inner,ce.arg)&&!picked(sfd,sq.arg)&&!picked(inner,ce.arg)){
				auto de=definingEnv(sfd);
				if(!de) return t;
				auto s=shapeFor(sfd,de);
				t.fd=sfd;
				t.inst=intern(format("%s|M",s.id),s,true,()=>new Env(new Env(s.env,sfd),inner));
				t.args=splitArgs(sfd,sq.arg)~splitArgs(inner,ce.arg);
				t.square=t.args.length-splitArgs(inner,ce.arg).length;
				t.params=sfd.params~inner.params;
				return t;
			}
		}
		auto s=shapeOf(f);
		if(!s){
			import std.process: environment;
			if(environment.get("SLQ2D_SHOW","").length) if(auto id=cast(Identifier)f){
				stderr.write("// not known: ",id," means ");
				for(auto d=id.meaning;d;d=d.splitFrom) stderr.write(typeid(d).name," `",d.getName,"` ",cast(void*)d," init ",cast(VarDecl)d&&(cast(VarDecl)d).initializer?(cast(VarDecl)d).initializer.toString():"-","; ");
				stderr.writeln();
			}
			return t;
		}
		// (One of several functions is called as each of them: see `dispatch`.)
		if(s.isSet) unsupported(ce,"call of one of several functions, here");
		t.fd=s.fd; t.fun=f;
		if(preludeBuiltin(s.fd)&&!inside||gateName(s.fd)||!s.fd.body_) return t;
		auto e=new Env(s.env,s.fd);
		string[] statics;
		VarDecl[] values;
		Wide[] wide;
		void widened(){
			foreach(w;wide){
				Shape have=null;
				if(!w.place.length){ if(auto h=w.p in t.inst.env.fns) have=*h; }
				else if(auto h=w.p in t.inst.env.parts) if(auto q=w.place in *h) have=*q;
				auto j=join(have,w.sh);
				if(j is have) continue;
				if(frozen) unsupported(ce,"function that a function turns out to be given after its uses were translated");
				if(w.place.length) t.inst.env.parts[w.p][w.place]=j; else t.inst.env.fns[w.p]=j;
				changed=true;
			}
		}
		if(s.fd.isTuple&&s.fd.params.length!=1&&!cast(TupleExp)ce.arg){
			// `f(t)` for a tuple `t`: its components are the arguments.
			foreach(i,p;s.fd.params){
				auto pt=rtIn(e,p.vtype);
				if(!pt) continue;
				if(typeLike(pt)) unsupported(ce,"types passed as the components of one value");
				long[][] places;
				if(isFunTy(pt)) places=[[]]; else fnPlaces(pt,null,places);
				foreach(pl;places){
					auto sh=shapeAt(ce.arg,cast(long)i~pl);
					if(!sh){ if(pl.length) continue; unsupported(ce,"function value whose function is not known where it is used"); }
					auto key=pl.length?placeKey(pl):null;
					if(madeBy(sh,s.fd)){ statics~=format("W%s.%s",i,key); wide~=Wide(p,sh,key); continue; }
					if(key.length) e.parts[p][key]=sh; else e.fns[p]=sh;
					statics~=format("P%s.%s=%s",i,key,sh.id);
				}
			}
			t.packed=ce.arg; t.params=s.fd.params;
			t.inst=intern(format("%s|%s",s.id,statics.join(";")),s,false,()=>e);
			widened();
			return t;
		}
		auto args=splitArgs(s.fd,ce.arg);
		static struct Size{ Parameter p; Expression value; size_t index; bool computed; }
		Size[] sizes;
		void constant(Size c){
			auto key=format("V%s=%s",c.index,c.value);
			// (Not for ever more of them.)
			if(c.computed){
				auto k=format("%s|%s",cast(void*)s.fd,key);
				if(variants.get(s.fd,0)>=mostVariants&&k !in computedFor) return;
				computedFor[k]=true;
			}
			e.constants[c.p]=c.value; e.hasTypes=true;
			statics~=key;
		}
		foreach(i,p;s.fd.params){
			auto pt=rtIn(e,p.vtype);
			if(pt&&typeLike(pt)){
				auto a=closedType(rt(args[i]),values,t.given);
				e.types[p]=a; e.hasTypes=true;
				statics~="T"~a.toString();
				continue;
			}
			if(pt&&isFunTy(pt)){
				auto sh=shapeOf(args[i]);
				if(!sh) unsupported(args[i],"function value whose function is not known where it is used");
				// A function that is given a function that it made itself
				// (`f = compose(f,g)` in a loop, a function that calls itself
				// with a function that it defines) would be another instance
				// for every function that it makes, without end. It is one
				// instance for all the functions that it is given at that
				// parameter, whose calls of the parameter find out which it is.
				if(madeBy(sh,s.fd)){
					statics~=format("W%s",i);
					wide~=Wide(p,sh);
					t.args~=args[i]; t.params~=p;
					continue;
				}
				e.fns[p]=sh;
				statics~=format("F%s",sh.id);
			}else if(pt){
				bool computed=false;
				if(picks(s.fd,p)) if(auto k=constantOf(args[i],&computed)){
					auto c=Size(p,k,i,computed);
					if(p.name.id in sizers[s.fd]) sizes~=c; else constant(c);
				}
				// Functions inside a tuple or an array that is passed: which is where.
				long[][] places;
				fnPlaces(pt,null,places);
				foreach(pl;places) if(auto sh=shapeAs(args[i],pt,pl)){
					// (One that the function made itself: see above.)
					if(madeBy(sh,s.fd)){
						statics~=format("W%s.%s",i,placeKey(pl));
						wide~=Wide(p,sh,placeKey(pl));
						continue;
					}
					if(pl.length) e.parts[p][placeKey(pl)]=sh; else e.fns[p]=sh;
					statics~=format("P%s.%s=%s",i,placeKey(pl),sh.id);
				}
			}
			t.args~=args[i]; t.params~=p;
		}
		// (An array of functions is one value for all of them, and a tuple of
		// as many as that a value for each: a length says nothing more then.)
		if(sizes.length&&!e.parts.length&&!givesFunctionsInside(rtIn(e,s.fd.ftype.cod))) foreach(c;sizes) constant(c);
		e.values=values;
		t.inst=intern(format("%s|%s",s.id,statics.join(";")),s,false,()=>e);
		widened();
		return t;
	}
	static struct Wide{ Parameter p; Shape sh; string place; }
	// Whether a result holds functions inside tuples or arrays; of a function
	// that is returned: what that is given and what it returns.
	bool givesFunctionsInside(Expression t){
		bool inside(Expression t){ if(isFunTy(t)) return false; long[][] places; fnPlaces(t,null,places); return places.length!=0; }
		while(auto pt=cast(ProductTy)t){
			auto tt=cast(TupleTy)pt.dom;
			if(tt?tt.types.any!(x=>inside(x)):inside(pt.dom)) return true;
			t=pt.cod;
		}
		return t&&inside(t);
	}
	// Whether a function, or one of several, was made by an instance of a definition.
	static bool madeBy(Shape sh,FunctionDef fd){
		foreach(m;sh.isSet?sh.alts:[sh]) for(auto x=m.env;x;x=x.parent) if(x.owner is fd) return true;
		return false;
	}
	// A type that is given to a function can say something about values of
	// the caller (`uint[n]`, `𝔹^(m+1)`): the function that is called has to
	// know them wherever it needs the width or the length. In the type as the
	// function sees it they are variables of its own, which it is handed
	// beside its arguments: `given` are their values, as the caller writes
	// them, and `values` the variables. They are numbered by where the type
	// mentions them, so that the same type from another caller is the same
	// instance.
	Expression closedType(Expression a,ref VarDecl[] values,ref Expression[] given){
		MapSX!(Id,Expression) subst;
		bool any=false;
		// Not in a type with statements of its own (`𝔹^(let { … } in n)`),
		// which the frontend analyzes again when something in it is replaced.
		bool statements=false;
		walk(a,(x){ if(cast(LetExp)x||cast(CompoundExp)x||cast(FunctionDef)x||cast(LambdaExp)x) statements=true; });
		if(statements){
			// The variables of the caller that such a type mentions, also inside the
			// functions that it defines, are given under their own names: the type
			// is computed by what is given it, as it stands.
			// (The frontend knows what the statements bind: those names are not free.)
			bool[string] seen;
			foreach(v;values) seen[v.getName]=true;
			foreach(id;a.freeIdentifiers){
				if(!id.meaning||!id.type) continue;
				auto vd=cast(VarDecl)id.meaning;
				if(!vd||!vd.scope_||cast(TopScope)vd.scope_||!vd.vtype) continue;
				if(isTypeTy(id.type)||isFunTy(id.type)||!id.type.isClassical()) continue;
				if(vd.getName in seen) continue;
				auto it=cty(ty(id),id);
				if(!it.integral()&&it.kind!=K.rat&&it.kind!=K.real_) continue;
				seen[vd.getName]=true;
				auto name=new Identifier(vd.name.id);
				name.loc=id.loc;
				auto decl=new VarDecl(name);
				decl.vtype=ty(id);
				decl.loc=id.loc;
				decl.setSemCompleted();
				values~=decl; given~=id;
			}
			return a;
		}
		foreach(id;a.freeIdentifiers){
			if(id.id in subst) continue;
			// (A name without a declaration is a variable of the caller too: the
			// frontend leaves names in the types that it computes.)
			auto vd=cast(VarDecl)id.meaning;
			if((id.meaning&&!vd)||!id.type||isTypeTy(id.type)||isFunTy(id.type)||!id.type.isClassical()) continue;
			if(vd&&vd.scope_&&cast(TopScope)vd.scope_) continue; // a constant of the program is the same everywhere
			if(!vd&&(id.name=="π"||id.name=="pi"||id.id in whichOf)) continue;
			auto it=cty(ty(id),id);
			bool integral=it.integral();
			if(!integral&&it.kind!=K.rat&&it.kind!=K.real_) continue;
			// (A length has to be a natural number for the frontend: `𝔹^n` for an `n:!ℤ` is a `𝔹[]`.)
			immutable natural=integral&&isSubtype(ty(id),ℕt(true));
			auto name=new Identifier(Id.intern(format(natural?"`given%s":"`givenz%s",values.length)));
			name.loc=id.loc;
			auto decl=new VarDecl(name);
			decl.vtype=integral?natural?ℕt(true):ℤt(true):id.type;
			decl.loc=id.loc;
			decl.setSemCompleted();
			auto use=new Identifier(name.id);
			use.loc=id.loc; use.meaning=decl; use.type=decl.vtype; use.constLookup=true;
			use.setSemCompleted();
			subst[id.id]=use;
			values~=decl; given~=id;
			any=true;
		}
		return any?a.substitute(subst):a;
	}
	// The function that undoes the function of a shape: made by the frontend,
	// once, and at home where the function itself is.
	Shape[int] reversedShapes;
	Shape[int] forwardShapes; // of a reversed shape: the shape that it undoes
	ReverseFailure[int] irreversible;
	Shape reversedShape(Shape s){
		if(s is Env.none) return s;
		if(s.isSet) unsupported(null,"one of several functions, run backwards");
		if(auto p=s.id in reversedShapes) return *p;
		if(auto p=s.id in irreversible) throw *p;
		// What the frontend says about a function that it cannot reverse, the
		// simulator says when the program gets there, and so does the program.
		string said;
		auto h=driverHandler;
		auto errors=h?h.nerrors:0;
		if(h) h.capture=&said;
		scope(exit) if(h) h.capture=null;
		FunctionDef rf;
		// The frontend looks up again what the function uses, and gives such a
		// variable another name where its own is taken by then. It is still the
		// variable of the code around it. (The simulator, which has functions
		// turned around while it runs, does not find it from there on.)
		Identifier[Declaration] names;
		void keep(Declaration d){ if(d&&d !in names) names[d]=d.rename; }
		foreach(d;s.fd.capturedDecls) keep(d);
		keep(s.fd);
		for(auto c=s.fd.scope_;c;c=c.parentScope()) if(auto fsc=cast(FunctionScope)c) keep(fsc.fd);
		scope(exit) foreach(d,name;names) d.rename=name;
		// (The frontend turns the function around as it was written: see `heldAccesses`.)
		heldAsWritten(true);
		void fails(string msg){
			heldAsWritten(false);
			if(h) h.nerrors=errors;
			throw irreversible[s.id]=new ReverseFailure(msg,said);
		}
		try rf=reverseFunction(s.fd);
		catch(Exception ex) fails(ex.msg);
		// (Some functions it cannot reverse without noticing before one of its
		// assertions does. That stops the simulator, where the program gets there.)
		catch(AssertError er) fails(format("Silq's frontend cannot turn this function around: %s(%s): %s",er.file,er.line,er.msg));
		heldAsWritten(false);
		auto rs=shapeFor(rf,s.env);
		forwardShapes[rs.id]=s;
		return reversedShapes[s.id]=rs;
	}
	// The one value of a type that has only one, as an expression.
	Expression canonical(Expression type,Location loc){
		if(!type||!ast.type.isUnit(type)) return null;
		Expression[] es;
		if(auto tt=cast(TupleTy)type){
			foreach(t;tt.types){ auto x=canonical(t,loc); if(!x) return null; es~=x; }
		}else if(auto vt=cast(VectorTy)type){
			auto num=vt.num.asIntegerConstant();
			if(!num) return null;
			foreach(i;0..to!size_t(num.get())){ auto x=canonical(vt.next,loc); if(!x) return null; es~=x; }
		}else if(auto at=cast(ArrayTy)type){
			if(!isEmpty(at.next)) return null;
		}else return null;
		auto r=new TupleExp(es);
		r.type=type; r.loc=loc;
		return r;
	}
	static Expression tupleOf(Expression[] es,Location loc){
		auto r=new TupleExp(es);
		r.type=tupleTy(es.map!(x=>x.type).array); r.loc=loc;
		return r;
	}
	static DefineExp defined(Expression lhs,Expression rhs,Location loc){
		auto r=new DefineExp(lhs,rhs);
		r.type=unit; r.loc=loc;
		return r;
	}
	// `f(args) := value`, as statements that the rest of the translation
	// knows: null if `e` is not such a definition. The steps are those of the
	// simulator (`assignTo` for a call, in qsim.d), which takes them when the
	// definition runs, with the function that `f` is then; here that function
	// is known from the instance that is being translated.
	Expression[][string] reverseMemo;
	Expression[] loweredReverse(Expression e){
		auto de=cast(DefineExp)e;
		if(!de) return null;
		auto pat=de.e1;
		while(auto ta=cast(TypeAnnotationExp)pat) pat=ta.e;
		auto ce=cast(CallExp)pat;
		if(!ce) return null;
		auto key=format("%s|%s",cast(void*)env,cast(void*)e);
		if(auto p=key in reverseMemo) return *p;
		// A gate is undone where it is, by the gate that undoes it.
		if(auto s=shapeOf(unwrap(ce.e))) if(!s.isSet&&gateName(s.fd)) return reverseMemo[key]=null;
		Expression[] r;
		if(pat !is de.e1&&de.e2.type&&ce.type&&narrows(ty(de.e2),ty(ce))){
			// A qubit where the function gives something classical: it has to be the same in every basis state.
			auto value=de.e2;
			if(!cast(Identifier)bare(value)){
				auto name=new Identifier(Id.intern(format("`back%s",reverseMemo.length)));
				name.loc=value.loc;
				auto decl=new VarDecl(name);
				decl.vtype=value.type; decl.loc=value.loc;
				decl.setSemCompleted();
				Identifier use(){
					auto x=new Identifier(name.id);
					x.loc=value.loc; x.meaning=decl; x.type=decl.vtype; x.constLookup=false;
					x.setSemCompleted();
					return x;
				}
				r~=defined(use(),value,de.loc);
				value=use();
			}
			Expression.CopyArgs same={preserveSemantic:true};
			auto look=cast(Identifier)bare(value.copy(same));
			look.constLookup=true;
			auto check=new SameExp(look,ty(ce));
			check.type=unit; check.loc=de.loc;
			r~=check;
			de=defined(de.e1,value,de.loc);
		}
		try r~=lowerReverse(de,ce);
		catch(ReverseFailure f){ auto fe=new FailExp(f.msg,f.said); fe.loc=de.loc; fe.type=unit; r~=fe; }
		{ import std.process: environment; if(environment.get("SLQ2D_SHOW","").length) stderr.writeln("// ",e," becomes ",r); }
		return reverseMemo[key]=r;
	}
	// Whether something is quantum in a value of the type `have` that is classical in the type `want`.
	static bool narrows(Expression have,Expression want){
		if(!isQuantum(have)) return false;
		if(!isQuantum(want)) return !oneValue(want);
		auto h=cast(TupleTy)have, w=cast(TupleTy)want;
		static Expression part(Expression t,size_t i){
			if(auto tt=cast(TupleTy)t) return i<tt.length?tt.types[i]:null;
			if(auto vt=cast(VectorTy)t) return vt.next;
			if(auto at=cast(ArrayTy)t) return at.next;
			return null;
		}
		foreach(i;0..h?h.length:w?w.length:1){
			auto a=part(have,i), b=part(want,i);
			if(a&&b&&narrows(a,b)) return true;
		}
		return false;
	}
	static class ReverseFailure: Exception{
		string said;
		this(string msg,string said=null){ super(msg); this.said=said; }
	}
	Expression[] lowerReverse(DefineExp de,CallExp ce){
		static void fail(string msg="reversed function call not yet supported"){ throw new ReverseFailure(msg); }
		auto loc=de.loc;
		Expression rhs=de.e2;
		if(de.e1 !is ce){
			// The value is converted to the type of what the call would give.
			auto ta=new TypeAnnotationExp(rhs,ce.type,TypeAnnotationType.coercion);
			ta.type=ce.type; ta.loc=rhs.loc;
			rhs=ta;
		}
		switch(isBuiltInCall(ce)){
			// `__qabort(τ) := v`: no basis state gets here, or the program fails; the value is forgotten.
			// `__dummy(τ) := v`: the value is forgotten as whatever it is.
			case BuiltIn.qabort,BuiltIn.dummy:{
				auto fe=new ForgetExp(rhs,null);
				fe.type=unit; fe.loc=loc;
				if(isBuiltInCall(ce)!=BuiltIn.qabort) return [cast(Expression)fe];
				// (What fails is the statement.)
				Expression.CopyArgs same={preserveSemantic:true};
				auto abort=ce.copy(same);
				abort.loc=loc;
				return [cast(Expression)abort,fe];
			}
			default: break;
		}
		auto f=ce.e;
		auto oft=cast(ProductTy)f.type;
		if(!oft) fail();
		if(oft.annotation>=Annotation.qfree&&oft.nargs&&oft.isConstForReverse.all){
			// Nothing is undone: the value is what the call gives, and is forgotten as that.
			auto fe=new ForgetExp(rhs,ce);
			fe.type=unit; fe.loc=loc;
			byComponent[cast(void*)fe]=true;
			return [fe];
		}
		auto s=shapeOf(unwrap(f));
		if(!s){
			import std.process: environment;
			if(environment.get("SLQ2D_SHOW","").length) if(auto id=cast(Identifier)unwrap(f)){
				stderr.write("// not known: ",id," means ");
				for(auto d=id.meaning;d;d=d.splitFrom) stderr.write(typeid(d).name," `",d.getName,"` scope ",d.scope_?typeid(d.scope_).name:"none"," fn ",d.scope_&&d.scope_.getFunction()?d.scope_.getFunction().toString()[0..20]:"-","; ");
				stderr.writeln(" env owners: ",{ string[] r; for(auto x=env;x;x=x.parent) r~=x.owner?(x.owner.name?x.owner.name.name:"λ"):"root"; return r; }());
			}
			unsupported(ce,"function value whose function is not known where it is used");
		}
		if(s.isSet){
			// One of several functions, run backwards: the function that it
			// is, run backwards. As for a call (see `dispatch`), a statement
			// for each function, picked by what is classical; each defines
			// what the call was given.
			if(s is Env.none){
				// (No function at all: computing what gives it fails before that.)
				auto fe=new FailExp("reversed function call not yet supported");
				fe.type=unit; fe.loc=loc;
				auto held=new HoldExp(f,fe);
				held.type=unit; held.loc=loc;
				return [held];
			}
			Expression.CopyArgs cargs={preserveSemantic:true};
			Expression fun=f;
			HoldExp hold=null;
			if(!cast(Identifier)bare(fun)){
				auto h=new HeldExp;
				h.type=f.type; h.loc=f.loc; h.constLookup=true;
				h.setSemCompleted();
				hold=new HoldExp(f,null);
				hold.type=unit; hold.loc=loc;
				h.owner=hold;
				fun=h;
			}
			Expression chain=null;
			foreach_reverse(k;0..s.alts.length){
				immutable last=k+1==s.alts.length;
				auto alt=new AltExp(last?fun:fun.copy(cargs),k);
				alt.type=f.type; alt.loc=f.loc; alt.constLookup=f.constLookup;
				alt.setSemCompleted();
				auto call=new CallExp(alt,last?ce.arg:ce.arg.copy(cargs),ce.isSquare,ce.isClassical_);
				call.type=ce.type; call.loc=ce.loc; call.constLookup=ce.constLookup; call.byRef=ce.byRef; call.implicitDup=ce.implicitDup;
				call.checkReverse=ce.checkReverse; call.argumentsFirst=ce.argumentsFirst;
				auto def=defined(call,last?rhs:rhs.copy(cargs),loc);
				if(last){ chain=def; continue; }
				auto tag=new TagExp(fun.copy(cargs),k);
				tag.type=Bool(true); tag.loc=loc; tag.constLookup=true;
				tag.setSemCompleted();
				auto then=new CompoundExp([def]), othw=new CompoundExp([chain]);
				then.type=unit; then.loc=loc;
				othw.type=unit; othw.loc=loc;
				auto ite=new IteExp(tag,then,othw);
				ite.type=unit; ite.loc=loc;
				chain=ite;
			}
			if(hold){ hold.body=chain; chain=hold; }
			return [chain];
		}
		auto fd=s.fd,ft=fd.ftype;
		if(!fd.scope_||!ft||ft.captureAnnotation>CaptureAnnotation.const_||ft.annotation<Annotation.mfree) fail();
		auto rs=reversedShape(s);
		auto rf=rs.fd,rft=rf.ftype;
		auto r=reverseCallRewriter(ft,ce.loc);
		auto fc=ft.isConstForReverse.array;
		// An argument that the function leaves alone though its type here does
		// not say so can only be of a type with one value: it is defined as
		// that value, before the call, which reads it, and after.
		Expression[] units;
		void unitArg(Expression arg,Expression type){
			auto val=canonical(rtIn(s.env,type),arg.loc);
			// (Or as the type is known here: `𝟙^3` for the `𝟙^n` of a function that was given 3.)
			if(!val&&arg.type) val=canonical(ty(arg),arg.loc);
			// (The simulator makes the value of any such type: this is not its failure.)
			if(!val) unsupported(ce,"reversed call with an argument of a type with one value whose size is computed");
			units~=defined(arg,val,loc);
		}
		Expression constArg;
		if(oft.nargs&&oft.isConstForReverse.all) constArg=ce.arg;
		else if(!oft.isConstForReverse.any&&!fc.any){
			if(!(rf.params.length==1&&rft.isConst==[false]&&!rft.isTuple)) fail();
		}else if(!ft.isTuple){
			if(!fc[0]) fail();
			unitArg(ce.arg,ft.dom);
			constArg=ce.arg;
		}else{
			if(!oft.dom.isTupleTy) fail();
			auto oc=oft.setTuple(true).isConstForReverse.array;
			auto tpl=cast(TupleExp)ce.arg;
			if(!tpl||tpl.e.length!=oc.length||tpl.e.length!=fc.length) fail();
			Expression[] cargs;
			foreach(i,arg;tpl.e) if(fc[i]){
				if(!oc[i]) unitArg(arg,ft.argTy(i));
				cargs~=arg;
				if(!r.constTuple) break;
			}
			if(r.constTuple) constArg=tupleOf(cargs,ce.arg.loc);
			else{
				if(fc.count(true)!=1) fail();
				constArg=cargs[0];
			}
		}
		// What the reversed function is given.
		Expression arg;
		Expression[] dropped;
		if(rft.nargs&&rft.isConst.all){
			// Only what the function leaves alone: the value has to be `()`.
			if(!isUnit(ty(rhs))) fail("bad right-hand side for reversed call");
			// (A variable or `()`: there is nothing to evaluate. Anything else is computed first, for what it does.)
			if(!cast(TupleExp)bare(rhs)&&!cast(Identifier)bare(rhs)){
				auto none=tupleOf([],rhs.loc);
				if(!none.type) none.type=unit;
				dropped~=defined(none,rhs,loc);
			}
			arg=constArg;
		}else if(!rft.isConst.any) arg=rhs;
		else if(rf.params.length==2){
			if(rft.isConst[0]==rft.isConst[1]||!constArg) fail("reversed call not yet supported");
			arg=tupleOf(rft.isConst[1]?[rhs,constArg]:[constArg,rhs],loc);
		}else fail("reversed call not yet supported");
		if(!arg) fail();
		// What it gives back: the arguments that the function consumes.
		Expression moved;
		bool nothing=false;
		if(!fc.any) moved=ce.arg;
		else if(ft.nargs&&fc.all) nothing=true;
		else{
			auto tpl=cast(TupleExp)ce.arg;
			if(!tpl||tpl.e.length!=fc.length) fail();
			Expression[] ms;
			foreach(i,a;tpl.e) if(!fc[i]) ms~=a;
			if(r.movedTuple) moved=tupleOf(ms,ce.arg.loc);
			else{
				if(ms.length!=1) fail("wrong number of moved arguments to reversed call");
				moved=ms[0];
			}
		}
		auto rev=new ReversedExp(f);
		rev.type=rft; rev.loc=f.loc;
		auto call=new CallExp(rev,arg,false,false);
		call.loc=ce.loc;
		call.type=nothing?unit:moved.type;
		if(!call.type) unsupported(ce,"reversed call whose arguments the frontend left without a type");
		return units~dropped~[nothing?call:defined(moved,call,loc)]~units;
	}
	// The result type of an instance as its body sees it.
	Expression codOf(Inst inst){
		auto fd=inst.merged?templateBody(inst.fd):inst.fd;
		return rtIn(inst.env,fd.ftype.cod);
	}
	CTy ctyIn(Env e,Expression t,Expression at){
		auto saved=env; env=e;
		scope(exit) env=saved;
		return cty(t,at);
	}
	// The representation of what an instance returns.
	CTy retCTy(Inst inst,Expression at){
		auto cod=codOf(inst);
		if(isFunTy(cod)){
			auto rs=retShape(inst);
			if(!rs) unsupported(at,"function result whose function is not known where it is used");
			return fnTy(rs);
		}
		// (The functions inside a tuple or an array that it returns: see `scan`.)
		auto saved=shapeSource;
		shapeSource=(long[] place)=>retShapeAt(inst,place);
		scope(exit) shapeSource=saved;
		return ctyIn(inst.env,cod,at);
	}
	// The representation of a parameter of an instance; `skip` if nothing is
	// passed for it (a unit, a type, a function that captured nothing).
	CTy paramCTy(Inst inst,Parameter p,Expression at,out bool skip){
		auto pt=rtIn(inst.env,p.vtype);
		if(isUnit(pt)||typeLike(pt)){ skip=true; return CTy.init; }
		if(isFunTy(pt)){
			auto sh=heldIn(inst.env,p,null);
			if(!sh) unsupported(at,"parameter that is a function, in a function that is not called with a known one");
			skip=!carries(sh);
			return fnTy(sh);
		}
		// (The functions inside a tuple or an array that it is given: see `resolveTarget`.)
		auto saved=shapeSource;
		shapeSource=(long[] place)=>heldIn(inst.env,p,place);
		scope(exit) shapeSource=saved;
		return ctyIn(inst.env,pt,at);
	}
	Shape retShape(Inst inst){
		explore(inst);
		// (A function that never returns gives no function at all.)
		if(!inst.ret&&inst.fd.body_&&!returns(inst.fd)) return Env.none;
		return inst.ret is Env.top?null:inst.ret;
	}
	bool[FunctionDef] returnsMemo;
	// Whether there is a `return` in the body of a function.
	bool returns(FunctionDef fd){
		if(auto p=fd in returnsMemo) return *p;
		bool found=false;
		void look(Expression x){
			if(!x||found||cast(FunctionDef)x||cast(LambdaExp)x) return;
			if(cast(ReturnExp)x){ found=true; return; }
			if(auto we=cast(WithExp)x){ look(we.trans); look(we.bdy); look(we.itrans); return; }
			foreach(y;x.components) look(y);
		}
		look(fd.body_);
		return returnsMemo[fd]=found;
	}
	// What a closure carries at run time: the variables that its function
	// uses from around it, as they were when it was made. A captured type is
	// part of the shape, and so is which function a captured function is.
	static struct Field{ Declaration d; CTy t; bool q; } // q: a quantum variable, or a function of a type that can hold one (see `quantumField`)
	Field[][int] fieldTable;
	bool[int] fieldBusy;
	Shape[] fieldStack; // those that are being looked at, the innermost last
	bool quantumField(Field f){ return f.q&&(f.t.kind!=K.fn||fnQ(f.t)); }
	bool[int] boxed; // sets whose functions are kept apart from the value, see `fieldsOf`
	// One of the functions of a value that is one of several, as it is read.
	string altOf(Shape set,string v,size_t k){
		fieldsOf(set);
		return set.id in boxed?format("(*(%s).c%s)",v,k):format("(%s).c%s",v,k);
	}
	Field[] fieldsOf(Shape s){
		if(auto p=s.id in fieldTable) return *p;
		if(s.isSet){
			// One of several functions: which, and what each of them holds.
			// One of them can hold a value that is one of these functions
			// itself (`f = λ(x)⇒f(x)⊕c` in a loop: a function that holds
			// the function that the variable was before): then what the
			// functions hold is kept apart from the value, not inside it.
			if(s.id in fieldBusy){ boxed[s.id]=true; return []; }
			fieldBusy[s.id]=true;
			fieldStack~=s;
			scope(exit){ fieldStack.length-=1; fieldStack.assumeSafeAppend(); }
			foreach(a;s.alts){
				if(a.id in fieldBusy){ boxed[s.id]=true; continue; }
				fieldsOf(a);
			}
			immutable box=(s.id in boxed)!is null;
			auto decl=format("struct C%s { int tag;",s.id);
			foreach(i,a;s.alts) decl~=format(" C%s%s c%s;",a.id,box?"*":"",i);
			foreach(i,a;s.alts){
				if(box) decl~=format(" static C%s of%s(C%s v){ C%s r; r.tag=%s; r.c%s=new C%s; *r.c%s=v; return r; }",s.id,i,a.id,s.id,i,i,a.id,i);
				else decl~=format(" static C%s of%s(C%s v){ C%s r; r.tag=%s; r.c%s=v; return r; }",s.id,i,a.id,s.id,i,i);
			}
			structDecls~=decl~" }";
			fieldBusy.remove(s.id);
			return fieldTable[s.id]=[];
		}
		if(s.id in fieldBusy) unsupported(s.fd,"functions that hold one another");
		fieldBusy[s.id]=true;
		fieldStack~=s;
		scope(exit){ fieldStack.length-=1; fieldStack.assumeSafeAppend(); }
		Field[] fields;
		// A function that this one holds, and that holds one of several
		// functions of which this one is one (`f = λ(x)⇒f(x)⊕c; f =
		// λ(x)⇒f(x)⊕1;` in a loop): it holds something, and the value that is
		// one of several is where the values end that hold one another.
		bool around(Shape inner){
			if(inner.isSet||inner.id !in fieldBusy) return false;
			auto k=fieldStack.countUntil!(x=>x is inner);
			return k>=0&&fieldStack[k..$].any!(x=>x.isSet);
		}
		bool held(Shape inner){ return around(inner)||carries(inner); }
		CTy holding(Shape inner){ if(!around(inner)) return fnTy(inner); auto r=CTy(K.fn); r.fn=inner.id; return r; }
		auto saved=env; env=s.env;
		scope(exit) env=saved;
		// A function run backwards holds what the function holds, under the
		// same names (also what only its types mention), and the function
		// itself if it calls it.
		auto forward=s.id in forwardShapes;
		if(forward) fields=fieldsOf(*forward).dup;
		// What the types of the functions around say about values of their callers.
		else for(auto x=s.env;x;x=x.parent) foreach(v;x.values) fields~=Field(v,cty(v.vtype,s.fd));
		bool self=false;
		foreach(d;contextDecls(s.fd)){
			if(forward){
				if(d is forward.fd){ self=true; continue; }
				if(fields.canFind!(f=>f.d is d||f.d.getName==d.getName)) continue;
				// A variable of which the function holds components: the function turned around
				// holds the variable, as the frontend turns it around. It is put together from
				// the components where the function starts (see `emitFunction`).
				if(forward.fd.componentCaptures.any!(c=>c.aggregate&&c.aggregate.getName==d.getName)){
					if(!rebuiltOf.get(s.id,null).canFind!(x=>x is d)) rebuiltOf[s.id]~=d;
					continue;
				}
			}
			if(auto g=cast(FunctionDef)d){
				auto de=definingEnv(g);
				if(!de) unsupported(s.fd,"function that is used outside the function it is defined in");
				auto inner=shapeFor(g,de);
				if(held(inner)) fields~=Field(d,holding(inner),g.ftype&&isQuantum(g.ftype));
				continue;
			}
			auto type=rt(typeForDecl(d));
			if(type is null) unsupported(s.fd,"captured variable `"~d.getName~"` without a type");
			if(typeLike(type)) continue;
			if(isFunTy(type)){
				auto inner=heldAt(d,null);
				if(!inner) unsupported(s.fd,"captured function `"~d.getName~"` that is not known where it is used");
				if(held(inner)) fields~=Field(d,holding(inner),isQuantum(type));
				continue;
			}
			// (The functions inside a tuple or an array that is captured are those of the variable.)
			auto savedSource=shapeSource;
			shapeSource=(long[] place)=>heldAt(d,place);
			scope(exit) shapeSource=savedSource;
			fields~=Field(d,cty(type,s.fd),isQuantum(type));
		}
		if(forward){
			if(fields.length!=fieldsOf(*forward).length) unsupported(s.fd,"reversed function that holds what the function itself does not");
			if(self&&fields.length) fields~=Field(forward.fd,fnTy(*forward),true);
		}
		auto decl=format("struct C%s {",s.id);
		foreach(i,f;fields) decl~=format(" %s f%s;",f.t.cname(),i);
		structDecls~=decl~" }";
		fieldBusy.remove(s.id);
		return fieldTable[s.id]=fields;
	}
	bool hasCtx(Inst inst){ return !inst.merged&&fieldsOf(inst.shape).length!=0; }
	// Whether the body of a function consumes what it holds of a variable (else it holds a copy).
	static bool consumedCapture(Shape s,Declaration d){ return s.fd&&d in s.fd.captures&&s.fd.isConsumedCapture(d); }
	bool holdsQuantum(Shape s){
		// (Functions can hold one another.)
		bool[int] seen;
		bool look(Shape s){
			if(s.id in seen) return false;
			seen[s.id]=true;
			if(s.isSet){ fieldsOf(s); return s.alts.any!(a=>look(a)); }
			return fieldsOf(s).any!(f=>f.q&&(f.t.kind!=K.fn||look(shapeList[f.t.fn])));
		}
		return look(s);
	}
	// A closure of a shape, made here: its captures as they are now. (`lending`:
	// it is gone before any of them changes, so it needs no copies: the body
	// treats what it holds as something that belongs to somebody else.)
	// (`of`: the function, one that is defined here, which can hold what does
	// not change as it is: see `findReadOnly`.)
	string closureValue(Shape s,Expression at,bool lending=false,string of=null){
		string[] vals;
		immutable plain=!branch&&kernel is null&&of.length&&unchanging.length;
		// (What is lent to this function is constant in D.)
		string borrowed(string v,CTy t){ return t.kind==K.array&&!v.startsWith("cast(")?format("cast(%s)(%s)",t.cname(),v):v; }
		foreach(f;fieldsOf(s)){
			if(auto g=cast(FunctionDef)f.d){
				auto v=fnValue(g,shapeList[f.t.fn],false,at,lending);
				if(g.getName in holdsThese){ if(plain) holdsThese[of]=true; else if(!lending) v="slqDup("~v~")"; }
				vals~=v;
				continue;
			}
			auto q=f.t.kind==K.fn?quantumField(f):isQuantum(rt(typeForDecl(f.d)));
			// (In a function that works on a superposition a function that
			// holds a quantum variable is made row by row, like a tuple.)
			if(branch&&q&&kernel is null) unsupported(at,"function that holds a quantum variable, made outside a per-row statement");
			string v;
			auto cc=cast(ComponentCaptureDecl)f.d;
			if(cc&&!(env&&env.owner&&env.owner.componentCaptures.canFind!(x=>x is cc))){
				// A component of a variable of this function: it is read
				// where the variable is, without being taken out of it.
				keptReads++;
				scope(exit) keptReads--;
				auto saved=makingClosure;
				makingClosure=true;
				scope(exit) makingClosure=saved;
				v=exprAs(cc.access,f.t);
				if(stored(f.t)&&!v.startsWith("slqDup(")) v=lending?borrowed(v,f.t):"slqDup("~v~")";
				vals~=v;
				continue;
			}
			// A variable some components of which the blocks around have taken out: the function
			// holds a copy with zeros there, as in the simulator, which shows when it is printed.
			Expression[] holes;
			if(!cc&&f.t.kind!=K.fn&&!q&&kernel is null&&!consumedCapture(s,f.d)) foreach(c;takenOut){
				auto rid=rootOf(c);
				if(rid&&rid.meaning&&rid.meaning.getName==f.d.getName&&rid.type&&cty(ty(rid),rid).key()==f.t.key()&&!isQuantum(ty(c))) holes~=c;
			}
			if(!cc&&f.t.kind!=K.fn) if(auto m=f.d.getName in madeAs){
				CTy mt;
				bool ok=true;
				try mt=cty(*m,at); catch(Exception){ ok=false; }
				if(ok&&mt.key()!=f.t.key()&&sameShape(*m,rt(typeForDecl(f.d)))) printAs[format("%s.%s",s.id,f.d.getName)]=*m;
			}
			if(holes.length){
				string[] was;
				keptReads++;
				foreach(c;holes){
					auto ct=cty(ty(c),c);
					auto w=freshLocal(ct);
					line(w~" = "~expr(c)~";");
					was~=w;
				}
				keptReads--;
				foreach(c;holes){ auto ct=cty(ty(c),c); assign(c,holeValue(c,at),ct,false); }
				auto copy=freshLocal(f.t);
				line(copy~" = slqDup("~readLocal(f.d.getName,f.t,q)~");");
				foreach_reverse(k,c;holes) assign(c,was[k],cty(ty(c),c),false);
				vals~=copy;
				continue;
			}
			v=readLocal(f.d.getName,f.t,q);
			// What the function captures without using it up is a copy, and
			// so is what each row captures of what is there once.
			if(!(branch&&q)&&stored(f.t)&&(kernel!is null||!consumedCapture(s,f.d))){
				immutable keeps=consumedCapture(s,f.d), same=plain&&!keeps&&(f.d.getName in unchanging)!is null;
				if(same) holdsThese[of]=true;
				v=lending&&!keeps||same?borrowed(v,f.t):"slqDup("~v~")";
			}
			vals~=v;
		}
		return format("C%s(%s)",s.id,vals.join(","));
	}
	// The closure of a nested function where it is named: the one made at its
	// definition, or, for a function that names itself, one from the variables
	// as they are now.
	string fnValue(FunctionDef fd,Shape s,bool lazyCapture,Expression at,bool lending=false){
		auto t=fnTy(s);
		if(!fieldsOf(s).length) return format("C%s()",s.id);
		auto key=slotKey(fd.getName,t);
		if(!lazyCapture&&(key in locals||key in enclosing||(branch&&fnQ(t)&&treeKey(fd.getName,t) in treeDefined))) return local(fd.getName,t,false,fd.ftype&&isQuantum(fd.ftype));
		return closureValue(s,at,lending);
	}
	string[] structDecls;
	bool[string] structSeen;
	string[] bodies;
	bool[Inst] done;
	Inst[] pending;
	Expression[string] globalInit; // top-level table name -> initializer
	string[string] globalDone; // -> how it is read
	string[] globalDecls;

	static string intLiteral(BigInt v,CTy el){
		// Stored as the element's bit pattern in a long.
		if(v>BigInt(long.max)) return "cast(long)"~text(v)~"UL";
		if(v==BigInt(long.min)) return "long.min";
		return text(v)~"L";
	}
	static string bigLiteral(BigInt v){
		if(v>=-(BigInt(1)<<62)&&v<(BigInt(1)<<62)) return "Z("~text(v)~"L)";
		return bigLiteralHead~text(v)~bigLiteralTail;
	}
	enum bigLiteralHead="slqLiteral!\"", bigLiteralTail="\"()";
	// Whether code is a literal that does not fit in a word of `Z`, and which.
	static bool isBigLiteral(string code,out BigInt v){
		if(!code.startsWith(bigLiteralHead)||!code.endsWith(bigLiteralTail)) return false;
		auto digits=code[bigLiteralHead.length..$-bigLiteralTail.length];
		if(!digits.length||digits.canFind('"')) return false;
		v=BigInt(digits);
		return true;
	}
	// An integer constant as a value of a numeric type.
	string literal(BigInt v,CTy t,Expression at){
		final switch(t.kind){
			case K.scalar:
				if(v>=(BigInt(1)<<64)||v<-(BigInt(1)<<63)) return wrap(t,intLiteral(low64(v),t));
				return intLiteral(v,t);
			case K.bits: return wrap(t,intLiteral(low64(v),t));
			case K.big: return bigLiteral(v);
			case K.wide: return norm(t,bigLiteral(v),at);
			case K.rat: return "Q("~bigLiteral(v)~")";
			case K.real_: return "slqFloat(Q("~bigLiteral(v)~"))";
			case K.cplx: return "slqComplex(X(R(Q("~bigLiteral(v)~"))))";
			case K.mod: return coerce(bigLiteral(v),CTy(K.big),t,at);
			case K.array,K.tuple,K.fn,K.sum: break;
		}
		unsupported(at,"literal of this type");
		assert(0);
	}
	// The low 64 bits of an integer, as a value in [0, 2^64).
	static BigInt low64(BigInt v){
		auto m=BigInt(1)<<64;
		auto r=v%m;
		return r<0?r+m:r;
	}
	bool constValue(Expression e,ref BigInt v){
		// (A parameter that the function is emitted for a constant of, and how many types it was given: see `picks`.)
		if(auto id=cast(Identifier)e){
			for(auto x=env;x;x=x.parent) if(x.constants.length) for(auto d=id.meaning;d;d=d.splitFrom) if(auto c=d in x.constants) return constValue(*c,v);
			return false;
		}
		if(auto fe=cast(FieldExp)e){
			if(fe.f.name!="length"||!fe.e.type||!typeLike(fe.e.type)) return false;
			auto given=rt(fe.e);
			while(auto ta=cast(TypeAnnotationExp)given) given=ta.e;
			if(auto ve=cast(VectorExp)given){ v=ve.e.length; return true; }
			if(auto te=cast(TupleExp)given){ v=te.e.length; return true; }
			return false;
		}
		if(auto ta=cast(TypeAnnotationExp)e) return constValue(ta.e,v)&&(!ta.type||constAs(ta.type,v));
		if(auto le=cast(LiteralExp)e){ auto c=le.asIntegerConstant(); if(!c) return false; v=BigInt(text(c.get())); return true; }
		if(auto um=cast(UMinusExp)e){ if(!constValue(um.e,v)) return false; v=-v; return true; }
		return false;
	}
	// The same of what stands in a type, which can be what a function gives for numbers that are known (`uint[log₂(n)]`).
	bool sizeValue(Expression e,ref BigInt v){
		if(constValue(e,v)) return true;
		if(!knownWidths||!e||cast(LiteralExp)e||cast(Identifier)e||!e.type||!isInteger(e)) return false;
		auto has=cast(void*)e in sizeCalls;
		if(!has){ sizeCalls[cast(void*)e]=any(e,x=>cast(CallExp)x!is null); has=cast(void*)e in sizeCalls; }
		return *has&&calculated(e,v)&&v>=0;
	}
	bool[void*] sizeCalls; // (whether there is a call in it)
	// What a constant is as a value of the type that is written after it: 300
	// is 44 as a `!uint[8]`. False if it does not say, or if that fails.
	bool constAs(Expression t,ref BigInt v){
		t=rt(t);
		while(auto ct=cast(ClassicalTy)t) t=ct.inner;
		if(t==ℤt(true)||t==ℤt(false)||t==ℚt(true)||t==ℚt(false)||t==ℝ(true)||t==ℝ(false)||t==ℂ(true)||t==ℂ(false)) return true;
		if(t==ℕt(true)||t==ℕt(false)) return v>=0;
		if(isBoolTy(t)){ v=BigInt(v!=0?1:0); return true; }
		if(auto it=isFixedIntTy(t)){
			BigInt n;
			if(!sizeValue(it.bits,n)||n<0||n>(1<<16)) return false;
			auto m=BigInt(1)<<n.toInt();
			v=v%m;
			if(v<0) v+=m;
			if(it.isSigned&&n>0&&v>=(m>>1)) v-=m;
			return true;
		}
		return false;
	}
	// An entry of a table of integers as code, from the digits that the program
	// has: tables can have millions, and to ask the frontend for the number
	// makes big integers, one of which the literal keeps. Null if that is not
	// how it is written, or if it does not fit.
	static bool putDigits(R)(ref R r,Expression e,CTy el){
		string digits; bool negative;
		if(!digitsOf(e,digits,negative)) return false;
		static bool below(string a,string b){ return a.length<b.length||a.length==b.length&&a<b; }
		if(!el.word()){
			if(!below(digits,"4611686018427387904")) return false;
			r.put(negative?"Z(-":"Z("); r.put(digits); r.put("L)");
		}else if(below(digits,"9223372036854775808")){
			if(negative) r.put("-");
			r.put(digits); r.put("L");
		}else{
			if(negative||!below(digits,"18446744073709551616")) return false;
			r.put("cast(long)"); r.put(digits); r.put("UL");
		}
		return true;
	}
	enum longTable=256;
	static size_t entries(Expression e){ auto ve=cast(VectorExp)e; return ve?ve.e.length:0; }
	// The same as the bits of a word.
	static bool wordOf(Expression e,out ulong bits){
		string digits; bool negative;
		if(!digitsOf(e,digits,negative)) return false;
		foreach(c;digits){
			import core.checkedint : addu, mulu;
			bool over;
			bits=addu(mulu(bits,10UL,over),cast(ulong)(c-'0'),over);
			if(over) return false;
		}
		if(negative){ if(bits>1UL<<63) return false; bits=-bits; }
		return true;
	}
	// (Not of one with a type of its own, which can make another number of it: see `constAs`.)
	static bool digitsOf(Expression e,out string digits,out bool negative){
		if(auto um=cast(UMinusExp)e){ negative=true; e=um.e; }
		auto le=cast(LiteralExp)e;
		if(!le||le.lit.type!=Tok!"0") return false;
		digits=le.lit.str;
		if(!digits.length||digits.length>20||digits.length>1&&digits[0]=='0') return false;
		foreach(c;digits) if(c<'0'||c>'9') return false;
		if(digits=="0") negative=false;
		return true;
	}
	// A top-level variable stands for its value. A table of numbers is a
	// table of the program; anything else is computed where the variable is
	// used, as in the simulator, from the value that the frontend has for it.
	bool[string] globalBusy;
	string global(string name,CTy t,Expression at){
		auto sym="g_"~mangle(name);
		if(auto done=name in globalDone) return *done;
		if(auto pinit=name in globalInit) if(t.kind==K.array&&(t.elems[0].word()||t.elems[0].kind==K.big)){
			Expression init=*pinit;
			while(auto ta=cast(TypeAnnotationExp)init) init=ta.e;
			auto el=t.elems[0];
			bool table=false;
			if(auto ve=cast(VectorExp)init){
				table=true;
				foreach(x;ve.e){
					static struct None{ void put(string){} }
					None none;
					if(putDigits(none,x,el)) continue;
					BigInt v;
					if(!constValue(x,v)||(!el.word()&&(v<-(BigInt(1)<<62)||v>=(BigInt(1)<<62)))){ table=false; break; }
				}
			}
			if(table&&entries(init)>=longTable&&(el.cname()=="long"||el.kind==K.big)){
				// The bits of the numbers, in a literal that is a string for
				// the D compiler: for each number of a list it makes an
				// expression, which takes it twice the memory in all.
				auto ve=cast(VectorExp)init;
				auto d=appender!string;
				d.reserve(ve.e.length*16+ve.e.length/8*2+100);
				// (A number of any size is twice its value: see `Z`. The compiler does not take the string for these.)
				immutable twice=el.kind==K.big;
				d.put(twice?"pragma(inline,true) immutable(Z)[] "~sym~"(){ return cast(immutable(Z)[])b"~sym~"; }\nimmutable ulong[] b"~sym~" = cast(immutable(ulong)[])x\"":"immutable long[] "~sym~" = cast(immutable(long)[])x\"");
				foreach(i,x;ve.e){
					ulong bits;
					if(!wordOf(x,bits)){
						BigInt v;
						constValue(x,v);
						bits=to!ulong(text(low64(v)));
					}
					if(twice) bits<<=1;
					if(i%8==0) d.put("\n\t");
					char[16] hex;
					foreach(k,ref c;hex) c="0123456789ABCDEF"[(bits>>(60-4*k))&15];
					d.put(hex[]);
				}
				d.put("\";");
				globalDecls~=d[];
				return globalDone[name]=twice?sym~"()":sym;
			}
			if(table){
				auto ve=cast(VectorExp)init;
				auto d=appender!string;
				// (The cast makes the initializer an expression: LDC puts what
				// an array initializer of a variable of the module holds into
				// writable data, whatever the type, and the collector scans
				// all of that in every collection; a literal of an immutable
				// type is read-only data, which it does not look at.)
				d.put("immutable "~el.cname()~"[] "~sym~" = cast(immutable("~el.cname()~")[])[");
				foreach(i,x;ve.e){
					if(i) d.put(",");
					if(i%16==0) d.put("\n\t");
					if(putDigits(d,x,el)) continue;
					BigInt v;
					constValue(x,v);
					if(el.word()) d.put(intLiteral(v,el));
					else d.put(bigLiteral(v));
				}
				d.put("\n];");
				globalDecls~=d[];
				return globalDone[name]=sym;
			}
		}
		auto id=cast(Identifier)at;
		auto init=id?id.getInitializer():null;
		if(!init) unsupported(at,"top-level variable without a value that its uses stand for");
		if(t.kind!=K.array&&t.kind!=K.tuple&&t.kind!=K.fn){
			BigInt v;
			if(constValue(init,v)) return t.kind==K.scalar?wrap(t,intLiteral(v,t)):literal(v,t,at);
		}
		if(name in globalBusy) unsupported(at,"top-level variable whose value mentions the variable");
		globalBusy[name]=true;
		scope(exit) globalBusy.remove(name);
		return coerce(expr(init),cty(ty(init),init),t,at);
	}

	// `place`: where in the value of `at` the value of the type is (see `fnPlaces`).
	CTy cty(Expression t,Expression at,long[] place=null,int level=0){
		if(t is null) unsupported(at,"expression that the frontend left without a type");
		if(auto ct=cast(ClassicalTy)t) return cty(ct.inner,at,place,level);
		// Nothing has the type ⊥: an expression of that type fails, or does
		// not end, when it is computed.
		if(cast(BottomTy)t){ auto r=CTy(K.tuple); r.never=true; return r; }
		// A value of a union type is a value of the member it was made as,
		// beside the witness if that is not to be read off it.
		if(auto ut=cast(UnionTy)t){
			if(bindsType(ut)) return cty(memberType(ut,at,place,level),at,place,level+1);
			auto member=cty(ut.cod,at,place,level);
			if(!carries(ut)){
				if(member.pair||(member.kind==K.tuple||member.kind==K.array)&&(pairs(member)&&(member.outer||ut.name&&ut.cod.hasFreeVar(ut.name))||ut.name&&sizedBy(member,ut.name))) member.outer=ut;
				return member;
			}
			auto r=CTy(K.tuple);
			r.pair=true; r.param=ut;
			r.elems=[member,cty(ut.dom,null)];
			declareStruct(r);
			return r;
		}
		// A type as a value: nothing is kept of it at run time. What is laid
		// out by a type knows the type from the program (see `typeValue`).
		if(isTypeTy(t)){ auto r=CTy(K.tuple); r.typeVal=true; return r; }
		// A function: what it captured, laid out by its shape, which the
		// expression at hand has to tell.
		if(isFunTy(t)){
			auto s=shapeSource?shapeSource(place):at?shapeAt(at,place):null;
			if(!s) unsupported(at,"type "~t.toString());
			return fnTy(s);
		}
		if(isBoolTy(t)){ auto r=CTy(K.scalar,1,false); r.truth=true; return r; }
		if(auto it=isFixedIntTy(t)){
			BigInt n;
			if(sizeValue(it.bits,n)&&n>=1&&n<=64) return CTy(K.scalar,cast(int)n.toLong(),it.isSigned);
			auto r=CTy(K.wide);
			r.signed=it.isSigned; r.param=it.bits;
			return r;
		}
		if(auto zm=isℤmodTy(t)){
			auto r=CTy(K.mod);
			r.param=zm.N; r.star=zm.isStar;
			return r;
		}
		switch(isNumericTy(t)){
			case NumericType.ℕt,NumericType.ℤt: return CTy(K.big,0,true);
			case NumericType.ℚt: return CTy(K.rat);
			case NumericType.ℝ: return CTy(K.real_);
			case NumericType.ℂ: return CTy(K.cplx);
			default: break;
		}
		if(auto vt=cast(VectorTy)t){
			BigInt n;
			bool lit=sizeValue(vt.num,n);
			if(lit&&isBoolTy(vt.next)&&n>=1&&n<=64) return CTy(K.bits,cast(int)n.toLong(),false);
			// A long or unknown length is an array; a short one a struct, like a tuple.
			if(!lit||n>16) return CTy(K.array,0,false,[cty(vt.next,at,place~-1)]);
		}
		if(auto at_=cast(ArrayTy)t) return CTy(K.array,0,false,[cty(at_.next,at,place~-1)]);
		if(auto tt=t.isTupleTy()){
			// `𝔹 × !𝔹` is a subtype of `𝔹^2` with no conversion node: same layout.
			if(tt.length>=1&&tt.length<=64&&iota(tt.length).all!(i=>isBoolTy(tt[i])))
				return CTy(K.bits,cast(int)tt.length,false);
			auto r=CTy(K.tuple);
			r.vec=cast(VectorTy)t!is null;
			// (A function among the components is known by the component that makes it.)
			TupleExp parts=null;
			if(at&&!place.length&&!shapeSource) parts=cast(TupleExp)bare(at);
			foreach(i;0..tt.length){
				if(parts&&parts.e.length==tt.length) r.elems~=cty(tt[i],parts.e[i]);
				else r.elems~=cty(tt[i],at,place~cast(long)i);
			}
			declareStruct(r);
			return r;
		}
		// (What a type is computed with, before it is a type.)
		if(auto le=cast(LetExp)t) return cty(unfoldTypeVariables(le.e.eval()),at,place);
		if(auto ce=cast(CallExp)t) if(auto of=typeCalled(ce)) return cty(of,at,place);
		// (A type that there is not, like one beyond the end of a list of types: what has it fails when it is computed.)
		if(noType(t)){ auto r=CTy(K.tuple); r.never=true; return r; }
		if(auto all=optionsOf(t)){
			auto r=CTy(K.sum);
			r.param=t;
			foreach(x;distinct(all)) r.elems~=cty(x,null);
			if(r.elems.length==1) return r.elems[0];
			declareStruct(r);
			return r;
		}
		unsupported(at,"type "~t.toString());
		assert(0);
	}
	// The types that a type picks one of: `!ℕ` and `𝔹` for `[!ℕ,𝔹][i]`,
	// `𝔹` and `𝔹^2` for `if b then 𝔹 else 𝔹^2`. A value of such a type is laid
	// out as one of the types that it can have, beside a number that says
	// which of them that is (`tag`): no use of it then has to know how the
	// type was picked. Types that are the same count once.
	// (What the frontend leaves of a list with a known index computes something: `(print(3),𝔹)[1]`.)
	static Expression[] listed(IndexExp ie){
		auto from=bare(ie.e);
		auto all=cast(TupleExp)from?(cast(TupleExp)from).e:cast(VectorExp)from?(cast(VectorExp)from).e:null;
		if(all.length) if(auto k=ie.a.asIntegerConstant()) if(k.get()>=0&&k.get()<all.length){ immutable i=to!size_t(k.get()); return all[i..i+1]; }
		return all;
	}
	static Expression[] optionsOf(Expression t){
		t=unclassical(t);
		if(auto ie=cast(IndexExp)t) return listed(ie);
		if(auto ite=cast(IteExp)t)
			if(ite.then&&ite.othw&&ite.then.s.length==1&&ite.othw.s.length==1) return [ite.then.s[0],ite.othw.s[0]];
		// A variable that holds a type and that the ways to where it is used define differently.
		if(auto id=cast(Identifier)t){
			Expression[] r;
			bool add(Declaration d,int depth){
				if(!d||depth>16) return false;
				if(auto v=ast.expression.typeVariableValue(d)){ r~=unfoldTypeVariables(id.classical&&v.getClassical()?v.getClassical():v); return true; }
				if(!d.mergedFrom.length) return d.splitFrom&&add(d.splitFrom,depth+1);
				foreach(m;d.mergedFrom) if(!add(m,depth+1)) return false;
				return true;
			}
			if(id.meaning&&add(id.meaning,0)) return r;
		}
		return null;
	}
	// The type that a call gives of a function that only returns a type: `(λ()⇒𝔹)()`.
	Expression typeCalled(CallExp ce){
		auto f=bare(ce.e);
		FunctionDef fd=null;
		if(auto le=cast(LambdaExp)f) fd=le.fd;
		else if(auto id=cast(Identifier)f) fd=cast(FunctionDef)id.meaning;
		if(!fd||!fd.body_||fd.body_.s.length!=1||inPrelude(fd)) return null;
		auto re=cast(ReturnExp)fd.body_.s[0];
		if(!re||!re.e) return null;
		auto r=bare(re.e);
		if(auto dc=cast(CallExp)r) if(auto did=cast(Identifier)dc.e) if(auto dfd=cast(FunctionDef)did.meaning) if(preludeBuiltin(dfd)=="dup") r=bare(dc.arg);
		auto args=splitArgs(fd,ce.arg);
		if(args.length!=fd.params.length) return null;
		MapSX!(Id,Expression) subst;
		foreach(i,p;fd.params) if(p.name) subst[p.name.id]=args[i];
		r=r.substitute(subst);
		if(r.isSemCompleted()) r=r.eval();
		return rt(r);
	}
	bool noType(Expression t){
		t=unclassical(t);
		if(auto vt=cast(VariadicTy)t) return noType(vt.next);
		if(cast(AssertExp)t) return true;
		static long count(Expression e){
			e=bare(e);
			if(auto te=cast(TupleExp)e) return cast(long)te.e.length;
			if(auto ve=cast(VectorExp)e) return cast(long)ve.e.length;
			return -1;
		}
		BigInt l,r;
		if(auto ie=cast(IndexExp)t){ immutable n=count(ie.e); return n>=0&&constValue(ie.a,l)&&(l<0||l>=n); }
		if(auto se=cast(SliceExp)t){ immutable n=count(se.e); return n>=0&&constValue(se.l,l)&&constValue(se.r,r)&&(l<0||l>r||r>n); }
		return false;
	}
	static Expression[] distinct(Expression[] all){
		Expression[] r;
		foreach(x;all) if(!r.canFind!(y=>y==x)) r~=x;
		return r;
	}
	// where the lengths of the value say what the witness is (see
	// `witnessOf`): some length is `n`, or `n` with something added or taken
	// away that no union binds, wherever that is in the value, except inside
	// an array, which can be empty. Otherwise the witness is lost with the
	// type that the value had when it became one of the union: `n` and `m`
	// of a `𝔹^(n+m)`, the width of an `int[n]`, `t` of a `𝔹^t[0]`, whatever a
	// function gives back or takes.
	bool[UnionTy] carried;
	bool carries(UnionTy ut){
		if(auto r=ut in carried) return *r;
		if(bindsType(ut)) return carried[ut]=false;
		// (A function that a type calls, `uint[f(3)]` for an `f` that is gone where the value goes: what needs it is refused.)
		if(isFunTy(ut.dom)) return carried[ut]=false;
		bool readable=false;
		auto name=ut.name;
		if(!name||!ut.cod.hasFreeVar(name)) readable=true;
		bool[Id] bound; // by the unions inside
		bool solvable(Expression e){
			auto id=cast(Identifier)e;
			if(id&&id.id==name) return true;
			bool other(Expression c){ return !c.freeIdentifiers.any!(id=>id.id==name||(id.id in bound)!is null); }
			bool mentions(Expression c){ return c.freeIdentifiers.any!(id=>id.id==name); }
			if(auto add=cast(AddExp)e) return mentions(add.e1)&&other(add.e2)&&solvable(add.e1)||mentions(add.e2)&&other(add.e1)&&solvable(add.e2);
			if(auto sub=cast(NSubExp)e) return mentions(sub.e1)&&other(sub.e2)&&solvable(sub.e1);
			return false;
		}
		void look(Expression t){
			t=unclassical(t);
			while(auto inner=cast(UnionTy)t){
				if(inner.name==name) return;
				if(inner.name) bound[inner.name]=true;
				t=unclassical(inner.cod);
			}
			if(auto vt=cast(VectorTy)t){
				if(solvable(vt.num)) readable=true;
				BigInt n;
				if(sizeValue(vt.num,n)&&n>0) look(vt.next);
				return;
			}
			if(auto tt=t.isTupleTy()) foreach(i;0..tt.length) look(tt[i]);
		}
		if(!readable) look(ut.cod);
		carried[ut]=!readable;
		return !readable;
	}
	// A union can bind a type: `Un[a:type]. a×(a→a)×(a→!ℕ)`, a number of any
	// kind and functions for it. Which type that is, is known where the value
	// is used, like the function that a variable holds: it is followed
	// through variables, arguments and results as if it were a function that
	// lies in the value, at the place of the union (-2 there; -3 for the
	// second such union at the place, and so on). Nothing of it is left at
	// run time: the value is laid out as the member that it is. Where it can
	// be one type or another, the type is one that a value picks (see
	// `optionsOf`): the parts of the value that are of the type say which
	// they have, and the functions beside them which they are.
	Shape[string] typeShapes;
	Shape typeShape(Expression type){
		auto key=type.toString();
		if(auto p=key in typeShapes) return *p;
		auto s=new Shape(null,null,cast(int)shapeList.length);
		s.type=type;
		shapeList~=s;
		return typeShapes[key]=s;
	}
	static bool bindsType(UnionTy ut){ return ut&&ut.dom&&typeLike(ut.dom); }
	// The type that such a shape is: for one of several, `[!ℕ,𝔹][i]` for an
	// `i` that nothing knows, another one for every variable that holds a
	// type and for every union in a type (`of`): two of these can be the
	// same type and need not be.
	Expression[string] severalTypes;
	Shape[Id] whichOf; // what the `i` stands for
	Expression typeOf(Shape s,string of){
		if(!s) return null;
		if(s.type) return s.type;
		if(!s.isSet||!s.alts.length||!s.alts.all!(x=>x.type!is null)) return null;
		auto key=format("%s|%s",s.id,of);
		if(auto p=key in severalTypes) return *p;
		auto list=new VectorExp(s.alts.map!(x=>x.type).array);
		list.type=vectorTy(typeTy(),list.e.length);
		auto which=new Identifier(format("which₍%s₎",severalTypes.length));
		which.type=ℕt(true);
		whichOf[which.id]=s;
		auto r=new IndexExp(list,which);
		r.type=s.alts.all!(x=>x.type.isClassical())?ctypeTy():typeTy();
		foreach(x;[cast(Expression)list,which,r]){ x.constLookup=true; x.setSemCompleted(); }
		return severalTypes[key]=r;
	}
	// The shape of a type: of one that mentions such a type, one of what it is for each of these.
	Shape shapeOfType(Expression type){
		Identifier[] names;
		foreach(id;type.freeIdentifiers){
			if(id.id in whichOf&&!names.canFind!(x=>x.id==id.id)) names~=id;
			// (Not known yet.)
			if(givenType(id)) return null;
		}
		Shape r=null;
		void each(size_t i,Expression t){
			if(i==names.length){ r=join(r,typeShape(t)); return; }
			foreach(k;0..whichOf[names[i].id].alts.length) each(i+1,t.substitute(names[i].id,LiteralExp.makeInteger(k)).eval());
		}
		each(0,type);
		return r;
	}
	// The union at the end of such a place; `null` if the type has none there.
	UnionTy typeUnionAt(Expression t,long[] place){
		t=typeAt(t,place[0..$-1]);
		int level=cast(int)(-2-place[$-1]);
		for(;t;){
			if(auto ct=cast(ClassicalTy)t){ t=ct.inner; continue; }
			auto ut=cast(UnionTy)t;
			if(!ut) return null;
			if(bindsType(ut)&&level--==0) return ut;
			t=ut.cod;
		}
		return null;
	}
	// What `shapeAt` says of a value that becomes a value of `target`.
	Shape shapeAs(Expression e,Expression target,long[] place){
		if(!place.length||place[$-1]>-2||!e||!e.type) return shapeAt(e,place);
		if(typeUnionAt(ty(e),place)) return shapeAt(e,place);
		// (First as the program has the type: two variables of types that turn out to be the same are a pair, not a vector.)
		if(auto r=witnessAs(e.type,target,place)) return r;
		return witnessAs(ty(e),target,place);
	}
	// The same of any value of a type that has no such union at the place.
	Shape witnessAs(Expression from,Expression t,long[] place){
		from=typeAt(from,place[0..$-1]); t=typeAt(t,place[0..$-1]);
		int level=cast(int)(-2-place[$-1]);
		while(from&&t){
			if(auto ct=cast(ClassicalTy)t){ t=ct.inner; continue; }
			auto u=cast(UnionTy)t;
			if(!u) return null;
			UnionTy relabeled;
			auto found=unionWitness(from,u,relabeled);
			if(!found) if(auto c=from.getClassical()) found=unionWitness(c,u,relabeled);
			if(!found) return null;
			if(bindsType(u)&&level--==0) return isType(found)?shapeOfType(rt(found)):null;
			// (A union inside this one: with what this one binds.)
			if(relabeled) u=relabeled;
			t=u.name?u.cod.substitute(u.name,found):u.cod;
		}
		return null;
	}
	// The member that a value of such a union is of.
	Expression memberType(UnionTy ut,Expression at,long[] place,int level){
		auto key=place~cast(long)(-2-level);
		auto type=typeOf(shapeSource?shapeSource(key):at?shapeAt(at,key):null,placeKey(key));
		if(!type) unsupported(at,"union that binds a type which is not known here ("~ut.toString()~")");
		if(!ut.name) return ut.cod;
		auto r=ut.cod.substitute(ut.name,type);
		return r.isSemCompleted()?r.eval():r;
	}
	// A variable that holds the type that a union binds, from where the union is opened.
	uint typeEpoch=1;
	void bindType(Declaration w,Shape sh){
		if(!sh) return;
		auto have=w in env.bound;
		auto all=have?join(*have,sh):sh;
		if(have&&all is *have) return;
		auto type=typeOf(all,format("%s",cast(void*)w));
		if(!type) unsupported(null,"union that binds a type which is not known where it is opened (`"~w.getName~"`)");
		if(frozen) unsupported(null,"type that a union turns out to bind after its uses were translated (`"~w.getName~"`)");
		env.bound[w]=all;
		env.types[w]=type; env.hasTypes=true;
		typeEpoch++;
		changed=true;
	}
	void bindTypes(VarDecl[] witnesses,Shape delegate(long[]) held){
		int level=0;
		foreach(w;witnesses) if(w.vtype&&typeLike(w.vtype)) bindType(w,held([cast(long)(-2-level++)]));
	}
	// Where the functions are in a value of a type: the places, component
	// by component as the value is laid out (-1: every element of an array).
	// Each place holds one function, known where the value is used; which,
	// the variables and the instances keep (`Env.parts`, `Inst.retParts`).
	void fnPlaces(Expression t,long[] at,ref long[][] found){
		if(!t||at.length>6||found.length>64) return;
		int level=0;
		for(;;){
			if(auto ct=cast(ClassicalTy)t) t=ct.inner;
			else if(auto ut=cast(UnionTy)t){ if(bindsType(ut)) found~=at~cast(long)(-2-level++); t=ut.cod; }
			else break;
		}
		if(isFunTy(t)){ found~=at.dup; return; }
		if(auto vt=cast(VectorTy)t){
			BigInt n;
			if(!sizeValue(vt.num,n)||n>16){ fnPlaces(vt.next,at~-1,found); return; }
		}
		if(auto at_=cast(ArrayTy)t){ fnPlaces(at_.next,at~-1,found); return; }
		if(auto tt=t.isTupleTy()) foreach(i;0..tt.length) fnPlaces(tt[i],at~cast(long)i,found);
	}
	// (Null for the value itself: a function, also one that is a value of a union type.)
	static string placeKey(long[] place){ return place.length?place.map!(x=>x<-1?"w"~text(-2-x):x<0?"*":text(x)).join("."):null; }
	// The type of what is at a place of a value of a type.
	Expression typeAt(Expression t,long[] place){
		foreach(k;place){
			if(!t) return null;
			for(;;){
				if(auto ct=cast(ClassicalTy)t) t=ct.inner;
				else if(auto ut=cast(UnionTy)t) t=ut.cod;
				else break;
			}
			if(auto at_=cast(ArrayTy)t){ t=at_.next; continue; }
			if(auto vt=cast(VectorTy)t){ t=vt.next; continue; }
			auto tt=t.isTupleTy();
			if(!tt||k<0||k>=tt.length) return null;
			t=tt[cast(size_t)k];
		}
		return t;
	}
	// Whether a value of the type is laid out as an array: any number of components of one kind.
	bool arrayLike(Expression t){
		if(!t) return false;
		for(;;){
			if(auto ct=cast(ClassicalTy)t) t=ct.inner;
			else if(auto ut=cast(UnionTy)t) t=ut.cod;
			else break;
		}
		if(cast(ArrayTy)t) return true;
		if(auto vt=cast(VectorTy)t){ BigInt n; return !sizeValue(vt.num,n)||n>16; }
		return false;
	}
	// The function at a place of the value of an expression: null if there
	// is none, or if which it is is not known here.
	Shape delegate(long[]) shapeSource;
	Shape shapeAt(Expression e,long[] place){
		if(!e) return null;
		if(!place.length) return shapeOf(e);
		if(auto ta=cast(TypeAnnotationExp)e) return shapeAs(ta.e,ty(ta),place);
		// (A value that is no union has no witness: it can get one where it is converted, see `shapeAs`.)
		if(place[$-1]<-1&&e.type&&!typeUnionAt(ty(e),place)) return null;
		if(auto oe=cast(OpenExp)e) return shapeAt(oe.e,place);
		if(auto le=cast(LetExp)e) return shapeAt(le.e,place);
		if(auto ho=cast(HoldExp)e) return shapeAt(ho.body,place);
		if(auto he=cast(HeldExp)e) return shapeAt(he.owner.held,place);
		Shape among(Expression[] es,long[] rest){
			// (Every element of a literal: one function, or one of those that the elements are.)
			Shape r=Env.none;
			foreach(x;es){
				auto s=shapeAt(x,rest);
				if(!s) return null;
				r=join(r,s);
			}
			return known(r);
		}
		Expression[] elements=null;
		bool literal=false;
		if(auto tpl=cast(TupleExp)e){ elements=tpl.e; literal=true; }
		else if(auto ve=cast(VectorExp)e){ elements=ve.e; literal=true; }
		if(literal){
			if(place[0]<0) return among(elements,place[1..$]);
			return place[0]<elements.length?shapeAt(elements[cast(size_t)place[0]],place[1..$]):null;
		}
		if(auto id=cast(Identifier)e){
			if(!id.meaning) return null;
			if(auto s=heldAt(id.meaning,place)) return s;
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) if(auto init=id.getInitializer()) if(init !is e) return shapeAt(init,place);
			return null;
		}
		if(auto ie=cast(IndexExp)e) return shapeAtIndex(ie,place);
		// (Two arrays put together: at every component, what either holds at every component.)
		if(auto cat=cast(CatExp)e){
			if(place[0]<0) return known(join2(shapeAt(cat.e1,place),shapeAt(cat.e2,place)));
			// A component at a place that is written out: of the first if that is as long, else of the second.
			long n1=-1;
			auto t1=unclassical(ty(cat.e1));
			if(t1) if(auto tt=cast(TupleTy)t1) n1=cast(long)tt.length;
			if(t1) if(auto vt=cast(VectorTy)t1){ BigInt n; if(sizeValue(vt.num,n)&&n>=0&&n<=4096) n1=n.toLong(); }
			if(n1<0) return null;
			long[] here(Expression part,long i){ return (arrayLike(ty(part))?-1L:i)~place[1..$]; }
			return place[0]<n1?shapeAt(cat.e1,here(cat.e1,place[0])):shapeAt(cat.e2,here(cat.e2,place[0]-n1));
		}
		if(auto se=cast(SliceExp)e){
			if(arrayLike(ty(se.e))&&place[0]<0) return shapeAt(se.e,place);
			BigInt l;
			if(place[0]>=0&&constValue(se.l,l)&&l>=0&&l<64) return shapeAt(se.e,(place[0]+l.toLong())~place[1..$]);
			return null;
		}
		if(auto ce=cast(CallExp)e){
			if(auto d=dispatch(ce)) return shapeAt(d,place);
			auto t=target(ce);
			if(t.inst) return retShapeAt(t.inst,place);
			if(t.fd){
				auto prim=preludeBuiltin(t.fd);
				if(prim=="dup"||measures(t.fd)) return shapeAt(ce.arg,place);
				if(prim=="array"||prim=="vector"){
					auto tpl=cast(TupleExp)ce.arg;
					return tpl?tpl.e.length==2?shapeAt(tpl.e[1],place[1..$]):null:shapeAt(ce.arg,1L~place[1..$]);
				}
			}
			return null;
		}
		if(auto ie=cast(IteExp)e){
			static Expression last(CompoundExp c){ return c&&c.s.length?c.s[$-1]:null; }
			return known(join2(shapeAt(last(ie.then),place),shapeAt(last(ie.othw),place)));
		}
		if(auto vfe=cast(VectorForExp)e){
			if(!vfe.fd) return null;
			auto ci=instanceOf(vfe.fd);
			return place.length==1?retShape(ci):retShapeAt(ci,place[1..$]);
		}
		return null;
	}
	// Which function a variable holds, or which function is at a place of
	// what it holds. A variable is a declaration at every place where it is
	// defined, and the frontend records how the declarations of one
	// variable hang together: one inside a branch or a loop is split from
	// the one around and holds what that one holds; one after the blocks
	// of a condition, or after a loop, is merged from what each way there
	// leaves (for a loop, what its body leaves and what was there before,
	// for no round at all). What a loop does not record is that its body
	// starts again with what it left: `backEdges` binds that. So a variable
	// holds what it was bound to, what it was split from and what it was
	// merged from, all of it: one function, one of several (`join`), or
	// none that is known (`Env.top`). What is not known yet, null, does not
	// count here: nothing is known of a variable until its definition has
	// been looked at, and a way into a variable that stays unknown is
	// refused where it is translated (a definition needs to know how its
	// value is laid out, and so does the end of a block: `convertFunctions`).
	// The declarations of one variable can lay its value out differently (a vector of a length that
	// is written out keeps each component for itself; as an array, which
	// it is in a loop that appends to it, it keeps one function for all
	// components), so the place is taken as it is meant: one component
	// where the declaration keeps one function for all of them, every
	// component where it keeps each for itself (then it is one of the
	// functions that the components are).
	Shape lookAt(Declaration d,long[] place,int depth=0){
		if(!d) return null;
		if(depth>256) return Env.top;
		auto r=ownAt(d,place);
		if(r is Env.top) return r;
		foreach(m;d.mergedFrom~(d.splitFrom?[d.splitFrom]:null)){
			auto x=lookFrom(m,typeForDecl(d),place,depth+1);
			if(x is null) continue;
			r=join(r,x);
			if(r is Env.top) return r;
		}
		return r;
	}
	// (Where a union binds a type, a variable that was opened has that type instead of the union.)
	Shape lookFrom(Declaration m,Expression type,long[] place,int depth=0){
		auto x=lookAt(m,place,depth);
		if(x !is null||!place.length||place[$-1]>-2||!type) return x;
		auto mt=typeForDecl(m);
		if(!mt||typeUnionAt(rt(mt),place)) return x;
		return witnessAs(rt(mt),rt(type),place);
	}
	Shape ownAt(Declaration d,long[] place){
		if(!place.length){
			if(auto own=env.own(d,null)) return own;
			// (A function that is defined is that function: also as a variable after the block that defines it.)
			if(auto fd=cast(FunctionDef)d) if(auto de=definingEnv(fd)) return shapeFor(fd,de);
			return null;
		}
		auto dt=typeForDecl(d);
		if(!dt) return env.own(d,placeKey(place));
		Shape rec(Expression t,long[] rest,long[] prefix){
			if(!rest.length) return prefix.length?env.own(d,placeKey(prefix)):env.own(d,null);
			if(rest[0]<-1) return env.own(d,placeKey(prefix~rest[0]));
			for(;t;){
				if(auto ct=cast(ClassicalTy)t) t=ct.inner;
				else if(auto ut=cast(UnionTy)t) t=ut.cod;
				else break;
			}
			if(!t) return null;
			if(arrayLike(t)){
				Expression next=null;
				if(auto at_=cast(ArrayTy)t) next=at_.next;
				else if(auto vt=cast(VectorTy)t) next=vt.next;
				return rec(next,rest[1..$],prefix~-1L);
			}
			auto tt=t.isTupleTy();
			if(!tt) return null;
			if(rest[0]>=0) return rest[0]<tt.length?rec(tt[cast(size_t)rest[0]],rest[1..$],prefix~rest[0]):null;
			Shape r=Env.none;
			foreach(i;0..tt.length){
				auto x=rec(tt[i],rest[1..$],prefix~cast(long)i);
				if(!x) return null;
				r=join(r,x);
				if(r is Env.top) return r;
			}
			return r;
		}
		return rec(rt(dt),place,null);
	}
	// (`layoutOf`: while a component of a variable is written, the variable is laid out as its new declaration.)
	Declaration[Declaration] layoutOf;
	Declaration[Declaration] moved; // per function: the variables that hold functions and have moved to where their new declaration is kept (see `relaid`)
	Shape heldAt(Declaration d,long[] place){
		if(auto nd=d in layoutOf) d=*nd;
		return known(lookAt(d,place));
	}
	Shape heldIn(Env e,Declaration d,long[] place){
		auto saved=env; env=e;
		scope(exit) env=saved;
		return heldAt(d,place);
	}
	// The function at a place of a component that is picked by an index.
	Shape shapeAtIndex(IndexExp ie,long[] place){
		auto at_=ty(ie.e);
		if(arrayLike(at_)) return shapeAt(ie.e,-1L~place);
		BigInt k;
		if(constValue(ie.a,k)&&k>=0&&k<64) return shapeAt(ie.e,k.toLong()~place);
		// (Any component of a tuple: one of the functions that the components are.)
		auto tt=at_?unclassical(at_).isTupleTy():null;
		if(!tt||!tt.length) return null;
		Shape r=null;
		foreach(i;0..tt.length){
			auto s=shapeAt(ie.e,cast(long)i~place);
			if(!s) return null;
			r=join(r,s);
		}
		return known(r);
	}
	Shape retShapeAt(Inst inst,long[] place){
		if(!place.length) return retShape(inst);
		explore(inst);
		// (A place as the function's own result type has it: any component, where that is an array there.)
		{
			auto t=codOf(inst);
			auto norm=place.dup;
			foreach(i,ref ix;norm){
				if(!t||ix<-1) break;
				if(arrayLike(t)) ix=-1;
				t=typeAt(t,[ix]);
			}
			place=norm;
		}
		auto key=placeKey(place);
		if(key in inst.retClash) return null;
		// (A function that calls itself, while what it returns is being found: nothing yet.
		// The rounds go on until nothing is added.)
		if(inst.state==1&&key !in inst.retParts) return Env.none;
		return inst.retParts.get(key,null);
	}
	void declareStruct(CTy t){
		auto n=t.tupleName();
		if(t.never||t.typeVal||n in structSeen) return;
		structSeen[n]=true;
		auto s="struct "~n~" {";
		if(t.kind==K.sum) s~=" enum slqSum=true; int tag;";
		foreach(i,e;t.elems) s~=" "~e.cname()~" f"~to!string(i)~";";
		// (Two values of a union type are equal if their members are.)
		if(t.pair) s~=" enum slqPair=true; bool opEquals(const "~n~" b)const{ return f0==b.f0; } size_t toHash()const nothrow @trusted{ return hashOf(f0); }";
		structDecls~=s~" }";
	}

	// Wrap a long expression to the range of a scalar type.
	static string wrap(CTy t,string code){
		if(!t.word()||t.bits==64) return code;
		if(t.bits==1&&!t.signed) return "(cast(long)(("~code~")&1))";
		return format("%s(%s,%s)",t.signed?"slqSx":"slqZx",code,t.bits);
	}
	// The parameter of a type, evaluated where a value of the type is made.
	string widthCode(CTy t,Expression at){ return "("~sizeCode(t.param)~").toLong!\"integer width\"()"; }
	string modCode(CTy t,Expression at){ return sizeCode(t.param); }
	// `x+=1` for an `x:uint[log₂(n)]` asks for the width again. The function is not called again for that as long as `n` is
	// what it was: in the simulator, the value knows its width. (So it does not print again either, if it prints.) A
	// statement per row asks before it goes over the rows, unless that is only for some of them, or fails for others.
	string sizeCode(Expression p){
		auto z=CTy(K.big,0,true);
		BigInt known;
		Expression[] reads;
		if(!constValue(p,known)&&sizeValue(p,known)&&known<(BigInt(1)<<62)) return format("Z(%sL)",known);
		if(stretch||constValue(p,known)||!any(p,x=>cast(CallExp)x!is null&&cast(void*)x !in lifted)||!readsNumbers(p,reads)) return exprAs(p,z);
		bool constant(string code){ return code.startsWith("Z(")&&code.endsWith("L)")&&code[2..$-2].all!(c=>c>='0'&&c<='9'||c=='-'); }
		string computed(ref Size[] sizes){
			auto around=lines;
			lines=null; indent++;
			// (A type is shared by all that has it: what is lifted out of it here is done for this place alone.)
			Expression.CopyArgs same={preserveSemantic:true};
			auto own=p.copy(same);
			if(branch&&kernel is null) lift(own);
			auto code=exprAs(own,z);
			auto inside=lines;
			lines=around; indent--;
			auto given=reads.map!(x=>exprAs(x,z)).filter!(c=>!constant(c)).array;
			string name=null;
			foreach(s;sizes) if(s.given==given&&s.p==p) name=s.name;
			if(!name.length){
				name=format("sz%s",tmpCounter++);
				sizes~=Size(p,given,name);
				locals[name]="Z "~name~";"; locals["h"~name]="bool h"~name~";";
				foreach(i;0..given.length) locals[format("%s_%s",name,i)]=format("Z %s_%s;",name,i);
			}
			immutable start=lines.length;
			line("if(!(h"~name~given.enumerate.map!(g=>format("&&%s_%s==%s",name,g.index,g.value)).join~")){");
			lines~=inside;
			indent++;
			line(name~" = "~code~";");
			foreach(i,g;given) line(format("%s_%s = %s;",name,i,g));
			line("h"~name~" = true;");
			indent--;
			line("}");
			// (Asked just before.)
			immutable n=lines.length-start;
			if(start>=n&&lines[start-n..start]==lines[start..$]) lines=lines[0..start];
			return name;
		}
		if(kernel is null) return computed(sizes);
		if(indent==kernelAround.indent||unlifted(p)){
			// What it reads is the same before the rows as in them?
			bool same(Expression x){
				auto here=exprAs(x,z);
				return !locals.byKey.any!(k=>mentions(here,k)!=0)&&here==outside(()=>exprAs(x,z));
			}
			if(reads.all!(x=>same(x))) return outside(()=>computed(sizes));
		}
		return computed(kernelSizes);
	}
	static struct Size{ Expression p; string[] given; string name; }
	Size[] sizes, kernelSizes; // what holds them, in the function and in the statement per row
	// Whether an expression in a type calls functions that depend on nothing but numbers; and these.
	bool readsNumbers(Expression p,ref Expression[] reads){
		bool number(Expression x){
			if(isQuantum(ty(x))) return false;
			auto t=cty(ty(x),x);
			return t.word()||t.kind==K.big;
		}
		bool look(Expression x){
			if(!x||cast(LiteralExp)x||cast(Type)x) return true;
			if(auto id=cast(Identifier)x){
				if(!id.meaning||cast(FunctionDef)id.meaning) return true;
				if(!id.type||typeLike(ty(id))) return false;
				if(isFunTy(ty(id))){ auto s=shapeOf(id); return s&&!s.isSet&&!fieldsOf(s).length; }
				if(!number(id)) return false;
				if(!reads.any!(r=>r==id)) reads~=id;
				return true;
			}
			if(auto fe=cast(FieldExp)x){
				if(fe.f.name!="length"||!cast(Identifier)fe.e||mentionsQuantum(fe)) return false;
				if(!reads.any!(r=>r==fe)) reads~=fe;
				return true;
			}
			if(auto ce=cast(CallExp)x){
				if(isBuiltInCall(ce)||dispatch(ce)) return false;
				auto t=target(ce);
				return t.fd&&!(t.inst&&hasCtx(t.inst))&&look(ce.e)&&look(ce.arg);
			}
			if(cast(TupleExp)x||cast(ABinaryExp)x||cast(AUnaryExp)x||cast(TypeAnnotationExp)x) return x.components.all!(y=>look(y));
			return false;
		}
		return look(p);
	}
	// What is around the statement per row that is being emitted, for what is done before its rows.
	static struct Around{ string[string] locals, enclosing; string[] before; int indent; }
	Around kernelAround;
	T outside(T)(T delegate() dg){
		auto k=kernel, inner=locals, innerLines=lines, innerEnclosing=enclosing, innerIndent=indent;
		immutable kernels=kernelCounter;
		kernel=null; locals=kernelAround.locals; enclosing=kernelAround.enclosing; lines=kernelAround.before; indent=kernelAround.indent-2;
		scope(exit){
			kernelAround.locals=locals; kernelAround.before=lines;
			kernel=k; locals=inner; lines=innerLines; enclosing=innerEnclosing; indent=innerIndent;
			enforce(kernels==kernelCounter,"slq2d: internal error: a statement per row before another one");
		}
		return dg();
	}
	// A computed value brought into the range of its type.
	string norm(CTy t,string code,Expression at){
		if(t.kind==K.wide) return format("slqWrapZ(%s,%s,%s)",code,widthCode(t,at),t.signed);
		return wrap(t,code);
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
	// Two functions can share a name (a nested function, a lambda), and one
	// function can have several instances: the D names differ.
	int[string] fnameUses;
	string fname(FunctionDef fd){
		auto base="slq_"~mangle(fd.name?fd.name.name:"lambda");
		auto uses=fnameUses.get(base,0);
		fnameUses[base]=uses+1;
		return uses?format("%s_%s",base,uses+1):base;
	}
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
	Expression curResult;  // the same in Silq
	string[] lines;
	int indent;
	int tmpCounter;
	void line(string s){ lines~="\t".replicate(indent)~placed(s); }
	// ---- Places ----
	// What fails when the program runs is told with its place in the Silq
	// file, like an error of the frontend, and with the calls that it happened
	// in. A place is a number here (0: none): an argument, the last one, of
	// what can fail in the runtime, and of the functions, which say where they
	// were called as an error leaves them. What the numbers stand for is a
	// table of the program that only a failure looks at.
	uint[string] siteOf, siteLineOf;
	string[] sitePlaces, siteLines;
	uint site(Location loc){
		if(loc.line==0||!loc.rep.length) return 0;
		auto key=format("%s|%s",cast(void*)loc.rep.ptr,loc.rep.length);
		if(auto k=key in siteOf) return *k;
		enum mark=": error: \x01\n";
		auto told=renderError("\x01",loc);
		immutable k=told.indexOf(mark);
		if(k<0) return siteOf[key]=0;
		auto rest=told[k+mark.length..$].split("\n");
		auto text=rest.length?rest[0]:"", marks=rest.length>1?rest[1]:"";
		if(text !in siteLineOf){ siteLineOf[text]=cast(uint)siteLines.length; siteLines~=text; }
		sitePlaces~=told[0..k].replace("\t"," ")~"\t"~siteLineOf[text].text~"\t"~marks;
		return siteOf[key]=cast(uint)sitePlaces.length;
	}
	Expression[] translating; // what is being translated, the innermost last
	// The number of a place as it is written into the program. A failure of
	// something classical has nothing to do with the basis states: the
	// simulator meets it also in a block whose condition holds in none of
	// them, where a failure for a basis state is none. The number says so.
	string siteCode(Location loc,bool classical){
		immutable k=site(loc);
		return classical?format("0x%x",k|0x8000_0000):k.text;
	}
	Expression wholeSize; // a length that calls something, while it is computed for a conversion: whatever fails in it fails as a whole
	// The place where `helper`, a part of the runtime, is used by what is being translated.
	string here(string helper){
		immutable classical=translating.length&&failsClassically(translating[$-1],helper);
		if(wholeSize&&wholeSize.loc.line&&wholeSize.loc.rep.length) return siteCode(wholeSize.loc,classical);
		// (Qubits that are read as something else are that once something is done with them, in the simulator.)
		bool later=false;
		if(helper=="slqWordToMod"||helper=="slqModToWord"||helper=="slqSameModulus") if(translating.length) if(auto ta=cast(TypeAnnotationExp)translating[$-1]) later=ta.e.type&&isQuantum(ty(ta.e));
		foreach_reverse(e;translating) if(e.loc.line&&e.loc.rep.length&&!(later&&(cast(TypeAnnotationExp)e||cast(TupleExp)e||cast(VectorExp)e||cast(DivExp)e))) return siteCode(e.loc,classical);
		return classical?"0x80000000":"0";
	}
	// Whether what `helper` can fail on in `e`, not counting what is inside
	// its operands, is classical.
	bool failsClassically(Expression e,string helper){
		bool classical(Expression x){ return !x||isType(x)||x.type&&ty(x).isClassical()||!mentionsQuantum(x); }
		// Whether every index down to the component that is read or written is classical.
		bool indices(Expression x){
			for(;;){
				x=bare(x);
				if(auto ie=cast(IndexExp)x){ if(!classical(ie.a)) return false; x=ie.e; }
				else if(auto se=cast(SliceExp)x){ if(!classical(se.l)||!classical(se.r)) return false; x=se.e; }
				else return true;
			}
		}
		switch(helper){
			// Lengths, widths and moduli are classical, whatever has them.
			case "slqCheckLength", "slqCheckVector", "slqCheckPattern", "slqSplit", "slqSameModulus", "slqSameLengths", "slqBitWidth", "slqResidue": return true;
			// What is written, by a statement or by what takes a component out.
			case "slqSet", "slqRef", "slqSetBit", "slqSetBitZ", "slqSetBits", "slqSetSlice":
				if(cast(DefineExp)e||cast(AssignExp)e||cast(AAssignExp)e) return indices((cast(ABinaryExp)e).e1);
				break;
			default: break;
		}
		if(cast(IndexExp)e||cast(SliceExp)e){
			if(auto ie=cast(IndexExp)e) return classical(ie.a);
			auto se=cast(SliceExp)e;
			return classical(se.l)&&classical(se.r);
		}
		if(auto be=cast(ABinaryExp)e) return classical(be.e1)&&classical(be.e2);
		if(auto ue=cast(AUnaryExp)e) return classical(ue.e);
		if(auto ta=cast(TypeAnnotationExp)e) return classical(ta.e);
		if(auto ce=cast(CallExp)e) return classical(ce.arg);
		return classical(e);
	}
	// The arguments in a piece of D code that is one call of `helper` and nothing else; null if it is not.
	static string argumentsOf(string code,string helper){
		if(!code.startsWith(helper)||!code.endsWith(")")) return null;
		auto rest=code[helper.length..$];
		if(rest.length&&rest[0]==placedMark) rest=rest[1..$];
		if(!rest.startsWith("(")) return null;
		int depth=0;
		bool text=false;
		foreach(i,char c;rest){
			if(c=='"') text=true; // (a string could have brackets in it)
			else if(c=='(') depth++;
			else if(c==')'&&--depth==0) return !text&&i+1==rest.length?rest[1..$-1]:null;
		}
		return null;
	}
	// The parts of the runtime that take a place.
	static bool takesPlace(string name){
		switch(name){
			case "slqFail", "slqAt", "slqAtAny", "slqSet", "slqRef", "slqDummyMod", "slqSwapBits", "slqSwapBitsZ", "slqSetSlice", "slqSlice", "slqBitsOf", "slqSetBits",
				"slqSplit", "slqCheckLength", "slqBitsOfWidth", "slqCheckVector", "slqCheckPattern", "slqArrToBits", "slqBitsSlice", "slqBitsJoined", "slqNSub", "slqNSubU", "slqFill", "slqBit",
				"slqSetBit", "slqFdiv", "slqFmod", "slqFdivU", "slqFmodU", "slqPow", "slqPowBit", "slqDiv", "slqFloor", "slqCeil", "slqRound", "slqFixed", "slqUnit",
				"slqSameModulus", "slqWordToMod", "slqModToWord", "slqNat", "slqWrapZ", "slqZToBits", "slqBitsToZ", "slqSetBitZ", "slqBitZ", "slqRealPart",
				"slqModRaw", "slqWideRaw", "slqTypeNumber", "slqReal1", "slqReal2", "slqHypot3", "slqFloat", "slqResidue", "slqNoFunction": return true;
			default: return false;
		}
	}
	// Gives those among the calls in a piece of D code a place that have none
	// yet: they are what the innermost expression around them does itself. A
	// call that has one is marked with a character that the D program does not get.
	enum placedMark='\x02';
	string placed(string code){
		size_t done=0;
		string r;
		for(size_t i=0;;){
			immutable k=code.indexOf("slq",i);
			if(k<0) break;
			size_t j=k;
			static bool word(char c){ return c>='a'&&c<='z'||c>='A'&&c<='Z'||c>='0'&&c<='9'||c=='_'; }
			while(j<code.length&&word(code[j])) j++;
			i=j;
			if(k&&word(code[k-1])||j>=code.length||code[j]==placedMark||!takesPlace(code[k..j])) continue;
			// Past what is in quotes and in parentheses.
			size_t past(size_t a){
				int depth=0;
				for(size_t b=a;b<code.length;b++){
					immutable c=code[b];
					if(c=='"'||c=='\''){ for(b++;b<code.length&&code[b]!=c;b++) if(code[b]=='\\') b++; }
					else if(c=='(') depth++;
					else if(c==')'&&!--depth) return b+1;
				}
				return size_t.max;
			}
			size_t open=j;
			if(code[open]=='!'){
				open++;
				if(open<code.length&&code[open]=='(') open=past(open);
				else if(open<code.length&&code[open]=='"') open=code.indexOf('"',open+1)+1;
				else while(open<code.length&&word(code[open])) open++;
			}
			if(open>=code.length||code[open]!='(') continue;
			immutable end=past(open);
			if(end==size_t.max) continue;
			auto inner=code[open+1..end-1];
			r~=code[done..j]~placedMark~code[j..open+1]~placed(inner)~(inner.strip.length?",":"")~here(code[k..j])~")";
			done=i=end;
		}
		return done?r~code[done..$]:code;
	}
	// The call of a Silq function, marked with its place. The marks do not get
	// into the D program, but a table of the calls does. When something fails,
	// the compiler's table of lines gives, for each address that a call returns
	// to, the statement that it is in, and where the function was put in place
	// of its call, the statement that has that, and so on: that is how a failure
	// finds out which calls it happened in, and it costs nothing before.
	enum callMark='\x03';
	// (`version_`: the name of its second version, if that is what is called.)
	string called(Inst inst,string[] args,Location loc,string version_=null){
		noteCall(inst);
		auto fd=inst.merged?templateBody(inst.fd):inst.fd;
		immutable library=fd.boolAttribute(Id.s!"artificial")||inst.fd.boolAttribute(Id.s!"artificial");
		return format("%s%s%s%s%s(%s)",callMark,site(loc),library?"!":"",callMark,version_.length?version_:inst.name,args.join(","));
	}
	// The program without the marks: as text to be read, or as text to be built
	// after `before` lines of something else, with the table. A statement is a
	// line here. Where one calls a function more than once, each of these calls
	// goes through a function on a line of its own.
	static string laidOut(string program,bool build,size_t before){
		program=program.replace([placedMark].idup,"");
		auto r=appender!string, calls=appender!string, functions=appender!string;
		string[] named;
		size_t number=before;
		void write(string l){
			number++;
			if(!build){ if(number>before+1) r.put('\n'); }
			else{
				if(number>before+1) r.put('\n');
				// (Which function the lines from here on are in.)
				static string name(string s){
					auto k=s.indexOf('(');
					if(k<0) return "-";
					size_t b=k;
					while(b&&s[b-1]!=' ') b--;
					return s[b..k];
				}
				if(l.startsWith("@slqOwnFrame ")||l.startsWith("pragma(inline,true) @slqOwnFrame ")||l.startsWith("pragma(inline,true) auto ref slqCall")) functions.put(text(number," ",name(l.replace("pragma(inline,true)","")),"\n"));
				else if(l.length&&l[0]!='\t'&&l[0]!='}') functions.put(text(number," -\n"));
			}
			auto parts=l.split(callMark); // what is outside of marks, what is in one, and so on
			if(parts.length==1){ r.put(l); return; }
			static string callee(string code){ size_t n=0; while(n<code.length&&code[n]!='(') n++; return code[0..n]; }
			int[string] times;
			for(size_t i=2;i<parts.length;i+=2) times[callee(parts[i])]++;
			foreach(i;0..parts.length){
				if(i%2==0){ r.put(parts[i]); continue; }
				if(!build) continue;
				auto what=callee(parts[i+1]);
				if(times[what]==1){ calls.put(text(number," ",parts[i]," ",what,"\n")); continue; }
				named~=format("pragma(inline,true) auto ref slqCall%s(A...)(auto ref A a){ return %s%s%s%s(a); }",named.length,callMark,parts[i],callMark,what);
				r.put(text("slqCall",named.length-1));
				parts[i+1]=parts[i+1][what.length..$];
			}
		}
		foreach(l;program.splitter('\n')) write(l);
		if(!build) return r.data;
		for(size_t i=0;i<named.length;i++) write(named[i]);
		r.put("\nshared static this(){ slqCalls="~dString(calls.data)~"; slqFunctions="~dString(functions.data)~"; slqModule=__FILE__; }\n");
		return r.data;
	}
	// Storage is keyed by name and representation, not by exact type. Every
	// scalar and packed bit vector is a long holding the exact value, so a
	// variable whose type widens within one representation keeps one slot, as
	// in the interpreter. Where a variable changes its representation (a `!𝔹`
	// that a loop turns into a `!ℚ`) the frontend records a conversion, and
	// the value is moved to the other slot there.
	static string slotClass(CTy t){
		final switch(t.kind){
			case K.fn: return "F"~to!string(t.fn);
			case K.scalar,K.bits: return "L";
			case K.big,K.wide: return "Z";
			case K.rat: return "Q";
			case K.real_: return "R";
			case K.cplx: return "X";
			case K.mod: return "M";
			case K.array: return "A"~slotClass(t.elems[0]);
			case K.tuple,K.sum: return t.tupleName();
		}
	}
	static string slotKey(string name,CTy t){ return "v_"~mangle(name)~"__"~slotClass(t); }
	// An aggregate of real or complex numbers can hold values that are still
	// exact, or not complex yet: the simulator converts an aggregate where its
	// own type, the one it was made with, is not the type asked for, and
	// leaves it alone where it is, whatever its components were given since.
	static bool kinded(CTy t){
		static bool num(CTy e){ return e.kind==K.real_||e.kind==K.cplx; }
		return (t.kind==K.array&&num(t.elems[0]))||((t.kind==K.tuple||t.kind==K.sum)&&t.elems.any!(e=>num(e)));
	}
	// So where such a conversion asks for it, there is a number beside a
	// variable that says which type its value has, by the numbers of
	// `typeNumbers`: 0 is one that is not known, as that of a parameter. It
	// is written with each value that the variable gets as a whole. Whether
	// anything asks for it is known at the end of the function: until then
	// the lines that write it are marked, with the variable.
	enum valueMark='\x07';
	int[string] typeNumbers;
	bool[string] askedTypes;     // of the function that is being translated: the variables whose numbers something asks for
	string[][string] numberFrom; // and those whose numbers they can get
	string[2][string] kernelNumbers;
	static string numberName(string name){ return "v_"~mangle(name)~"_of"; }
	string askNumber(string name){ askedTypes[name]=true; return numberName(name); }
	int typeNumber(Expression t){
		// (Two that are the same but for lengths have the same number: where one is asked for, the lengths are the same, or it fails.)
		string key(Expression t){
			while(auto ct=cast(ClassicalTy)t) t=ct.inner;
			if(auto at=cast(ArrayTy)t) return "A("~key(at.next)~")";
			if(auto vt=cast(VectorTy)t) return "V("~key(vt.next)~")";
			if(auto tt=cast(TupleTy)t){
				auto keys=tt.types.map!(x=>key(x)).array;
				return keys.length&&keys.all!(k=>k==keys[0])?"V("~keys[0]~")":"T("~keys.join(",")~")";
			}
			if(auto ut=cast(UnionTy)t) return key(ut.cod); // (the value is the member)
			return t?t.toString():"";
		}
		auto k=key(rt(t));
		if(auto p=k in typeNumbers) return *p;
		return typeNumbers[k]=cast(int)typeNumbers.length+1;
	}
	// The type that a value of the type `from` is converted to where `to` is
	// asked for: of a union, the member that it is. (Which one matters only
	// where the union binds a type; lengths do not, see `typeNumber`.)
	static Expression memberFor(Expression to,Expression from){
		bool types=false;
		for(auto t=unclassical(to);;){
			auto ut=cast(UnionTy)t;
			if(!ut) break;
			if(isTypeTy(ut.dom)) types=true;
			t=unclassical(ut.cod);
		}
		if(!types) return to;
		if(cast(UnionTy)unclassical(from)) return from;
		for(auto t=to;;){
			auto ut=cast(UnionTy)unclassical(t);
			if(!ut) return t;
			UnionTy u;
			Expression w=null;
			try w=unionWitness(from,ut,u); catch(Exception) return from;
			if(!w||!u) return from;
			t=u.cod.substitute(u.name,w);
		}
	}
	int arrayNumber(Expression of,bool vector){ return typeNumber(vector?cast(Expression)vectorTy(of,LiteralExp.makeInteger(1)):arrayTy(of)); }
	void valueHas(string name,string number,string from=null){
		if(kernel!is null){ kernelNumbers[name]=[number,from]; return; } // (written behind the statement: see `kernelBlock`)
		if(from.length) numberFrom[name]~=from;
		line(valueMark~name~valueMark~numberName(name)~" = "~number~";");
	}
	// The number of the type that the value of an expression has, and the variable that says it, if one does.
	string valueNumber(Expression e,out string from){
		auto g=e;
		for(;;){
			if(auto ho=cast(HoldExp)g){ g=ho.held; continue; }
			if(auto ce=cast(CallExp)g) if(!isBuiltInCall(ce)&&!dispatch(ce)){
				auto t=target(ce);
				if(t.fd&&preludeBuiltin(t.fd)=="dup"){ g=ce.arg; continue; }
			}
			break;
		}
		if(auto id=cast(Identifier)g) if(auto vd=cast(VarDecl)id.meaning) if(!(vd.scope_&&cast(TopScope)vd.scope_)&&!fieldsOf(cur.shape).any!(f=>f.d.getName==vd.getName)){
			from=vd.getName;
			return numberName(from);
		}
		return text(typeNumber(ty(e)));
	}
	// An argument is passed as it is, and a function that asks for the number
	// of a parameter is told by its caller, in a variable of the program. Whether
	// it asks is known once it is translated: so the argument is marked until
	// the end, with the parameter and the number.
	enum sayOpen='\x0e', saySeparator='\x0f', sayClose='\x10';
	bool[string] toldNumber; // the parameters whose numbers are asked for, by function and place
	static string toldName(string parameter){ return "slqOf_"~parameter; }
	// (Behind the last argument: another one can have a call of the same function in it.)
	static struct Said{ long parameter; string number; }
	Said say(Inst inst,Parameter p,Expression a){
		string from;
		auto number=valueNumber(a,from);
		if(from.length&&kernel is null) askNumber(from);
		return Said(parameterIndex(inst,p),number);
	}
	void tell(Inst inst,Said[] numbers,string[] arguments){
		if(kernel!is null||!arguments.length) return;
		foreach(n;numbers) if(n.parameter>=0) arguments[$-1]=sayOpen~inst.name~"_"~text(n.parameter)~saySeparator~n.number~saySeparator~arguments[$-1]~sayClose;
	}
	string said(string code){
		if(code.indexOf(sayOpen)<0) return code;
		string[] parts=[""];
		foreach(c;code.chunkBy!(c=>c==sayOpen||c==saySeparator||c==sayClose)){
			auto run=c[1].to!string;
			if(!c[0]){ parts[$-1]~=run; continue; }
			foreach(m;run) if(m==sayClose){
				auto what=parts[$-3], number=parts[$-2], inner=parts[$-1];
				parts.length-=3;
				parts[$-1]~=toldNumber.get(what,false)?format("slqSay(%s,%s,%s)",toldName(what),number,inner):inner;
			}else parts~="";
		}
		assert(parts.length==1);
		return parts[0];
	}
	// The function is translated: what is asked for stays.
	void settleNumbers(){
		auto work=askedTypes.keys;
		while(work.length){
			auto n=work[$-1]; work.length-=1;
			foreach(f;numberFrom.get(n,null)) if(f !in askedTypes){ askedTypes[f]=true; work~=f; }
		}
		foreach(n;askedTypes.byKey) locals[numberName(n)]="int "~numberName(n)~";";
		size_t kept=0;
		foreach(l;lines){
			immutable a=l.indexOf(valueMark);
			if(a>=0){
				immutable b=a+1+l[a+1..$].indexOf(valueMark);
				if(l[a+1..b] !in askedTypes) continue;
				l=l[0..a]~l[b+1..$];
			}
			lines[kept++]=l;
		}
		lines.length=kept;
		askedTypes=null; numberFrom=null;
	}
	string local(string name,CTy t,bool define,bool quantum=false){
		// (A function is a classical value here, whatever its type says: one
		// that holds a quantum variable is not translated yet.)
		if(t.kind==K.fn) quantum=quantum&&branch&&fnQ(t);
		if(quantum&&branch){
			if(kernel is null) throw new Exception("slq2d: unsupported: quantum variable `"~name~"` used outside a per-branch statement");
			if(define) kernelNowClassical.remove(name);
			if(!columnar(t)) return treeLocal(tree(name,t),slotKey(name,t),t,define);
			if(t.kind==K.mod||t.kind==K.wide) throw new Exception("slq2d: internal error: column `"~name~"` used as a word");
			if(define) kernelWrites[column(name,t)]=true;
			return column(name,t)~".v["~kernel~"]";
		}
		auto key=slotKey(name,t);
		if(kernel!is null){
			// A per-row statement may read the function's classical variables
			// and define its own, nothing else: a classical variable that a
			// quantum condition would turn quantum is not supported.
			if(define&&declaring&&key in enclosing&&key !in locals){ locals[key]=t.cname()~" "~key~";"; rowLocal[key]=true; return key; }
			// A classical variable that a statement per row defines is the
			// same in every row: the function's variable gets the value of
			// the first (see kernelBlock). In the statement it is the
			// statement's own, which starts as the function's. Not so where
			// only some rows run the statement, the rows of a quantum
			// condition: there it would be a quantum variable.
			if(define&&mask=="null"&&!declaring&&(key !in locals||key in kernelClassical)){
				if(key !in kernelClassical){
					kernelClassical[key]=ClassicalDef(name,t,(key in enclosing)!is null);
					locals[key]=t.cname()~" "~key~"; bool d"~key~";";
					rowLocal[key]=true;
				}
				line("d"~key~" = true;");
				kernelNowClassical[name]=key;
				return key;
			}
			if(define&&key in enclosing&&key !in locals) throw new Exception("slq2d: unsupported: classical variable `"~name~"` assigned by a statement that runs once per branch");
			if(define&&name in quantumNames) throw new Exception("slq2d: unsupported: classical variable `"~name~"` that a quantum condition turns quantum");
			if(key !in locals&&key !in enclosing){
				if(!define) throw new Exception("slq2d: read of `"~name~"` before any definition");
				locals[key]=t.cname()~" "~key~";"; rowLocal[key]=true;
			}
			return key;
		}
		if(define) holds[name]=t;
		if(key !in locals){
			if(key in rowLocal&&!define) throw new Exception("slq2d: unsupported: classical variable `"~name~"` defined by a statement that runs once per branch");
			// A slot that is read but never written would be a conversion that went missing.
			if(!define) throw new Exception("slq2d: unsupported: variable `"~name~"` is read in a representation ("~slotClass(t)~") that it was never given");
			locals[key]=t.cname()~" "~key~";";
		}
		return key;
	}
	// Reading and writing a variable. A quantum ℤmod[n] is a column of residues
	// whose modulus is kept once, with the column.
	string readLocal(string name,CTy t,bool quantum){
		if(t.kind==K.fn) quantum=quantum&&branch&&fnQ(t);
		// A variable that the per-row statement has given a classical value
		// is that value from there on, whatever the type of the read says.
		if(quantum&&branch&&kernel!is null) if(auto key=name in kernelNowClassical) return coerce(*key,kernelClassical[*key].t,t,null);
		if(quantum&&branch&&(t.kind==K.mod||t.kind==K.wide)){
			if(kernel is null) throw new Exception("slq2d: unsupported: quantum variable `"~name~"` used outside a per-branch statement");
			return colRead(column(name,t),t);
		}
		// A read can have another type than the variable (a tuple that is
		// sliced at a bound that is computed is read as a vector): the
		// value is converted where it is read.
		if(!(quantum&&branch)){
			auto key=slotKey(name,t);
			if(key !in locals&&(kernel is null||key !in enclosing)) if(auto h=name in holds) if(slotClass(*h)!=slotClass(t)){
				auto held=slotKey(name,*h);
				if(held in locals||(kernel!is null&&held in enclosing)) return coerce(held,*h,t,null);
			}
		}
		return local(name,t,false,quantum);
	}
	// (`define`: the variable starts here, or is given a new value as a whole.)
	void writeLocal(string name,CTy t,bool quantum,string value,bool define=false){
		if(quantum&&branch&&(t.kind==K.mod||t.kind==K.wide)){
			if(kernel is null) throw new Exception("slq2d: unsupported: quantum variable `"~name~"` used outside a per-branch statement");
			kernelNowClassical.remove(name);
			auto col=column(name,t);
			kernelWrites[col]=true;
			if(define&&t.kind==K.mod){
				// Its modulus is said before the statement, unless the statement itself finds out what that is: then the first row says it.
				if(any(t.param,(x){ auto id=cast(Identifier)x; return id&&id.meaning&&id.meaning.getName in kernelNowClassical; })){
					kernelProbes=true;
					line(format("{ auto m = %s; if(qProbing) %s.n = m.n; %s }",value,col,colWrite(col,t,"m")));
					return;
				}
				kernelModuli[col]=t;
			}
			line(colWrite(col,t,value));
			return;
		}
		line(local(name,t,true,quantum)~" = "~value~";");
	}
	// What a row has in a column, and the statement that gives it a value. A
	// word is what it is; a residue is kept without its modulus, which the
	// column has once; an integer of a width that only the running program
	// knows is a word too, as long as it fits one.
	static bool columnar(CTy t){ return t.word()||t.kind==K.mod||t.kind==K.wide; }
	string colRead(string col,CTy t){
		if(t.kind==K.mod) return format("slqModAt(%s,%s)",col,kernel);
		if(t.kind==K.wide) return format("slqWideAt(%s,%s,%s)",col,kernel,t.signed);
		return col~".v["~kernel~"]";
	}
	string colWrite(string col,CTy t,string value){
		if(t.kind==K.mod) return format("%s.v[%s] = slqModRaw(%s,%s);",col,kernel,col,value);
		if(t.kind==K.wide) return format("%s.v[%s] = slqWideRaw(%s,%s);",col,kernel,value,t.signed);
		return format("%s.v[%s] = %s;",col,kernel,value);
	}
	// Whether a column that holds a value of the one type holds one of the other as it is.
	// (An integer is in a column as the number it is, whether its width is
	// written out or computed; only the sign has to be read the same way.)
	static bool sameColumn(CTy a,CTy b){
		if(a.word()&&b.word()) return true;
		// (Beyond 62 bits an integer of the one type is itself, and one of the other a number that stands for it, see the runtime.)
		static bool integer(CTy t){ return t.kind==K.scalar&&t.bits<=62||t.kind==K.wide; }
		return integer(a)&&integer(b)&&a.signed==b.signed;
	}
	bool declaring;            // the variable that is being defined is a new one, whatever else has its name
	static struct ClassicalDef{ string name; CTy t; bool outer; bool copied; }
	ClassicalDef[string] kernelClassical; // the classical variables that the per-row statement being emitted defines
	string[string] kernelNowClassical;    // those among them that are what their names stand for at this point: name -> what holds the value
	bool kernelProbes;         // the statement being emitted takes something from the first row
	bool kernelAnyRow;         // … which is the same in every row of the state, also outside the rows of a quantum condition
	CTy[string] holds;         // per function: the representation that each classical variable was last given
	// Of two blocks, one runs, or each on a state of its own: the second starts
	// with the variables in what they were in before the first, and after
	// them they are in what the blocks that go on have left them in.
	static struct Turns{ CTy[string] before, first; bool gone; }
	Turns turns(){ Turns r; r.before=holds.dup; return r; }
	void nextTurn(ref Turns r){ r.first=holds; r.gone=failed; holds=r.before.dup; }
	void endTurns(ref Turns r){
		if(r.gone) return;
		if(failed){ holds=r.first; return; }
		foreach(name,t;r.first){
			auto was=name in r.before;
			if(!was||was.key()!=t.key()) holds[name]=t;
		}
	}
	bool[string] quantumNames; // per function: names that are quantum variables somewhere in it
	bool[string] quantumBorn;  // per function: names defined as a quantum variable as a whole
	bool[string] rowLocal;     // per function: classical variables of per-row statements

	// ---- Superposition ----
	// A function that applies a gate, or that measures in a program where some
	// function applies one, is emitted in "branch mode": the state is a list
	// of rows (basis states with amplitudes), each of its quantum variables is
	// a column with one value per row, and a statement without gates runs as a
	// nested D function over a range of rows. Everything else is unchanged.
	bool branch;             // emitting a branch-mode function
	bool hasGates;           // some function reachable from an entry applies a gate
	bool projectForget;      // `--project-forget`: `forget` with a value is a projection
	string kernel;           // row index while emitting a per-row statement, else null
	string mask="null";      // column of the enclosing quantum conditions whose blocks run in place
	int apart;               // how many quantum conditions around have a state of their own for their block
	bool retQuantum;         // the function being emitted returns one value per row
	string[string] columns;  // column -> "" for a parameter, else non-empty
	string[] masks;          // the mask columns of the function being emitted
	string[string] enclosing;// the function's locals while a per-row statement is emitted
	int kernelCounter;
	static bool isQuantum(Expression t){
		if(t is null||t.isClassical()) return false;
		// (A type that a value picks, `[!ℕ,!𝔹][i]`, is one if one of those that it can be is.)
		if(auto ie=cast(IndexExp)t){
			auto from=listed(ie);
			return !from.length||from.any!(x=>isQuantum(x));
		}
		if(auto te=cast(IteExp)t){
			foreach(b;[te.then,te.othw]) if(!b||b.s.length!=1||isQuantum(b.s[0])) return true;
			return false;
		}
		if(auto vt=cast(VectorTy)t) return isQuantum(vt.next);
		if(auto at=cast(ArrayTy)t) return isQuantum(at.next);
		if(auto tt=cast(TupleTy)t) return tt.types.any!(x=>isQuantum(x));
		if(auto ut=cast(UnionTy)t) return isQuantum(ut.cod);
		return true;
	}
	// Every node below and including `e`. The undo part of a `with` is not
	// among a node's components, but it is code that runs.
	void walk(Expression e,scope void delegate(Expression) visit){
		if(!e) return;
		// A definition that runs a function backwards is what it stands for.
		if(auto ls=loweredReverse(e)){ foreach(x;ls) walk(x,visit); return; }
		if(auto ce=cast(CallExp)e) if(auto d=dispatch(ce)){ walk(d,visit); return; }
		visit(e);
		if(auto we=cast(WithExp)e){ walk(we.trans,visit); walk(we.bdy,visit); walk(we.itrans,visit); return; }
		foreach(x;e.components) walk(x,visit);
	}
	static Expression unclassical(Expression t){
		while(t) if(auto ct=cast(ClassicalTy)t) t=ct.inner; else break;
		return t;
	}
	static Expression bare(Expression e){
		while(auto ta=cast(TypeAnnotationExp)e) e=ta.e;
		return e;
	}
	// A function that the frontend made up (the element of a comprehension in a type) has no scope.
	static bool inPrelude(FunctionDef fd){ return fd.scope_!is null&&isInPrelude(fd); }
	static string gateName(FunctionDef fd){
		auto prim=isPrimitive(fd);
		switch(prim){ case "H","Y","Z","P","rX","rY": return prim; default: }
		// The prelude's `rotZ` wraps its primitive in a nested function.
		return inPrelude(fd)&&fd.name&&fd.name.name=="rotZ"?"rZ":null;
	}
	static bool measures(FunctionDef fd){ auto prim=preludeBuiltin(fd); return prim=="measure"||prim=="M"; }
	static bool dumps(FunctionDef fd){ return isPrimitive(fd)=="dump"; }
	// `--trace`: every statement prints the state and itself before it runs,
	// as if there were a `dump()` in front of it. (Those of the prelude, whose
	// functions slq2d has its own versions of, do not.)
	bool trace;
	static bool quiet(FunctionDef fd){ return fd.boolAttribute(Id.s!"artificial")||inPrelude(fd); }
	// `def f(x:τ)@[trace]`: a function that prints each call of it.
	static bool saysCalls(FunctionDef fd){ return fd.boolAttribute(Id.s!"trace"); }
	bool printsReferences;
	bool onStates; // for tests: every function of the program works on a superposition, as if it applied a gate (SLQ2D_STATES=1)
	bool printsState(){ foreach(i,r;effectMemo) if(r&8) return true; return false; }
	// What happens once wherever the statement runs, not once per basis state: a function
	// that prints is one that works on a superposition where there is one.
	static bool says(FunctionDef fd){ auto prim=preludeBuiltin(fd); return prim=="print"||prim=="exit"; }
	// Bit 0: applies a gate; bit 1: measures; bit 2: prints or exits; bit 3: prints the state (`dump`); bit 4: forgets by projection. Over everything the instance
	// calls: a least fixed point, so that recursion cannot hide an effect.
	Inst[][Inst] callGraph;
	int[Inst] effectMemo;
	bool effectsSettled;
	// Both blocks of a quantum condition run, whatever holds: what one of them
	// prints is printed also where no basis state is for it. So a program that
	// prints there works on a state, whether it applies a gate or not.
	int inQuantumBlock;
	bool saysInQuantumBlock;
	bool[Inst] inQuantumBlocks; // what is called there
	bool saysUnderQuantumCondition(){
		// (An assertion about classical values that a function called after a `return` makes.)
		bool[Inst] called;
		void reach(Inst i){ if(i in called) return; called[i]=true; foreach(g;callGraph.get(i,null)) reach(g); }
		foreach(i,_;afterReturns) reach(i);
		foreach(i,_;called) if(i in assertsItself&&!(effectMemo[i]&4)){ effectMemo[i]|=4; effectsSettled=false; }
		if(saysInQuantumBlock) return true;
		foreach(i,_;inQuantumBlocks) if(effect(i)&4) return true;
		foreach(i,_;afterReturns) if(effect(i)&4) return true;
		return false;
	}
	// What follows a `return` under a quantum condition runs too, whatever is left of the state: it prints,
	// and an assertion in it fails, also if every basis state has returned.
	bool returnedSome;        // while a function is looked at: basis states can have returned before
	bool[Inst] afterReturns;  // what is called where they can have
	bool[Inst] assertsItself; // the functions with an assertion about classical values
	// Whether an iteration of a loop can end with a `return` under a quantum condition.
	bool returnsSome(Expression e,bool quantum){
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return false;
		if(cast(ReturnExp)e) return quantum;
		if(auto ie=cast(IteExp)e){ immutable q=quantum||ie.cond.type&&isQuantum(ty(ie.cond)); return returnsSome(ie.then,q)||returnsSome(ie.othw,q); }
		if(auto we=cast(WithExp)e) return returnsSome(we.bdy,quantum);
		if(cast(CompoundExp)e||cast(ForExp)e||cast(WhileExp)e||cast(RepeatExp)e||cast(DoWhileExp)e) return e.components.any!(x=>returnsSome(x,quantum));
		return false;
	}
	// The simulator computes the types that a function states for its
	// parameters and its result when the function starts: a call in one
	// of them runs, and can fail.
	void typeCalls(Expression t,scope void delegate(Expression) computed){
		if(!t) return;
		// (A block of statements with a value is computed as a whole: its calls are of what it defines.)
		if(auto le=cast(LetExp)t) if(le.type&&!isTypeTy(ty(le))&&!isFunTy(ty(le))){
			bool calls=false;
			walk(le,(x){ if(cast(CallExp)x) calls=true; });
			if(calls) computed(le);
			return;
		}
		if(auto ce=cast(CallExp)t) if(ce.type&&!isTypeTy(ty(ce))&&!isFunTy(ty(ce))&&!dispatch(ce)){
			auto tg=target(ce);
			if(tg.inst&&tg.fd&&!inPrelude(tg.fd)){ computed(ce); return; }
		}
		if(auto ne=cast(NSubExp)t) if(!any(ne,(x){ BigInt k; return constValue(x,k); })&&ne.e1.type&&!isTypeTy(ty(ne.e1))) computed(ne);
		foreach(x;t.components) typeCalls(x,computed);
	}
	int exploring; // how many calls inside one another are being looked at
	void explore(Inst inst){
		if(inst in callGraph) return;
		// (`f[τ[]]([x],n sub 1)` in `f[τ:*]`: the running program ends, but there are types without end to translate it for.)
		if(++exploring>600) unsupported(inst.fd,"function that calls itself with another type or function each time, without end");
		scope(exit) exploring--;
		immutable savedBlock=inQuantumBlock, savedReturned=returnedSome;
		inQuantumBlock=0; returnedSome=false;
		scope(exit){ inQuantumBlock=savedBlock; returnedSome=savedReturned; }
		callGraph[inst]=[];
		effectMemo[inst]=0;
		effectsSettled=false;
		auto fd=inst.merged?templateBody(inst.fd):inst.fd;
		foreach(f;inst.merged?[inst.fd,fd]:[fd]){
			if(trace&&!quiet(f)) effectMemo[inst]|=8;
			if(onStates&&!quiet(f)) effectMemo[inst]|=32;
			if(saysCalls(f)){
				effectMemo[inst]|=4;
				// (A quantum value is printed as a reference: what holds it is a column then.)
				foreach(p;f.params) if(p.vtype&&isQuantum(vty(p))) printsReferences=true;
			}
		}
		if(!fd.body_) return;
		auto savedEnv=env, savedCur=cur;
		env=inst.env; cur=inst;
		scope(exit){ env=savedEnv; cur=savedCur; }
		inst.state=1;
		foreach(p;fd.params) if(p.witnesses.length) bindTypes(p.witnesses,(long[] pl)=>heldAt(p,pl));
		if(inst.merged) foreach(p;inst.fd.params) if(p.witnesses.length) bindTypes(p.witnesses,(long[] pl)=>heldAt(p,pl));
		foreach(f;inst.merged?[inst.fd,fd]:[fd]){
			foreach(p;f.params) typeCalls(p.dtype,(x)=>scan(x,inst));
			typeCalls(f.rret,(x)=>scan(x,inst));
		}
		scan(fd.body_,inst);
		inst.state=2;
	}
	// A variable that is defined as a function holds that function from here on.
	// `place`: where in the value of `rhs` the value for `lhs` is.
	void bindPattern(Expression lhs,Expression rhs,long[] place=null){
		if(auto ta=cast(TypeAnnotationExp)lhs){ bindPattern(ta.e,rhs,place); return; }
		Expression[] parts=null;
		bool pattern=false;
		if(auto lt=cast(TupleExp)lhs){ parts=lt.e; pattern=true; }
		else if(auto lv=cast(VectorExp)lhs){ parts=lv.e; pattern=true; }
		if(pattern){
			auto rtp=place.length?null:cast(TupleExp)bare(rhs);
			if(rtp&&rtp.e.length==parts.length){ foreach(i,x;parts) bindPattern(x,rtp.e[i]); return; }
			// The components of a value that is not written out as a tuple.
			immutable all=arrayLike(typeAt(ty(rhs),place));
			foreach(i,x;parts) bindPattern(x,rhs,place~(all?-1L:cast(long)i));
			return;
		}
		if(cast(IndexExp)lhs||cast(SliceExp)lhs){ bindComponent(lhs,rhs,place); return; }
		// `head ~ tail` of an array or a vector: each part holds what the components of the value hold.
		if(auto ce=cast(CatExp)lhs){
			if(arrayLike(typeAt(ty(rhs),place))){ bindPattern(ce.e1,rhs,place); bindPattern(ce.e2,rhs,place); return; }
			// Of a tuple: the first part holds what the first components hold, the second what the rest do.
			long count(Expression t){
				t=unclassical(t);
				if(!t) return -1;
				if(auto tt=cast(TupleTy)t) return cast(long)tt.length;
				if(auto vt=cast(VectorTy)t){ BigInt n; if(sizeValue(vt.num,n)&&n>=0&&n<=4096) return n.toLong(); }
				return -1;
			}
			if(place.length||!rhs.type) return;
			immutable n=count(ty(rhs));
			auto n1=count(ty(ce.e1));
			immutable n2=count(ty(ce.e2));
			if(n1<0&&n2>=0&&n>=n2) n1=n-n2;
			if(n<0||n1<0||n1>n) return;
			bindPattern(ce.e1,rhs,place);
			auto lo=LiteralExp.makeInteger(n1), hi=LiteralExp.makeInteger(n);
			auto rest=new SliceExp(rhs,lo,hi);
			rest.type=ty(ce.e2); rest.loc=rhs.loc;
			bindPattern(ce.e2,rest,place);
			return;
		}
		auto id=cast(Identifier)lhs;
		if(!id||!id.meaning) return;
		// (An assignment makes a new variable of the name: the function
		// that is assigned may hold the one that the name stood for.)
		Declaration decl=id.meaning;
		if(auto nd=id.meaning in replaced) decl=*nd;
		auto vd=cast(VarDecl)decl;
		auto lt=vd&&vd.vtype?vty(vd):ty(lhs);
		if(!lt) return;
		boundInLoop~=decl;
		if(isFunTy(lt)){
			bindFn(decl,shapeAt(rhs,place));
			return;
		}
		// Functions inside a tuple or an array: which is where.
		long[][] places;
		fnPlaces(lt,null,places);
		foreach(p;places) bindPart(decl,placeKey(p),shapeAt(rhs,place~p));
	}
	// A statement that writes a component is, to the frontend, a block that
	// takes the component out, changes it and puts it back: the variable
	// that it is put back into is a new declaration of the variable that it
	// was taken out of (by name, as the frontend finds them).
	Declaration[Declaration] withReplaced(WithExp we){
		Declaration[Declaration] r;
		if(!we.trans||!we.itrans) return r;
		static Identifier baseOf(Expression x){
			while(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
			if(!cast(IndexExp)x&&!cast(SliceExp)x) return null;
			for(;;){
				if(auto ie=cast(IndexExp)x) x=ie.e;
				else if(auto se=cast(SliceExp)x) x=se.e;
				else break;
			}
			auto id=cast(Identifier)x;
			return id&&id.meaning?id:null;
		}
		Declaration[string] olds;
		foreach(e;we.trans.s) if(auto de=cast(DefineExp)e) if(auto b=baseOf(de.e2)) if(b.meaning.getName !in olds) olds[b.meaning.getName]=b.meaning;
		foreach(e;we.itrans.s) if(auto de=cast(DefineExp)e) if(auto b=baseOf(de.e1)) if(auto o=b.meaning.getName in olds) if(*o !is b.meaning){ if(b.meaning !in r) r[b.meaning]=*o; *o=b.meaning; }
		foreach(x;we.replacements) if(x.previous&&x.new_&&x.new_ !in r) r[x.new_]=x.previous;
		return r;
	}
	// A component of a variable is written: the variable is a new
	// declaration from there on, which holds what the one before held,
	// except at the component, which holds what it is given. The component
	// is a place of its own if the indices down to it are written out and
	// the variable keeps each component for itself; otherwise every
	// component that it can be may hold what is written, beside what it held.
	Declaration[Declaration] replacedFrom;
	// (`(t[0],t[1]):=(t[1],t[0])` writes one component after the other, and
	// the variable can be of another type in between: the frontend has a
	// declaration for each, and names the one at the start as what both
	// replace. The second replaces the first.)
	static void replaces(AAssignExp.Replacement[] rs,ref Declaration[Declaration] from){
		Declaration[Declaration] last;
		foreach(r;rs) if(r.previous&&r.new_){
			from[r.new_]=last.get(r.previous,r.previous);
			last[r.previous]=r.new_;
		}
	}
	void bindComponent(Expression lhs,Expression rhs,long[] place){
		Expression[] chain;
		Expression x=lhs;
		for(;;){
			if(auto ie=cast(IndexExp)x){ chain~=x; x=ie.e; }
			else if(auto se=cast(SliceExp)x){ chain~=x; x=se.e; }
			else break;
		}
		auto base=cast(Identifier)x;
		if(!base||!base.meaning) return;
		Declaration now=base.meaning, was=null;
		if(auto nd=base.meaning in replaced){ was=base.meaning; now=*nd; }
		else if(auto pd=base.meaning in replacedFrom) was=*pd;
		auto nt=typeForDecl(now);
		if(!nt||!holdsFunctions(rt(nt))) return;
		// Where the component is, in the layout of the new declaration.
		long[][] prefixes=[[]];
		long[] within=null; // where what goes to a component is, in the value that is written
		bool exact=true;
		Expression t=rt(nt);
		foreach_reverse(c;chain){
			for(;t;){
				if(auto ct=cast(ClassicalTy)t) t=ct.inner;
				else if(auto ut=cast(UnionTy)t) t=ut.cod;
				else break;
			}
			if(!t) return;
			immutable slice=cast(SliceExp)c!is null;
			if(slice) within~=-1L;
			if(arrayLike(t)){
				foreach(ref p;prefixes) p=p~-1L;
				exact=false;
				if(!slice){ if(auto at_=cast(ArrayTy)t) t=at_.next; else if(auto vt=cast(VectorTy)t) t=vt.next; }
				continue;
			}
			auto tt=t.isTupleTy();
			if(!tt||!tt.length) return;
			BigInt k;
			auto ie=cast(IndexExp)c;
			if(ie&&constValue(ie.a,k)&&k>=0&&k<tt.length){
				foreach(ref p;prefixes) p=p~k.toLong();
				t=tt[cast(size_t)k.toLong()];
				continue;
			}
			// (Any of the components.)
			long[][] more;
			foreach(p;prefixes) foreach(i;0..tt.length) more~=p~cast(long)i;
			prefixes=more;
			exact=false;
			if(!slice) t=tt[0];
		}
		long[][] places;
		fnPlaces(rt(nt),null,places);
		static bool under(long[] pl,long[] prefix){ return pl.length>=prefix.length&&pl[0..prefix.length]==prefix; }
		// What the variable held stays, unless it is just the component that is written.
		if(was) foreach(pl;places){
			if(exact&&prefixes.any!(p=>under(pl,p))) continue;
			bindPart(now,placeKey(pl),lookAt(was,pl));
		}
		foreach(pl;places) foreach(p;prefixes) if(under(pl,p)){
			auto inner=pl[p.length..$];
			auto sh=inner.length||within.length||place.length?shapeAt(rhs,place~within~inner):shapeOf(rhs);
			bindPart(now,placeKey(pl),sh);
		}
		boundInLoop~=now;
	}
	// The body of a loop starts again with what it left: a variable that the
	// body changes is, at the start of the body, what it was before the
	// loop or what the body left, and that is what the variable is after
	// the loop (the declaration that the one at the end of the body is
	// merged into). The declaration at the start of the body is the one
	// that was split from the variable before the loop, into the scope of
	// the body.
	void backEdges(CompoundExp bdy){
		auto sc=bdy?bdy.blscope_:null;
		if(!sc) return;
		foreach(merged;sc.mergedVars) if(merged.mergedInto) foreach(head;sc.splitVars){
			if(head is merged||head.getName!=merged.getName) continue;
			auto after=merged.mergedInto;
			auto mt=typeForDecl(after);
			if(!mt) continue;
			auto t=rt(mt);
			if(isFunTy(t)){ bindFn(head,lookAt(after,null)); continue; }
			long[][] places;
			fnPlaces(t,null,places);
			foreach(pl;places) bindPart(head,placeKey(pl),lookAt(after,pl));
		}
	}
	// The body of a `do`-`while` loop runs before anything decides, so what
	// the variable is after the loop is what the body left, and the
	// frontend splits that into the scope of the exit: a declaration there
	// that was split from what the body left pairs what the body left with
	// the declaration at the start of the body, by name.
	Declaration[2][] doWhilePairs(DoWhileExp dw){
		Declaration[2][] r;
		auto sc=dw.bdy?dw.bdy.blscope_:null;
		if(!sc||!dw.exitScope) return r;
		foreach(x;dw.exitScope.splitVars) if(x.splitFrom) foreach(head;sc.splitVars){
			if(head is x.splitFrom||head.getName!=x.getName) continue;
			r~=[x.splitFrom,head];
		}
		return r;
	}
	void backEdgesDoWhile(DoWhileExp dw){
		auto sc=dw.bdy?dw.bdy.blscope_:null;
		if(!sc) return;
		auto pairs=doWhilePairs(dw);
		foreach(pr;pairs){
			auto left=pr[0], head=pr[1];
			auto mt=typeForDecl(head);
			if(!mt) continue;
			auto t=rt(mt);
			if(isFunTy(t)){ bindFn(head,lookAt(left,null)); continue; }
			long[][] places;
			fnPlaces(t,null,places);
			foreach(pl;places) bindPart(head,placeKey(pl),lookFrom(left,mt,pl));
		}
		// A variable that holds functions, that the body defines anew and
		// that is not there after the loop: it is not known what the body
		// starts again with.
		foreach(head;sc.splitVars){
			if(pairs.any!(pr=>pr[1] is head)) continue;
			auto mt=typeForDecl(head);
			if(!mt) continue;
			auto t=rt(mt);
			long[][] places;
			if(!isFunTy(t)){ fnPlaces(t,null,places); if(!places.length) continue; }
			bool anew=false;
			foreach(d;boundInLoop) if(d !is head&&d.getName==head.getName) anew=true;
			if(!anew) continue;
			if(isFunTy(t)) bindFn(head,Env.top);
			else foreach(pl;places) bindPart(head,placeKey(pl),Env.top);
		}
	}
	Declaration[] boundInLoop;
	// The statements of an instance in the order they run: which functions
	// its variables hold, what it calls and what function it returns. The
	// body of a function defined inside is looked at where that is called.
	void scan(Expression e,Inst inst){
		if(!e) return;
		if(cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ls=loweredReverse(e)){ foreach(x;ls) scan(x,inst); return; }
		if(projectForget) if(auto fe=cast(ForgetExp)e) if(fe.val&&fe.var.type&&isQuantum(ty(fe.var))) effectMemo[inst]|=16;
		if(cast(SameExp)e) effectMemo[inst]|=64; // (That is nothing that one basis state could tell by itself.)
		if(auto de=cast(DefineExp)e){
			scan(de.e2,inst);
			// A gate that is undone is a gate.
			if(cast(CallExp)bare(de.e1)) effectMemo[inst]|=1;
			auto savedFrom=replacedFrom;
			replacedFrom=replacedFrom.dup;
			replaces(de.replacements,replacedFrom);
			scope(exit) replacedFrom=savedFrom;
			bindTypes(de.witnesses,(long[] pl)=>shapeAt(de.e2,pl));
			bindPattern(de.e1,de.e2);
			return;
		}
		if(auto ae=cast(AssignExp)e){
			scan(ae.e2,inst);
			auto saved=replaced;
			replaced=null;
			foreach(r;ae.replacements) replaced[r.previous]=r.new_;
			scope(exit) replaced=saved;
			bindTypes(ae.witnesses,(long[] pl)=>shapeAt(ae.e2,pl));
			bindPattern(ae.e1,ae.e2);
			return;
		}
		// An array that gets components appended holds, at every component,
		// what it held and what the components that are appended hold.
		if(auto ce=cast(CatAssignExp)e){
			scan(ce.e1,inst); scan(ce.e2,inst);
			foreach(r;ce.replacements) if(r.previous&&r.new_){
				auto nt=typeForDecl(r.new_), ot=typeForDecl(r.previous);
				if(!nt||!ot||!holdsFunctions(rt(nt))) continue;
				long[][] places;
				fnPlaces(rt(nt),null,places);
				foreach(pl;places){
					bindPart(r.new_,placeKey(pl),lookAt(r.previous,pl));
					bindPart(r.new_,placeKey(pl),shapeAt(ce.e2,pl[0]<0?pl:-1L~pl[1..$]));
				}
				boundInLoop~=r.new_;
			}
			return;
		}
		if(auto re=cast(ReturnExp)e){
			scan(re.e,inst);
			if(inQuantumBlock) returnedSome=true;
			void returned(Shape sh){
				// (One of the functions that it returns.)
				auto j=join(inst.ret,sh);
				if(j is inst.ret) return;
				if(frozen) unsupported(re,"function that turns out to be returned after the calls were translated");
				inst.ret=j; changed=true;
			}
			if(re.e&&isFunTy(ty(re.e))) returned(shapeOf(re.e));
			else if(re.e&&re.e.type){
				// The functions inside a tuple or an array that is returned.
				long[][] places;
				fnPlaces(ty(re.e),null,places);
				foreach(pl;places){
					if(!pl.length){ returned(shapeOf(re.e)); continue; }
					auto key=placeKey(pl);
					auto sh=shapeAt(re.e,pl);
					if(!sh){ inst.retClash[key]=true; continue; }
					auto j=join(inst.retParts.get(key,null),sh);
					if(j is Env.top){ inst.retClash[key]=true; continue; }
					if(j !is inst.retParts.get(key,null)){
						if(frozen) unsupported(re,"function that turns out to be returned after the calls were translated");
						inst.retParts[key]=j; changed=true;
					}
				}
				// (The types that unions bind in the type of the result, where what is returned becomes a value of them.)
				long[][] results;
				auto cod=codOf(inst);
				fnPlaces(cod,null,results);
				foreach(pl;results) if(pl.length&&pl[$-1]<-1&&!typeUnionAt(ty(re.e),pl)){
					auto key=placeKey(pl);
					auto sh=shapeAs(re.e,cod,pl);
					if(!sh){ inst.retClash[key]=true; continue; }
					auto j=join(inst.retParts.get(key,null),sh);
					if(j is inst.retParts.get(key,null)) continue;
					if(frozen) unsupported(re,"type that turns out to be bound by what is returned after the calls were translated");
					inst.retParts[key]=j; changed=true;
				}
			}
			return;
		}
		if(auto ce=cast(CallExp)e){
			if(auto d=dispatch(ce)){ scan(d,inst); return; }
			scan(ce.e,inst); scan(ce.arg,inst);
			// (What is left of a function that was called for the only time is that function.)
			if(ce.newFunctionVar) bindFn(ce.newFunctionVar,shapeOf(ce.e));
			auto t=target(ce);
			if(t.inst){ callGraph[inst]~=t.inst; if(inQuantumBlock) inQuantumBlocks[t.inst]=true; if(returnedSome) afterReturns[t.inst]=true; explore(t.inst); }
			else if(t.fd&&(inQuantumBlock||returnedSome)&&says(t.fd)) saysInQuantumBlock=true;
			if(!t.inst&&t.fd&&!preludeTemplate(ce,t)) effectMemo[inst]|=gateName(t.fd)?1:measures(t.fd)?2:dumps(t.fd)?8:says(t.fd)?4:0;
			return;
		}
		// (What always fails says so also where no basis state gets to it: see `failsHere`.)
		if(failsAlways(e)){ effectMemo[inst]|=4; if(inQuantumBlock||returnedSome) saysInQuantumBlock=true; }
		if(auto ae=cast(AssertExp)e) if(ae.e.type&&!isQuantum(ty(ae.e))){
			auto le=cast(LiteralExp)bare(ae.e);
			if(!le||le.toString()!="true"&&le.toString()!="1"){
				assertsItself[inst]=true;
				if(returnedSome){ effectMemo[inst]|=4; saysInQuantumBlock=true; }
			}
		}
		if(auto oe=cast(OpenExp)e) if(oe.witnesses.length){
			scan(oe.e,inst);
			bindTypes(oe.witnesses,(long[] pl)=>shapeAt(oe.e,pl));
			return;
		}
		if(auto vfe=cast(VectorForExp)e){
			foreach(x;e.components) scan(x,inst);
			// The element of a comprehension is a function of its own.
			if(vfe.fd){ auto ci=instanceOf(vfe.fd); bindElement(vfe,ci); callGraph[inst]~=ci; if(inQuantumBlock) inQuantumBlocks[ci]=true; if(returnedSome) afterReturns[ci]=true; explore(ci); }
			return;
		}
		if(auto we=cast(WithExp)e){
			scan(we.trans,inst); scan(we.bdy,inst);
			// (A component that was taken out is written back: the variable is a new declaration from there on.)
			auto savedFrom=replacedFrom;
			replacedFrom=replacedFrom.dup;
			foreach(now,was;withReplaced(we)) replacedFrom[now]=was;
			scope(exit) replacedFrom=savedFrom;
			scan(we.itrans,inst);
			return;
		}
		// (A block that gives a value: the frontend does not list its statements among its components.)
		if(auto le=cast(LetExp)e){ scan(le.s,inst); scan(le.e,inst); return; }
		if(auto ie=cast(IteExp)e) if(ie.cond.type&&isQuantum(ty(ie.cond))){
			scan(ie.cond,inst);
			inQuantumBlock++;
			scan(ie.then,inst); scan(ie.othw,inst);
			inQuantumBlock--;
			return;
		}
		if(cast(AndThenExp)e||cast(OrElseExp)e){
			auto x=cast(ABinaryExp)e;
			if(x.e1.type&&isQuantum(ty(x.e1))){
				scan(x.e1,inst);
				inQuantumBlock++;
				scan(x.e2,inst);
				inQuantumBlock--;
				return;
			}
		}
		// A loop: its body starts again with what it left.
		CompoundExp bdy=null;
		if(auto fe=cast(ForExp)e) bdy=fe.bdy;
		else if(auto we=cast(WhileExp)e) bdy=we.bdy;
		else if(auto re=cast(RepeatExp)e) bdy=re.bdy;
		auto dw=cast(DoWhileExp)e;
		auto savedBound=boundInLoop;
		if(dw) boundInLoop=null;
		if((bdy||dw)&&returnsSome(e,inQuantumBlock!=0)) returnedSome=true;
		foreach(x;e.components) scan(x,inst);
		if(bdy) backEdges(bdy);
		if(dw){
			backEdgesDoWhile(dw);
			boundInLoop=savedBound~boundInLoop;
		}
	}
	int effect(Inst inst){
		explore(inst);
		if(!effectsSettled){
			for(bool changed=true;changed;){
				changed=false;
				foreach(f,gs;callGraph){
					auto r=effectMemo[f];
					foreach(g;gs) r|=effectMemo[g];
					if(r!=effectMemo[f]){ effectMemo[f]=r; changed=true; }
				}
			}
			effectsSettled=true;
		}
		return effectMemo[inst];
	}
	bool needsBranch(Inst inst){ return hasGates&&effect(inst)!=0; }
	string column(string name,CTy t){
		if(!columnar(t)) throw new Exception("slq2d: unsupported: quantum array or tuple variable `"~name~"` in a function that works on a superposition");
		auto key="q_"~mangle(name);
		if(key !in columns) columns[key]="local";
		return key;
	}
	// Where a component of a variable lies in the value that a statement has
	// of it, as something that can be written: `x`, `x[i]`, `x[i][j]`,
	// `x[i].f2`. Null if it is not such a place (a bit of a word, a component
	// of a tuple at an index that is computed, unless the tuple is a vector).
	string place(Expression e){
		if(auto ie=cast(IndexExp)e){
			auto tb=cty(ty(ie.e),ie.e);
			if(tb.kind!=K.array&&tb.kind!=K.tuple) return null;
			auto b=place(ie.e);
			if(!b) return null;
			if(tb.kind==K.array) return format("slqRef(%s,%s)",b,expr(ie.a));
			BigInt k;
			if(constValue(ie.a,k)&&k>=0&&k<tb.elems.length) return format("%s.f%s",b,k);
			if(tb.elems.length&&tb.elems.all!(x=>x.key()==tb.elems[0].key())) return format("slqRef((&%s.f0)[0..%s],%s)",b,tb.elems.length,expr(ie.a));
			return null;
		}
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||cast(FunctionDef)id.meaning) return null;
		auto t=cty(ty(e),e);
		if(t.kind!=K.array&&t.kind!=K.tuple) return null;
		immutable q=branch&&isQuantum(ty(e));
		auto key=local(id.meaning.getName,t,false,q);
		if(q) treeWrite(key);
		else if(!ownWrite(id.meaning.getName,t,true)) unsupported(e,"classical value written by a statement that runs once per branch");
		return key;
	}
	// Components that are read are not taken out of what they are components of: see `swapStmt`.
	int keptReads;
	bool makingClosure;
	// The components that the `with` blocks around have taken out of variables and not put back yet.
	Expression[] takenOut;
	Expression[] stillOut; // while they are put back: those that are not yet (see `traced`)
	bool takingOut;        // and while they are taken out: those that are already
	void putBack(Expression lhs){
		lhs=bare(lhs);
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) putBack(x); return; }
		if(!cast(IndexExp)lhs&&!cast(SliceExp)lhs) return;
		auto what=lhs.toString();
		stillOut=stillOut.filter!(c=>c.toString()!=what).array;
	}
	static Expression[] takenBy(Expression trans){
		Expression[] r;
		void rec(Expression x){
			if(auto ce=cast(CompoundExp)x){ foreach(y;ce.s) rec(y); return; }
			auto de=cast(DefineExp)x;
			if(!de) return;
			auto c=bare(de.e2);
			if(!cast(IndexExp)c&&!cast(SliceExp)c) return;
			Expression root=c;
			for(;;){
				if(auto ie=cast(IndexExp)root) root=ie.e;
				else if(auto se=cast(SliceExp)root) root=se.e;
				else break;
			}
			auto id=cast(Identifier)root;
			if(id&&id.meaning&&!cast(FunctionDef)id.meaning) r~=c;
		}
		rec(trans);
		return r;
	}
	static Identifier rootOf(Expression c){
		for(;;){
			if(auto ie=cast(IndexExp)c) c=ie.e;
			else if(auto se=cast(SliceExp)c) c=se.e;
			else break;
		}
		return cast(Identifier)c;
	}
	// (The shape of a function and the name of a variable that it holds -> the type that the value was made with.)
	Expression[string] printAs;
	// Whether two types are tuples, vectors and arrays of the same lengths, down to what is neither.
	static bool sameShape(Expression a,Expression b){
		a=unclassical(a); b=unclassical(b);
		if(!a||!b) return false;
		auto aa=cast(ArrayTy)a, ab=cast(ArrayTy)b;
		if(aa||ab) return aa&&ab&&sameShape(aa.next,ab.next);
		// (How many components, if that is written out, and the type of each.)
		static bool parts(Expression t,out size_t n,out Expression delegate(size_t) at){
			if(auto vt=cast(VectorTy)t){
				auto c=vt.num.asIntegerConstant();
				if(!c) return false;
				n=to!size_t(c.get());
				at=(size_t i)=>vt.next;
				return true;
			}
			if(auto tt=cast(TupleTy)t){ n=tt.length; at=(size_t i)=>tt.types[i]; return true; }
			return false;
		}
		size_t na,nb;
		Expression delegate(size_t) ca,cb;
		immutable pa=parts(a,na,ca), pb=parts(b,nb,cb);
		if(!pa&&!pb) return !cast(VectorTy)a&&!cast(VectorTy)b;
		if(!pa||!pb||na!=nb) return false;
		foreach(i;0..na) if(!sameShape(ca(i),cb(i))) return false;
		return true;
	}
	// Zeros of a type, also of classical numbers, as the simulator puts them where a component
	// of a captured variable is taken out (`dummyOfType` in qsim.d).
	string zerosOf(Expression type,Expression at){
		auto t=cty(type,at);
		auto u=unclassical(type);
		final switch(t.kind){
			case K.scalar,K.bits: return "0L";
			case K.big: return "Z(0L)";
			case K.wide: return "Z(0L)";
			case K.rat: return "Q(Z(0L))";
			case K.real_: return "slqFloat(Q(Z(0L)))";
			case K.cplx: return "slqComplex(X(R(Q(Z(0L)))))";
			case K.mod: return format("slqDummyMod(%s,%s)",modCode(t,at),t.star);
			case K.array:
				if(auto vt=cast(VectorTy)u) return format("slqFill(%s,%s)",sizeCode(vt.num),zerosOf(vt.next,at));
				return "null";
			case K.tuple:
				if(t.never||t.typeVal) break;
				if(!t.elems.length) return t.cname()~"()";
				if(auto tt=u.isTupleTy()) if(tt.length==t.elems.length){
					string[] fields;
					foreach(i;0..tt.length) fields~=zerosOf(tt[i],at);
					return t.cname()~"("~fields.join(",")~")";
				}
				if(auto vt=cast(VectorTy)u){
					string[] fields;
					foreach(i;0..t.elems.length) fields~=zerosOf(vt.next,at);
					return t.cname()~"("~fields.join(",")~")";
				}
				break;
			case K.fn,K.sum: break;
		}
		unsupported(at,"function that holds a variable a component of which is taken out, of this type");
		assert(0);
	}
	// What stands where a component is taken out, in the copy of the variable that a function
	// holds: zeros like a component beside it, if it is one of a vector or an array; else of its type.
	string holeValue(Expression c,Expression at){
		auto ie=cast(IndexExp)c;
		auto ct=cty(ty(c),c);
		if(ie){
			auto pu=unclassical(ty(ie.e));
			auto pt=cty(ty(ie.e),ie.e);
			// (A variable that was made as a vector and whose components got types of their own
			// since: a component beside the one that is taken out says what the zeros are.)
			if(auto pid=cast(Identifier)ie.e) if(pid.meaning) if(auto m=pid.meaning.getName in madeAs){
				auto mu=unclassical(*m);
				BigInt k;
				if((cast(VectorTy)mu||cast(ArrayTy)mu)&&pt.kind==K.tuple&&pt.elems.length>1&&constValue(ie.a,k)&&k>=0&&k<pt.elems.length){
					immutable j=k==0?1:0;
					keptReads++;
					scope(exit) keptReads--;
					auto whole=freshLocal(pt);
					line(whole~" = "~expr(ie.e)~";");
					return coerce(format("slqDummyLike(%s.f%s)",whole,j),pt.elems[j],ct,at);
				}
			}
			if((cast(VectorTy)pu||cast(ArrayTy)pu)&&!pu.isTupleTy()&&(pt.kind==K.array||(pt.kind==K.tuple&&pt.elems.length>1&&pt.elems.all!(x=>x.key()==pt.elems[0].key())))){
				keptReads++;
				scope(exit) keptReads--;
				auto parent=viewLocal(pt.kind==K.array?pt:CTy(K.array,0,false,[pt.elems[0]]));
				if(pt.kind==K.array) line(parent~" = "~expr(ie.e)~";");
				else{
					auto whole=freshLocal(pt);
					line(whole~" = "~expr(ie.e)~";");
					line(format("%s = (&%s.f0)[0..%s];",parent,whole,pt.elems.length));
				}
				BigInt k;
				string elemZeros="null";
				// (The zeros of its type, if there is no component beside it.)
				auto et=pt.kind==K.array?pt.elems[0]:pt.elems[0];
				auto tmp=freshLocal(et);
				line(format("if (%s.length > 1) %s = slqDummyLike(cast(%s)%s[(%s)==Z(0L)?1:0]);",parent,tmp,et.cname(),parent,exprAs(ie.a,CTy(K.big,0,true))));
				line(format("else %s = %s;",tmp,coerce(zerosOf(ty(c),at),ct,et,at)));
				return coerce(tmp,et,ct,at);
			}
		}
		return zerosOf(ty(c),at);
	}
	// The places that a component expression can name, each with how what
	// lies there is laid out: one place, or, where an index is computed and
	// the components of a tuple are laid out differently, one for each
	// component, each in its case of a switch over the index.
	void eachPlace(Expression e,void delegate(string,CTy) dg,void delegate(string,CTy,Expression) bitOf=null){
		if(auto ie=cast(IndexExp)e){
			auto tb=cty(ty(ie.e),ie.e);
			if(tb.kind!=K.array&&tb.kind!=K.tuple) unsupported(e,"component write target");
			eachPlace(ie.e,(string b,CTy bt){
				if(bitOf&&bt.word()){ bitOf(b,bt,ie.a); return; }
				if(bt.kind==K.array){ dg(format("slqRef(%s,%s)",b,expr(ie.a)),bt.elems[0]); return; }
				if(bt.kind!=K.tuple) unsupported(e,"component write target");
				BigInt k;
				if(constValue(ie.a,k)&&k>=0&&k<bt.elems.length){ dg(format("%s.f%s",b,k),bt.elems[cast(size_t)k.toLong()]); return; }
				if(bt.elems.length&&bt.elems.all!(x=>x.key()==bt.elems[0].key())){ dg(format("slqRef((&%s.f0)[0..%s],%s)",b,bt.elems.length,expr(ie.a)),bt.elems[0]); return; }
				auto i=format("t%s",tmpCounter++);
				locals[i]="long "~i~";";
				line(format("%s = (%s).toLong();",i,exprAs(ie.a,CTy(K.big,0,true))));
				line(format("switch (%s) {",i)); indent++;
				foreach(j,et;bt.elems){
					line(format("case %s: {",j)); indent++;
					dg(format("%s.f%s",b,j),et);
					line("break;");
					indent--; line("}");
				}
				line("default: slqFail(\"index out of bounds\");");
				indent--; line("}");
			});
			return;
		}
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||cast(FunctionDef)id.meaning) unsupported(e,"component write target");
		auto t=cty(ty(e),e);
		if(t.kind!=K.array&&t.kind!=K.tuple) unsupported(e,"component write target");
		immutable q=branch&&isQuantum(ty(e));
		auto key=local(id.meaning.getName,t,false,q);
		if(q) treeWrite(key);
		else if(!ownWrite(id.meaning.getName,t,true)) unsupported(e,"classical value written by a statement that runs once per branch");
		dg(key,t);
	}
	// A component of what a pointer points to is written: of an array, a
	// tuple (where the index is computed, of the component that it names), or
	// a bit of a word.
	void writeAt(string p,CTy tb,Expression index,string value,CTy vt,Expression lhs){
		BigInt k;
		if(tb.kind==K.array) line(format("slqSet(*%s,%s,%s);",p,expr(index),coerce(value,vt,tb.elems[0],lhs)));
		else if(tb.kind==K.tuple&&constValue(index,k)&&k>=0&&k<tb.elems.length) line(format("(*%s).f%s = %s;",p,k,coerce(value,vt,tb.elems[cast(size_t)k.toLong()],lhs)));
		else if(tb.kind==K.tuple&&tb.elems.length&&tb.elems.all!(x=>x.key()==tb.elems[0].key())) line(format("slqSet((&(*%s).f0)[0..%s],%s,%s);",p,tb.elems.length,expr(index),coerce(value,vt,tb.elems[0],lhs)));
		else if(tb.kind==K.tuple&&tb.elems.length){
			auto v=freshLocal(vt),i=format("t%s",tmpCounter++);
			locals[i]="long "~i~";";
			line(v~" = "~value~";");
			line(format("%s = (%s).toLong();",i,exprAs(index,CTy(K.big,0,true))));
			line(format("switch (%s) {",i)); indent++;
			foreach(j,et;tb.elems){
				line(format("case %s: {",j)); indent++;
				auto cv=coerce(v,vt,et,lhs);
				line(format("(*%s).f%s = %s; break;",p,j,cv));
				indent--; line("}");
			}
			line("default: slqFail(\"index out of bounds\");");
			indent--; line("}");
		}
		else if(tb.word()){ auto i=indexCode(index); line(format("*%s = %s;",p,withBit("*"~p,tb,index,i,vt.word()?value:coerce(value,vt,CTy.bit(),lhs)))); }
		else if(tb.kind==K.wide) line(format("*%s = slqSetBitZ(*%s,%s,%s,%s,%s);",p,p,expr(index),vt.word()?value:coerce(value,vt,CTy.bit(),lhs),widthCode(tb,lhs),tb.signed));
		else unsupported(lhs,"component write target");
	}
	// A classical variable of the function, in a per-row statement that has
	// not made it its own (see `kernelClassical`): it can only be read there.
	bool outer(string key){ return kernel!is null&&key in enclosing&&key !in locals; }
	// A per-row statement changes part of what a column holds: the runtime has
	// to know that the column is written, as its rows may not stay in order.
	void writes(Expression base){
		if(!branch||kernel is null) return;
		if(auto l=cast(void*)base in lifted){ if(l.column) kernelWrites[l.code]=true; return; }
		if(isColumn(base)) kernelWrites[columnOf(base)]=true;
	}
	// A classical variable of the function is about to be updated in a
	// statement that runs once per row (`with { a:=xs[k]; } do { j-=1;
	// a:=X(a); }`): every row makes the same of what it was, and has a
	// variable of its own for that (see `kernelClassical`; with storage of its
	// own, if a component is written). False where only some rows run the
	// statement.
	bool ownWrite(string name,CTy t,bool component=false){
		if(!outer(slotKey(name,t))) return true;
		if(mask!="null"||declaring) return false;
		local(name,t,true);
		if(component&&stored(t)) kernelClassical[slotKey(name,t)].copied=true;
		return true;
	}
	// A variable is about to be written as the quantum variable that it is
	// from here on. It can still be a classical one: of the function, whose
	// column then starts with what it holds, or one that this statement
	// defined, whose value goes to the column here. False if it is neither.
	bool turnsQuantum(string name,CTy t){
		auto key=slotKey(name,t);
		if(kernel!is null) if(auto k=name in kernelNowClassical) if(*k==key){
			kernelNowClassical.remove(name);
			writeLocal(name,t,true,key);
			quantumBorn[name]=true;
			return true;
		}
		if(kernel!is null&&key in enclosing){
			// (An integer of a width that is computed: as the column has it.)
			kernelTurns[column(name,t)]=t.kind==K.wide?format("slqWideRaw(%s,%s)",key,t.signed):key;
			quantumBorn[name]=true;
			return true;
		}
		return (name in quantumBorn)!is null;
	}
	string tempColumn(){
		auto key=format("qt%s",kernelCounter++);
		columns[key]="local";
		return key;
	}
	string columnOf(Expression e){
		if(auto l=cast(void*)e in lifted) if(l.column) return l.code;
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||cast(FunctionDef)id.meaning||!isQuantum(ty(e))) unsupported(e,"quantum operand that is not a variable");
		return column(id.meaning.getName,cty(ty(e),e));
	}
	// A quantum variable of the function: one that is a column, or one of
	// more than one column (an array, a tuple).
	bool isQVar(Expression e){
		auto id=cast(Identifier)e;
		if(!id||!id.meaning) return false;
		if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) return false;
		if(cast(FunctionDef)id.meaning||(e.type&&isFunTy(ty(e)))) return heldFunction(e) !is null;
		return isQuantum(ty(e));
	}
	// A function that holds quantum variables is, in a function that works on
	// a superposition, a quantum variable itself: what it holds is laid out
	// like a tuple (see `qrep`). The name of a function that takes what it
	// uses where it is named is no such variable.
	bool fnQ(CTy t){ return t.kind==K.fn&&holdsQuantum(shapeList[t.fn]); }
	Shape heldFunction(Expression e){
		if(!branch) return null;
		// (One of several functions as one of them, and one that was computed for the statement.)
		if(auto ae=cast(AltExp)e){
			auto s=heldFunction(ae.f);
			if(!s||!s.isSet||ae.k>=s.alts.length) return null;
			return holdsQuantum(s.alts[ae.k])?s.alts[ae.k]:null;
		}
		if(auto he=cast(HeldExp)e){
			auto l=cast(void*)he.owner.held in lifted;
			return l&&l.tree&&fnQ(l.t)?shapeList[l.t.fn]:null;
		}
		auto id=cast(Identifier)e;
		if(!id||!id.meaning||id.lazyCapture) return null;
		// (A function of a classical type holds values, whatever it was made with: one that was measured, say.)
		if(e.type&&!isQuantum(ty(e))) return null;
		if(!e.type) if(auto mfd=cast(FunctionDef)id.meaning) if(mfd.ftype&&!isQuantum(mfd.ftype)) return null;
		Shape s;
		try s=shapeOf(e); catch(Exception){ return null; }
		return s&&holdsQuantum(s)?s:null;
	}
	bool isColumn(Expression e){
		if(!isQVar(e)) return false;
		try return columnar(cty(ty(e),e)); catch(Exception){ return false; }
	}
	// (Also a function that was computed for the statement, and one of several functions as one of them.)
	bool isTree(Expression e){ return cast(AltExp)e||cast(HeldExp)e?heldFunction(e)!is null:isQVar(e)&&!isColumn(e); }

	// ---- Quantum variables of more than one column ----
	// A quantum array or tuple is held as its values are laid out, with a
	// column where a value has a word (see the runtime, "Variables of more
	// than one column"): the D type of what holds it follows from the type of
	// its values alone. In a statement per row such a variable is a value of
	// that statement, read from the columns at the start of a row and written
	// back at its end.
	string[string] trees;    // per function: what holds such a variable -> its D type
	bool[string] treeDefined; // those that have been given a variable as a whole
	bool[string] lent;       // those that the function was handed to read only
	bool[string] treeKeys;   // every name that `events` has seen for such a variable
	string qrep(CTy t){
		final switch(t.kind){
			case K.scalar,K.bits,K.mod: return "Col";
			case K.wide: return t.signed?"QS":"QU";
			case K.big,K.rat,K.real_,K.cplx: return t.cname();
			case K.fn:
				// What a function holds, laid out like a tuple.
				if(!fnQ(t)) return t.cname();
				auto fn="QC"~to!string(t.fn);
				if(fn !in structSeen){
					structSeen[fn]=true;
					auto sh=shapeList[t.fn];
					auto d="struct "~fn~" { enum qTuple=true;";
					if(sh.isSet){
						// One of several functions: which it is, is classical; what that one holds, in columns.
						fieldsOf(sh);
						immutable box=(sh.id in boxed)!is null;
						d~=" enum qSum=true; int tag=-1;";
						foreach(i,a;sh.alts) d~=" "~qrep(fnTy(a))~(box?"*":"")~" c"~to!string(i)~";";
					}else foreach(i,f;fieldsOf(sh)) d~=" "~qrep(f.t)~" f"~to!string(i)~";";
					structDecls~=d~" }";
				}
				return fn;
			case K.array: return qrep(t.elems[0])~"[]";
			case K.tuple,K.sum:
				// (A type as a value is classical: kept once.)
				if(t.typeVal) return t.cname();
				auto n="Q"~t.tupleName();
				if(n !in structSeen){
					structSeen[n]=true;
					auto d="struct "~n~" { enum qTuple=true;";
					// (Which of its types a value has is classical; it has columns for that type.)
					if(t.kind==K.sum) d~=" enum qSum=true; int tag=-1;";
					foreach(i,e;t.elems) d~=" "~qrep(e)~" f"~to!string(i)~";";
					structDecls~=d~" }";
				}
				return n;
		}
	}
	// Whether values of the type are laid out the same way whatever they
	// are: words only, at places that the type gives.
	static bool rigid(CTy t){
		if(columnar(t)) return true;
		return t.kind==K.tuple&&t.elems.all!(x=>rigid(x));
	}
	static bool flat(CTy t){ return t.kind==K.array?rigid(t.elems[0]):rigid(t); }
	static bool hasArrays(CTy t){ return t.kind==K.array||t.elems.any!(x=>hasArrays(x)); }
	static bool nested(CTy t){ return t.kind==K.array&&hasArrays(t.elems[0])||t.elems.any!(x=>nested(x)); }
	static string treeKey(string name,CTy t){ return "q"~slotKey(name,t); }
	string tree(string name,CTy t){
		auto key=treeKey(name,t);
		if(key !in trees) trees[key]=qrep(t);
		return key;
	}
	string tempTree(CTy t){
		auto key=format("qa%s",kernelCounter++);
		trees[key]=qrep(t);
		treeDefined[key]=true;
		return key;
	}
	string treeOf(Expression e){
		if(auto l=cast(void*)e in lifted) if(l.tree) return l.code;
		if(auto he=cast(HeldExp)e) return treeOf(he.owner.held);
		if(auto ae=cast(AltExp)e){
			// (A function that can hold another one of the same kind keeps it apart.)
			auto s=heldFunction(ae.f);
			return s&&s.isSet?altOf(s,treeOf(ae.f),ae.k):format("%s.c%s",treeOf(ae.f),ae.k);
		}
		auto id=cast(Identifier)e;
		if(!id||!isTree(e)) unsupported(e,"quantum operand that is not a variable");
		return tree(id.meaning.getName,cty(ty(e),e));
	}
	// What a per-row statement does with such a variable: reads it, defines
	// it as a whole, writes a component of it.
	static struct TreeUse{ string var; CTy t; bool read, defined, written, gone; }
	TreeUse[string] kernelTrees; // the value in the statement -> what it is of
	string[string] kernelTreeTurns; // what holds a variable that may still be a classical one -> that variable
	string treeLocal(string var,string key,CTy t,bool define){
		enforce(kernel !is null,"slq2d: internal error: a quantum array or tuple outside a per-row statement");
		if(key !in kernelTrees){
			kernelTrees[key]=TreeUse(var,t);
			// A classical array or tuple that gets a quantum component is a
			// quantum variable from then on, with what it held in every row.
			if(!define&&key in enclosing) kernelTreeTurns[var]=key;
			locals[key]=t.cname()~" "~key~"; "~t.cname()~" b"~key~"; bool w"~key~", o"~key~";";
		}
		auto u=key in kernelTrees;
		// What holds a variable is there once the variable was defined as a
		// whole, or handed over, in this layout. A variable that continues
		// in another layout (a component of a tuple that is given a value
		// of another type) would have to be moved there first.
		if(define) treeDefined[var]=true;
		else if(var !in treeDefined&&var !in kernelTreeTurns) throw new Exception("slq2d: unsupported change of the layout of a quantum variable by a component that is written");
		if(define){
			u.defined=true; u.written=true; u.gone=false;
			// (Its own value from here on: not the one that the row started with.)
			line(format("w%s = true; o%s = false;",key,key));
		}else if(!u.defined) u.read=true;
		return key;
	}
	// A component that is written back can give its variable another type:
	// `(𝔹^2) × (!𝔹^1)` whose components change places is a `(𝔹^2)^2` and
	// then a `(!𝔹^1) × (𝔹^2)`; a tuple of classical vectors of which one
	// gets a qubit appended is an array of arrays of qubits. In a function
	// that works on a superposition the variable is held in the layout of
	// the new type from there on, and its value moves there in the statement
	// that writes the component, row by row. Where the indices down to the
	// component are constants, the component itself does not move: its new
	// type may be one that its old value cannot be converted to, and it is
	// written next anyway. (The type before is the one that the frontend
	// gives the variable where the statement took the component out, or
	// where it wrote the component before.)
	Expression[void*] priorType; // the variable in a component that is written back -> its type before that
	// Whether a statement writes a component of a classical variable, or
	// updates a classical variable in place.
	bool writesClassicalComponent(Expression e){
		bool r=false;
		static Identifier baseOf(Expression x){
			bool component=false;
			for(;;){
				if(auto ie=cast(IndexExp)x){ x=ie.e; component=true; }
				else if(auto se=cast(SliceExp)x){ x=se.e; component=true; }
				else if(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
				else break;
			}
			return component?cast(Identifier)x:null;
		}
		void target(Expression lhs){
			if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) target(x); return; }
			if(auto b=baseOf(lhs)) if(b.type&&!isQuantum(ty(b))) r=true;
		}
		walk(e,(x){
			if(auto de=cast(DefineExp)x) target(de.e1);
			else if(auto ae=cast(AAssignExp)x) target(ae.e1);
		});
		return r;
	}
	// The reads of components that a `with` starts with can give what they
	// read from another type: a tuple that is sliced at bounds that are
	// computed is a vector from there on. The frontend records that with
	// the read; the value moves to where a value of the new type is kept.
	void promoteReads(Expression trans){
		if(kernel !is null) return;
		walk(trans,(x){
			AAssignExp.Replacement[] reps;
			if(auto ie=cast(IndexExp)x) reps=ie.replacements;
			else if(auto se=cast(SliceExp)x) reps=se.replacements;
			foreach(r;reps){
				auto was=cast(VarDecl)r.previous, now=cast(VarDecl)r.new_;
				if(!was||!now||!was.vtype||!now.vtype) continue;
				auto from=vty(was), to=vty(now);
				if(holdsFunctions(from)||holdsFunctions(to)) continue;
				auto f=cty(from,x), t=cty(to,x);
				if(slotClass(f)==slotClass(t)) continue;
				convertVariable(was.getName,from,to,f,t,x,false);
			}
		});
	}
	void notePrior(WithExp we){
		Expression[string] cur;
		static Identifier baseOf(Expression x){
			if(!cast(IndexExp)x&&!cast(SliceExp)x) return null;
			for(;;){
				if(auto ie=cast(IndexExp)x) x=ie.e;
				else if(auto se=cast(SliceExp)x) x=se.e;
				else break;
			}
			auto id=cast(Identifier)x;
			return id&&id.meaning&&!cast(FunctionDef)id.meaning?id:null;
		}
		void taken(Expression x){
			if(auto ce=cast(CompoundExp)x){ foreach(y;ce.s) taken(y); return; }
			if(auto de=cast(DefineExp)x) if(auto b=baseOf(de.e2)) if(b.meaning.getName !in cur&&b.type) cur[b.meaning.getName]=ty(b);
		}
		void back(Expression x){
			if(auto ce=cast(CompoundExp)x){ foreach(y;ce.s) back(y); return; }
			Expression lhs;
			if(auto de=cast(DefineExp)x) lhs=de.e1;
			else if(auto ae=cast(AssignExp)x) lhs=ae.e1;
			if(auto b=baseOf(lhs)) if(b.type){
				if(auto was=b.meaning.getName in cur) priorType[cast(void*)b]=*was;
				cur[b.meaning.getName]=ty(b);
			}
		}
		taken(we.trans);
		back(we.itrans);
	}
	// (`path`: from the variable down, the components that the statement is
	// about to write, as ranges of constant indices; `whole`: down to them.)
	string relayout(string code,CTy f,CTy t,long[2][] path,bool whole,Expression at){
		if(f.key()==t.key()) return code;
		if(!path.length) return whole?"("~t.cname()~").init":coerce(code,f,t,at);
		// (An array whose components all get another type: that type is one that each of them converts to.)
		if(f.kind==K.array&&t.kind==K.array) return coerce(code,f,t,at);
		immutable aggregates=(f.kind==K.tuple||f.kind==K.array||f.kind==K.bits)&&(t.kind==K.tuple||t.kind==K.array||t.kind==K.bits);
		immutable n=t.kind==K.tuple?t.elems.length:t.kind==K.bits?t.bits:f.kind==K.tuple?f.elems.length:f.kind==K.bits?f.bits:size_t.max;
		if(!aggregates||n==size_t.max||path[0][1]>n||(f.kind==K.tuple&&f.elems.length!=n)||(f.kind==K.bits&&f.bits!=n))
			unsupported(at,"change of the layout of a variable by a component that is written");
		string[] parts;
		foreach(j;0..n){
			auto fj=f.kind==K.tuple?f.elems[j]:f.kind==K.bits?CTy.bit():f.elems[0];
			auto tj=t.kind==K.tuple?t.elems[j]:t.kind==K.bits?CTy.bit():t.elems[0];
			auto cj=f.kind==K.tuple?format("%s.f%s",code,j):f.kind==K.bits?format("slqBit(%s,%s,%s)",code,j,f.bits):format("%s[%s]",code,j);
			if(j<path[0][0]||j>=path[0][1]) parts~=coerce(cj,fj,tj,at);
			else if(path.length==1) parts~=whole?"("~tj.cname()~").init":coerce(cj,fj,tj,at);
			else parts~=relayout(cj,fj,tj,path[1..$],whole,at);
		}
		if(t.kind==K.bits){
			string[] bits;
			foreach(j,c;parts) bits~=format("(cast(long)((cast(ulong)(%s)&1)<<%s))",c,j);
			return bits.length?"("~bits.join("|")~")":"0L";
		}
		return t.kind==K.tuple?t.cname()~"("~parts.join(",")~")":"["~parts.join(",")~"]";
	}
	void relaid(Expression lhs){
		Expression[] chain;
		Expression x=lhs;
		for(;;){
			if(auto ie=cast(IndexExp)x){ chain~=x; x=ie.e; }
			else if(auto se=cast(SliceExp)x){ chain~=x; x=se.e; }
			else break;
		}
		auto base=cast(Identifier)x;
		if(!base||!base.meaning) return;
		long[2][] path;
		bool whole=true;
		foreach_reverse(i,c;chain){
			BigInt k, k2;
			if(auto ie=cast(IndexExp)c){
				if(constValue(ie.a,k)&&k>=0&&k<int.max){ path~=[k.toLong(),k.toLong()+1]; continue; }
			}else if(auto se=cast(SliceExp)c){
				if(i==0&&constValue(se.l,k)&&constValue(se.r,k2)&&k>=0&&k<=k2&&k2<int.max){ path~=[k.toLong(),k2.toLong()]; continue; }
			}
			whole=false;
			break;
		}
		// A variable that holds functions holds, from here on, what its new
		// declaration holds (see `bindComponent`): the value moves to where
		// that is kept, and the component is written there.
		{
			Declaration was=null, now=null;
			if(auto nd=base.meaning in replaced){ was=base.meaning; now=*nd; }
			else if(auto pd=base.meaning in replacedFrom){ was=*pd; now=base.meaning; }
			if(was&&now) if(auto nt=typeForDecl(now)) if(holdsFunctions(rt(nt))){
				auto ot=typeForDecl(was);
				CTy ff,tt;
				// (`(a[0],a[1]):=(a[1],a[0])` writes one component after the other: the first moved the variable.)
				if(auto m=was in moved) if(*m is now){ layoutOf[was]=now; return; }
				if(!ot||!declCTy(now,rt(nt),tt)||!declCTy(was,rt(ot),ff)) unsupported(lhs,"component of a variable that holds functions that are not known");
				layoutOf[was]=now;
				moved[was]=now;
				if(ff.key()==tt.key()) return;
				auto vname=base.meaning.getName;
				immutable fq=branch&&isQuantum(rt(ot)), tq=branch&&isQuantum(rt(nt));
				if(fq||tq){ moveTree(lhs,vname,ff,tt,fq,tq,path,whole); return; }
				auto fk=slotKey(vname,ff);
				if(fk !in locals&&fk !in enclosing) return;
				auto v=relayout(local(vname,ff,false),ff,tt,path,whole,lhs);
				line(local(vname,tt,true)~" = "~v~";");
				return;
			}
		}
		auto prior=cast(void*)base in priorType;
		if(!prior){
			// An assignment to components that gives the variable another type (`t[k..3]=…` for a
			// `t:!ℕ×!𝔹×!ℕ`): a classical variable moves from where it is kept to where a value
			// of the new type is kept.
			if(!base.type||(branch&&isQuantum(ty(base)))||kernel !is null) return;
			auto nm=base.meaning.getName;
			auto nt=cty(ty(base),base);
			auto o=nm in holds;
			if(!o||slotClass(*o)==slotClass(nt)||o.kind!=K.tuple||nt.kind!=K.tuple||o.elems.length!=nt.elems.length) return;
			auto ok=slotKey(nm,*o);
			if(ok !in locals&&ok !in enclosing) return;
			auto ot=*o;
			auto v=relayout(local(nm,ot,false),ot,nt,path,whole,lhs);
			line(local(nm,nt,true)~" = "~v~";");
			return;
		}
		auto name=base.meaning.getName;
		auto t=cty(ty(base),base), f=cty(*prior,base);
		immutable fq=branch&&isQuantum(*prior), tq=branch&&isQuantum(ty(base));
		if(!fq&&!tq){
			// A classical variable, or any variable of a function that runs
			// once per basis state: it moves to where a value of the new
			// type is kept, if that is somewhere else.
			if(slotClass(f)==slotClass(t)) return;
			auto fk=slotKey(name,f);
			if(fk !in locals&&fk !in enclosing) return;
			auto v=relayout(local(name,f,false),f,t,path,whole,lhs);
			line(local(name,t,true)~" = "~v~";");
			return;
		}
		if(fq&&!tq&&columnar(f)){
			// A vector of qubits whose last qubit got a classical value is a
			// classical vector again: the same in every row, and no column.
			if(columnar(t)&&t.kind!=K.mod&&t.kind!=K.wide&&f.kind!=K.mod&&f.kind!=K.wide){
				if(kernel is null){ kernelBlock((){ relaid(lhs); }); return; }
				if(mask!="null") unsupported(lhs,"quantum variable that is classical again under a quantum condition");
				auto col=column(name,f);
				auto was=readLocal(name,f,true);
				line(local(name,t,true,false)~" = "~coerce(was,f,t,lhs)~";");
				kernelAfter~=col~".live=false;";
			}
			return;
		}
		moveTree(lhs,name,f,t,fq,tq,path,whole);
	}
	// The same of a quantum variable that is held in several columns, before or after.
	void moveTree(Expression lhs,string name,CTy f,CTy t,bool fq,bool tq,long[2][] path,bool whole){
		// (What is a column before or after is not such a variable.)
		if((tq&&columnar(t))||(fq&&columnar(f))) return;
		if(fq==tq&&slotClass(f)==slotClass(t)) return;
		if(kernel is null){
			// (A statement on classical values alone: the rows are asked what the variable held.)
			if(fq&&!tq) kernelBlock((){ relaid(lhs); });
			return;
		}
		auto var=tq?tree(name,t):null, key=slotKey(name,t);
		string old;
		if(fq){
			auto ovar=tree(name,f), okey=slotKey(name,f);
			if(ovar in lent) unsupported(lhs,"change of the layout of a quantum variable that is only lent");
			if(mask!="null") unsupported(lhs,"change of the layout of a quantum variable under a quantum condition");
			old=treeLocal(ovar,okey,f,false);
			kernelTrees[okey].gone=true;
		}else{
			// A classical variable: what it holds is the same in every row.
			old=slotKey(name,f);
			if(old !in enclosing) return;
			if(mask!="null") unsupported(lhs,"change of the layout of a variable under a quantum condition");
		}
		auto v=relayout(old,f,t,path,whole,lhs);
		// With every component classical, the variable is a classical one
		// again: what it holds is the same in every row.
		if(!tq){ line(local(name,t,true,false)~" = "~v~";"); return; }
		line(treeLocal(var,key,t,true)~" = "~v~";");
	}
	// A component of the value is about to be written where it lies: the
	// value must not share its storage with anything else then. (And it has to
	// be written back: also in a row that does not get to where the statement
	// defines the variable as a whole, in another block of a conditional.)
	void treeWrite(string key){
		auto u=key in kernelTrees;
		if(!u) return;
		u.written=true;
		line(format("if(!o%s){ %s = slqDup(%s); o%s = true; } w%s = true;",key,key,key,key,key));
	}

	// An effect inside a larger expression (a gate, a measurement, a call into
	// a superposition) is performed first, into a temporary that then stands
	// for the node. The same table holds classical operands that are computed
	// once, ahead of a statement that runs per row.
	static struct Lifted{ string code; bool column; CTy t; bool tree; }
	Lifted[void*] lifted;
	// As `walk`, but what has been lifted is a leaf.
	void walkLive(Expression e,scope void delegate(Expression) visit){
		if(!e) return;
		if(auto ls=loweredReverse(e)){ foreach(x;ls) walkLive(x,visit); return; }
		if(cast(void*)e !in lifted) if(auto ce=cast(CallExp)e) if(auto d=dispatch(ce)){ walkLive(d,visit); return; }
		visit(e);
		if(cast(void*)e in lifted) return;
		// (Which of several functions a value is, is classical, also if they hold quantum variables.)
		if(auto te=cast(TagExp)e) if(heldFunction(te.f)) return;
		if(auto we=cast(WithExp)e){ walkLive(we.trans,visit); walkLive(we.bdy,visit); walkLive(we.itrans,visit); return; }
		if(auto ta=cast(TypeAnnotationExp)e) if(hasTypeAlready(ta)){ walkLive(ta.e,visit); return; }
		foreach(x;e.components) walkLive(x,visit);
	}
	bool any(Expression e,scope bool delegate(Expression) test){
		bool found=false;
		walkLive(e,(x){ if(!found&&test(x)) found=true; });
		return found;
	}
	bool mentionsQuantum(Expression e){
		return any(e,(x){
			if(auto l=cast(void*)x in lifted) return l.column||l.tree;
			return isQVar(x)||cast(HeldExp)x&&heldFunction(x);
		});
	}
	// 1: a gate, 2: a measurement, 3: a call into a superposition, 4: a comprehension that makes such calls, 5: `print`, `exit` or `dump`.
	int effectOf(Expression x){
		if(cast(void*)x in lifted) return 0;
		if(auto vfe=cast(VectorForExp)x) return vfe.fd&&needsBranch(instanceOf(vfe.fd))?4:0;
		auto ce=cast(CallExp)x;
		if(!ce) return 0;
		// (A gate, a measurement or a call that is handed what cannot be never happens.)
		if(ce.arg&&ce.arg.type&&cast(BottomTy)unclassical(ty(ce.arg))) return 0;
		// (One of several functions: a conditional value, not an effect of its own.)
		if(dispatch(ce)) return 0;
		auto t=target(ce);
		if(!t.fd||preludeTemplate(ce,t)) return 0;
		if(gateName(t.fd)) return 1;
		if(measures(t.fd)) return 2;
		if(dumps(t.fd)||hasGates&&says(t.fd)) return 5;
		return t.inst&&needsBranch(t.inst)?3:0;
	}
	bool hasEffect(Expression e){ return any(e,x=>effectOf(x)!=0||steps(x)); }
	// Statements inside it, each of which prints the state (see `trace`).
	bool steps(Expression x){
		if(!tracing||cast(void*)x in lifted) return false;
		if(auto le=cast(LetExp)x) return le.s&&le.s.s.length;
		if(auto ie=cast(IteExp)x) return (!ie.type||isUnit(ie.type))&&(ie.then&&ie.then.s.length||ie.othw&&ie.othw.s.length);
		return cast(ForExp)x||cast(WhileExp)x||cast(DoWhileExp)x||cast(RepeatExp)x||cast(WithExp)x;
	}
	bool tracing(){ return trace&&branch&&kernel is null&&!untraced&&!quiet(frameFunction()); }
	int untraced; // the statements that are being translated are not the program's
	// Whether a `&&` or `||` has statements in its right operand that only run
	// if the left one, which is classical, does not decide.
	bool guards(Expression e){
		if(!(cast(AndThenExp)e||cast(OrElseExp)e)||cast(void*)e in lifted) return false;
		auto be=cast(ABinaryExp)e;
		return !isQuantum(ty(be.e1))&&any(be.e2,x=>cast(LetExp)x&&cast(void*)x !in lifted);
	}
	// What has to be done before the expression can be computed row by row:
	// an effect, or a `forget` in the middle of it, which is a statement.
	bool unlifted(Expression e){ return any(e,x=>effectOf(x)!=0||(cast(ForgetExp)x&&cast(void*)x !in lifted)||guards(x)||steps(x)); }
	// A gate, measurement, forget or return of its own, as opposed to through a call.
	bool direct(Expression e){
		bool bad(Expression x){
			if(cast(void*)x in lifted) return false;
			if(cast(ForgetExp)x||cast(ReturnExp)x||steps(x)) return true;
			auto k=effectOf(x);
			return k==1||k==2||k==5;
		}
		return any(e,x=>bad(x));
	}
	// No gate, measurement, forget or return inside: can run row by row.
	bool rowwise(Expression e){
		return !any(e,x=>cast(void*)x !in lifted&&(cast(ForgetExp)x||cast(ReturnExp)x||effectOf(x)!=0||steps(x)));
	}
	string freshLocal(CTy t){
		auto tmp=format("t%s",tmpCounter++);
		locals[tmp]=t.cname()~" "~tmp~";";
		return tmp;
	}
	// What is computed once for what follows, in a function that works on a
	// superposition: a value, or, for a function that holds quantum
	// variables, columns.
	void hold(HoldExp ho){
		lift(ho.held);
		auto ht=cty(ty(ho.held),ho.held);
		if(isQuantum(ty(ho.held))&&mentionsQuantum(ho.held)){
			bool picked=false;
			walkLive(ho.held,(x){ if(auto ie=cast(IndexExp)x) if(isQuantum(ty(ie.a))) picked=true; });
			if(picked&&ht.kind==K.fn) unsupported(ho,"call of one of several functions that a quantum value picks");
			if(fnQ(ht)){ if(cast(void*)ho.held !in lifted) materialiseAs(ho.held,ht); return; }
			if(ht.kind!=K.fn){
				// An argument: it is computed into columns of its own, which are used up by the call that is made.
				Lifted l;
				if(auto have=cast(void*)ho.held in lifted) l=*have;
				else if(columnar(ht)){ l=Lifted(tempColumn(),true,ht); intoColumn(l.code,ho.held,ht); }
				else{ l=Lifted(tempTree(ht),false,ht,true); intoTree(l.code,ho.held,ht); }
				walk(ho.body,(x){ if(auto he=cast(HeldExp)x) if(he.owner is ho) lifted[cast(void*)he]=l; });
				return;
			}
			// (A function that holds nothing quantum, out of a variable of a quantum type: the same in every row.)
			auto same=freshLocal(ht);
			kernelBlock((){
				kernelProbes=true; kernelAnyRow=true;
				line("if(qProbing) "~same~" = slqDup("~expr(ho.held)~");");
			});
			flags(ho.held);
			heldCode[cast(void*)ho]=same;
			return;
		}
		auto tmp=freshLocal(ht);
		line(tmp~" = "~expr(ho.held)~";");
		heldCode[cast(void*)ho]=tmp;
	}
	// Performs the effects inside `e`, in evaluation order. Afterwards `e`
	// can be computed row by row, or once if nothing in it is quantum.
	void lift(Expression e){
		if(!branch||kernel!is null||e is null) return;
		if(cast(void*)e in lifted||!unlifted(e)) return;
		if(auto dce=cast(CallExp)e) if(auto d=dispatch(dce)){
			lift(d);
			if(auto l=cast(void*)d in lifted) lifted[cast(void*)e]=*l;
			return;
		}
		if(auto ho=cast(HoldExp)e){
			// What is held is computed, with its effects, before what follows it.
			hold(ho);
			lift(ho.body);
			if(auto l=cast(void*)ho.body in lifted) lifted[cast(void*)e]=*l;
			else if(isQuantum(ty(ho.body))&&mentionsQuantum(ho.body)){
				materialise(ho.body);
				lifted[cast(void*)e]=lifted[cast(void*)ho.body];
			}else{
				// (Nothing in it had an effect after all: it is computed where it is used, with what was held.)
				auto bt=cty(ty(ho.body),ho.body);
				lifted[cast(void*)e]=Lifted(expr(ho.body),false,bt);
			}
			return;
		}
		if(auto fe=cast(ForgetExp)e){
			// `forget` where a value is asked for: it is done, and gives `()`.
			bstmt(fe);
			auto ft=cty(ty(e),e);
			lifted[cast(void*)e]=Lifted(ft.cname()~"()",false,ft);
			return;
		}
		if(auto ie=cast(IteExp)e){ liftIte(ie); return; }
		if(cast(AndThenExp)e||cast(OrElseExp)e){
			auto x=cast(ABinaryExp)e;
			immutable and=cast(AndThenExp)e!is null;
			// A quantum result is in a column: the right operand, or what the left one decides.
			void right(string dst){ intoColumn(dst,x.e2,cty(ty(e),e)); }
			void left(string dst){ kernelBlock((){ kernelWrites[dst]=true; line(format("%s.v[qi] = %s;",dst,and?0:1)); }); line(dst~".live=true;"); }
			if(isQuantum(ty(x.e1))&&hasEffect(x.e2)){
				// The right operand is a block of the condition that the left one is.
				if(mask!="null") unsupported(e,"effect in the right operand of && or || under a quantum condition");
				auto dst=tempColumn();
				if(and) apartBlocks(x.e1,(){ right(dst); },(){ left(dst); }); else apartBlocks(x.e1,(){ left(dst); },(){ right(dst); });
				lifted[cast(void*)e]=Lifted(dst,true,cty(ty(e),e));
				return;
			}
			if(!isQuantum(ty(x.e1))&&(hasEffect(x.e2)||guards(e))){
				// The effects of the right operand happen only if it is evaluated.
				lift(x.e1);
				if(isQuantum(ty(x.e2))){
					auto dst=tempColumn();
					line("if ("~truth(expr(x.e1),x.e1)~") {"); indent++;
					immutable before=failed;
					if(and) right(dst); else left(dst);
					indent--; line("} else {"); indent++;
					if(and) left(dst); else right(dst);
					indent--; line("}");
					failed=before;
					lifted[cast(void*)e]=Lifted(dst,true,cty(ty(e),e));
					return;
				}
				auto t=CTy.bit();
				auto tmp=freshLocal(t);
				line(tmp~" = ("~truth(expr(x.e1),x.e1)~")!=0;");
				line("if ("~(and?"":"!")~tmp~") {"); indent++;
				immutable before=failed;
				lift(x.e2);
				line(tmp~" = ("~truth(expr(x.e2),x.e2)~")!=0;"); indent--;
				failed=before;
				line("}");
				lifted[cast(void*)e]=Lifted(tmp,false,t);
				return;
			}
		}
		if(auto le=cast(LetExp)e){
			// The statements of the block as they stand, then its value:
			// a variable of the block is taken as the column that it is.
			if(le.s.blscope_) foreach(d;le.s.blscope_.forgottenVarsOnEntry) if(auto fkey=declColumn(d)){ line(ended(fkey)); line("qCheckDistinct();"); }
			foreach(x;le.s.s){ traced(x); stmt(x); if(failed) return; }
			auto t=cty(ty(e),e);
			auto key=cast(void*)e;
			lift(le.e);
			hoistOnce(le.e);
			auto v=bare(le.e);
			auto vid=cast(Identifier)v;
			// (As a value of a union it needs a witness, which can be a variable of the block.)
			if(pairs(t)&&mentionsQuantum(le.e)&&!sameLayout(ty(le.e),le.e,t)){
				if(!rowwise(le.e)) unsupported(e,"gate or measurement inside a block that is a value");
				auto held=tempTree(t);
				intoTree(held,le.e,t);
				lifted[key]=Lifted(held,false,t,true);
			}else if(auto l=cast(void*)le.e in lifted) lifted[key]=*l;
			else if(!mentionsQuantum(le.e)){
				auto tmp=freshLocal(t);
				line(tmp~" = "~exprAs(le.e,t)~";");
				lifted[key]=Lifted(tmp,false,t);
			}else if(v is le.e&&vid&&isColumn(v)&&!(vid.constLookup||vid.implicitDup)&&cty(ty(v),v).key()==t.key()) lifted[key]=Lifted(columnOf(v),true,t);
			else if(v is le.e&&vid&&isTree(v)&&!(vid.constLookup||vid.implicitDup)&&cty(ty(v),v).key()==t.key()) lifted[key]=Lifted(treeOf(v),false,t,true);
			else{
				if(!rowwise(le.e)) unsupported(e,"gate or measurement inside a block that is a value");
				materialise(le.e);
				lifted[key]=lifted[cast(void*)le.e];
			}
			// What the block forgets when it ends, after its value was taken.
			if(le.s.blscope_) foreach(d;le.s.blscope_.forgottenVars) if(auto fkey=declColumn(d)){ line(ended(fkey)); line("qCheckDistinct();"); }
			if(le.s.blscope_) closeScope(le.s.blscope_);
			return;
		}
		if(cast(CompoundExp)e||cast(WithExp)e) unsupported(e,"gate or measurement inside a block that is a value");
		if(auto k=effectOf(e)){ liftEffect(e,k); return; }
		// An operator or a call without effects of its own: the operands in
		// order. What is read before an effect must not see it, so it is taken first.
		Expression[] kids;
		if(auto ta=cast(TypeAnnotationExp)e) if(hasTypeAlready(ta)) kids=[ta.e];
		if(!kids.length) foreach(x;e.components) kids~=x;
		size_t last=0;
		foreach(i,k;kids) if(unlifted(k)) last=i+1;
		foreach(i,k;kids[0..last]){
			if(unlifted(k)) lift(k);
			else if(i+1<last&&mentionsQuantum(k)&&kids[i+1..last].any!(x=>unlifted(x)&&!onlySays(x))) materialise(k);
		}
	}
	// Whether what `e` does before its value is there is only to print something: calls of functions that
	// do nothing else (or that are taken to, see `onStates`), which use up no quantum variable.
	bool onlySays(Expression e){
		return !any(e,(x){
			if(cast(void*)x in lifted) return false;
			if(cast(ForgetExp)x||cast(ReturnExp)x||cast(LetExp)x||cast(IteExp)x) return true;
			if(auto id=cast(Identifier)x) return isQVar(x)&&!id.constLookup&&!id.implicitDup;
			auto k=effectOf(x);
			if(k!=3) return k!=0&&k!=5;
			return (effect(target(cast(CallExp)x).inst)&~(4|8|32))!=0;
		});
	}
	// The indices in what is written are computed after the value, each once.
	void liftPlaces(Expression lhs){
		lhs=bare(lhs);
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) liftPlaces(x); return; }
		if(auto ve=cast(VectorExp)lhs){ foreach(x;ve.e) liftPlaces(x); return; }
		if(auto cat=cast(CatExp)lhs){ liftPlaces(cat.e1); liftPlaces(cat.e2); return; }
		if(auto ie=cast(IndexExp)lhs){ liftPlaces(ie.e); lift(ie.a); return; }
		if(auto se=cast(SliceExp)lhs){ liftPlaces(se.e); lift(se.l); lift(se.r); return; }
	}
	// A value that is the same in every row, out of a variable of a quantum type: taken from one of them.
	void fromOneRow(Expression e,CTy t){
		auto tmp=freshLocal(t);
		kernelBlock((){
			kernelProbes=true; kernelAnyRow=true;
			line("if(qProbing) "~tmp~" = slqDup("~expr(e)~");");
		});
		flags(e);
		lifted[cast(void*)e]=Lifted(tmp,false,t);
	}
	void materialise(Expression e){
		auto t=cty(ty(e),e);
		if(!columnar(t)){ materialiseAs(e,t); return; }
		auto tmp=tempColumn();
		intoColumn(tmp,e,t);
		lifted[cast(void*)e]=Lifted(tmp,true,t);
	}
	// A value of more than one column, computed per row into columns of its own.
	void materialiseAs(Expression e,CTy t){
		auto tmp=tempTree(t);
		intoTree(tmp,e,t);
		lifted[cast(void*)e]=Lifted(tmp,false,t,true);
	}
	void intoTree(string tmp,Expression e,CTy t){
		lift(e);
		if(auto held=heldBy(e,t)){
			line(format("qRebind(%s,%s);",tmp,held));
			rebound(tmp);
			flags(e);
			return;
		}
		if(!rowwise(e)) unsupported(e,"quantum array or tuple value with a gate or a measurement in it");
		hoistClassical(e);
		kernelBlock((){
			auto v=treeLocal(tmp,"v"~tmp,t,true);
			line(v~" = "~exprAs(e,t,true)~";");
		});
		flags(e);
	}
	// Computes one value per row into a column.
	void intoColumn(string dst,Expression e,CTy t){
		if(!columnar(t)) unsupported(e,"quantum array or tuple value in a function that works on a superposition");
		auto ce=cast(CallExp)e;
		auto fd=ce?calleeFd(ce):null;
		if(fd&&gateName(fd)&&gateName(fd)!="P"){ gate(dst,ce,e); line(dst~".live=true;"); return; }
		lift(e);
		if(auto held=heldBy(e,t)){
			adoptPart(dst,t.kind==K.wide?held~".c":held);
			flags(e);
			return;
		}
		if(t.kind==K.mod) line(dst~".n = "~modCode(t,e)~";");
		kernelBlock((){
			kernelWrites[dst]=true;
			line(colWrite(dst,t,exprAs(e,t)));
		});
		// (Live before what it was computed from ends: the rows are told apart throughout.)
		line(dst~".live=true;");
		flags(e);
	}
	void liftEffect(Expression e,int kind){
		auto t=cty(ty(e),e);
		auto key=cast(void*)e;
		if(kind==4){
			auto vfe=cast(VectorForExp)e;
			auto inst=instanceOf(vfe.fd);
			// (One that is handed qubits has them in columns, also if it gives something classical: `[measure(x) for x in v]`.)
			immutable handed=!vfe.fe.aggr.isRange()&&vfe.fd.params.length==1&&isQuantum(rtIn(inst.env,vfe.fd.params[0].vtype));
			if(isQuantum(codOf(inst))||handed){ bcomprehension(vfe,key); return; }
			auto tmp=freshLocal(t);
			line(tmp~" = "~comprehension(vfe)~";");
			lifted[key]=Lifted(tmp,false,t);
			return;
		}
		auto ce=cast(CallExp)e;
		auto fd=calleeFd(ce);
		if(kind==5){
			lift(ce.arg);
			hoistOnce(ce.arg);
			string code=t.cname()~"()";
			if(dumps(fd)) emitDump(ce);
			else code=primitive(ce,preludeBuiltin(fd),ce.arg);
			lifted[key]=Lifted(code,false,t);
			return;
		}
		if(kind==1){
			if(gateName(fd)=="P"){
				lift(ce.arg);
				line(format("qPhase(%s,%s);",realCode(ce.arg),mask));
				lifted[key]=Lifted(freshLocal(t),false,t);
				return;
			}
			auto col=gate(null,ce,e);
			line(col~".live=true;");
			lifted[key]=Lifted(col,true,t);
			return;
		}
		if(kind==2){
			if(mask!="null"||apart) unsupported(e,"measurement under a quantum condition");
			// (What a projection left out of the norm is forgotten by a measurement, as in the simulator.)
			scope(success) if(projectForget) line("qNormalise();");
			auto tmp=freshLocal(t);
			// A gate whose result is measured at once: the state does not grow in between.
			auto gce=cast(CallExp)ce.arg;
			auto gfd=gce?calleeFd(gce):null;
			if(gfd&&gateName(gfd)&&gateName(gfd)!="P"&&t.kind==K.scalar){
				auto a=gateOperand(null,gce,e);
				if(a.fresh.length) line(format("%s = qFreshMeasure(%s,%s);",tmp,a.fresh,a.matrix));
				else{
					line(format("%s = qGateMeasure(%s,1,%s,%s);",tmp,a.col,a.matrix,mask));
					line(a.col~".live=false;");
				}
				lifted[key]=Lifted(tmp,false,t);
				return;
			}
			lift(ce.arg);
			string direct=null; // a column that is measured as it is
			if(t.kind==K.mod||sameColumn(t,cty(ty(ce.arg),ce.arg))){
				if(auto l=cast(void*)ce.arg in lifted){ if(l.column) direct=l.code; }
				else if(isColumn(ce.arg)) direct=columnOf(ce.arg);
			}
			if(!mentionsQuantum(ce.arg)) line(tmp~" = "~exprAs(ce.arg,t)~";"); // a classical value is what it is
			else if(direct.length){
				string[] keys; bool[] live;
				events(ce.arg,keys,live);
				bool on=true; // whether the column goes on, as after `measure(x)` for a `const x`
				foreach(i,k;keys) if(k==direct) on=live[i];
				auto of=direct~(on?",true":"");
				if(t.kind==K.mod) line(format("%s = Mod(%s.n,slqWideOf(qMeasureCol(%s)));",tmp,direct,of));
				else if(t.kind==K.wide) line(format("%s = slqWideOf(qMeasureCol(%s));",tmp,of));
				else line(tmp~" = qMeasureCol("~of~");");
				applyEvents(keys,live);
			}else{
				auto vals=format("t%s",tmpCounter++);
				locals[vals]=t.cname()~"[] "~vals~";";
				// (One more than there are rows: a statement can be tried on a copy of the first row.)
				line("qReal(); "~vals~" = new "~t.cname()~"[qN+1];");
				kernelBlock((){ line(vals~"[qi] = "~(columnar(t)?exprAs(ce.arg,t):"slqDup("~exprAs(ce.arg,t)~")")~";"); });
				flags(ce.arg);
				line(tmp~" = qMeasure("~vals~"[0..qN]);");
			}
			lifted[key]=Lifted(tmp,false,t);
			return;
		}
		auto tg=target(ce);
		auto code=bcall(ce,tg);
		auto cod=codOf(tg.inst);
		auto rt=retCTy(tg.inst,ce);
		if(isQuantum(cod)&&(!isFunTy(cod)||fnQ(rt))){
			// (A `lifted` function with a result of a quantum type gives a
			// classical one for classical arguments: the same in every row.)
			immutable classical=!isQuantum(ty(e));
			// (Or the value is laid out in another way where the function has another type here.)
			immutable other=columnar(rt)&&t.kind!=K.sum&&(!givesColumn(t)||!(sameColumn(t,rt)||(t.kind==K.mod&&rt.kind==K.mod)));
			if(classical||other){
				auto from=columnar(rt)?tempColumn():tempTree(rt);
				if(columnar(rt)) adopt(from,code); else rebind(from,code);
				flags(ce);
				string value(){ return resultOf(ce,columnar(rt)?colRead(from,rt):treeLocal(from,"v"~from,rt,false),rt); }
				if(classical){
					auto tmp=freshLocal(t);
					kernelBlock((){
						kernelProbes=true; kernelAnyRow=true;
						line("if(qProbing) "~tmp~" = slqDup("~value()~");");
					});
					lifted[key]=Lifted(tmp,false,t);
				}else{
					auto to=columnar(t)?tempColumn():tempTree(t);
					if(t.kind==K.mod) line(to~".n = "~modCode(t,e)~";");
					kernelBlock((){
						if(columnar(t)){ kernelWrites[to]=true; line(colWrite(to,t,value())); }
						else line(treeLocal(to,"v"~to,t,true)~" = "~value()~";");
					});
					if(columnar(t)) line(to~".live=true;");
					lifted[key]=Lifted(to,columnar(t),t,!columnar(t));
				}
				line(columnar(rt)?from~".live=false;":"qDrop("~from~");");
				return;
			}
			if(!columnar(rt)){
				// What holds the result is this function's from here on.
				auto tmp=tempTree(rt);
				rebind(tmp,code);
				flags(ce);
				lifted[key]=Lifted(tmp,false,rt,true);
				return;
			}
			// (One of the types of a type that a value picks: what is read is converted, see `expr1`.)
			immutable picked=t.kind==K.sum;
			auto tmp=tempColumn();
			adopt(tmp,code);
			flags(ce);
			lifted[key]=Lifted(tmp,true,picked?rt:t);
		}else{
			auto tmp=freshLocal(t);
			line(tmp~" = "~resultOf(ce,code,rt)~";");
			flags(ce);
			lifted[key]=Lifted(tmp,false,t);
		}
	}
	// (A type with one value, or with none: `𝟙`, `⊥[]`, tuples of such.)
	static bool oneValue(Expression t){
		t=unclassical(t);
		if(!t) return false;
		if(cast(BottomTy)t) return true;
		if(auto at=cast(ArrayTy)t) return cast(BottomTy)unclassical(at.next) !is null;
		if(auto vt=cast(VectorTy)t) return oneValue(vt.next);
		if(auto tt=t.isTupleTy()){ foreach(i;0..tt.length) if(!oneValue(tt[i])) return false; return true; }
		return false;
	}
	// A conditional value with effects in its branches.
	void liftIte(IteExp ie){
		auto t=cty(ty(ie),ie);
		bool q=isQuantum(ty(ie));
		immutable quantum=isQuantum(ty(ie.cond));
		// (Whatever the rows are in, a value of a type like `⊥[]` is the same.)
		immutable known=quantum&&!q&&oneValue(ty(ie));
		if(quantum&&(!q&&!known||mask!="null")) unsupported(ie,"gate or measurement in a conditional value under a quantum condition");
		// (A quantum array or tuple is held by columns of its own: each branch computes it there.)
		immutable tree=q&&!columnar(t);
		auto dst=tree?tempTree(t):q?tempColumn():freshLocal(t);
		if(!quantum) lift(ie.cond);
		void branchInto(CompoundExp c){
			enforce(c&&c.s.length,"empty branch in conditional expression");
			foreach(s;c.s[0..$-1]) stmt(s);
			auto last=c.s[$-1];
			if(tree) intoTree(dst,last,t);
			else if(q) intoColumn(dst,last,t);
			else{
				lift(last);
				if(known) line("cast(void)("~expr(last)~");");
				else line(dst~" = "~coerce(expr(last),cty(ty(last),last),t,last,true)~";");
			}
			closeScope(c.blscope_);
		}
		if(quantum){
			// Each value on the rows of its own, as a state apart.
			apartBlocks(ie.cond,(){ branchInto(ie.then); },(){ branchInto(ie.othw); });
			lifted[cast(void*)ie]=tree?Lifted(dst,false,t,true):Lifted(dst,q,t);
			return;
		}
		line("if ("~truth(expr(ie.cond),ie.cond)~") {"); indent++;
		// (What follows is reached unless neither block can end: see `expr1`.)
		immutable before=failed;
		auto held=turns();
		branchInto(ie.then); indent--;
		immutable thenFailed=failed;
		nextTurn(held);
		failed=before;
		line("} else {"); indent++;
		branchInto(ie.othw); indent--;
		line("}");
		endTurns(held);
		failed=before||(thenFailed&&failed);
		lifted[cast(void*)ie]=tree?Lifted(dst,false,t,true):Lifted(dst,q,t);
	}
	// Classical operands of a statement that runs per row are computed once.
	// Nothing is taken out of a conditional: it might not be evaluated at all.
	void hoistClassical(Expression e){
		if(!e||cast(void*)e in lifted) return;
		if(cast(IteExp)e||cast(LetExp)e||cast(LambdaExp)e||cast(CompoundExp)e) return;
		bool trivial=cast(LiteralExp)e||cast(Identifier)e||(cast(TypeAnnotationExp)e&&cast(LiteralExp)bare(e));
		if(ty(e)&&ty(e).isClassical()&&!mentionsQuantum(e)&&!isUnit(ty(e))){
			if(trivial||cast(Type)e||isType(e)) return;
			auto t=cty(ty(e),e);
			auto tmp=freshLocal(t);
			line(tmp~" = "~expr(e)~";");
			lifted[cast(void*)e]=Lifted(tmp,false,t);
			return;
		}
		if(auto ce=cast(CallExp)e){ hoistClassical(ce.arg); return; }
		if(auto ta=cast(TypeAnnotationExp)e) if(hasTypeAlready(ta)){ hoistClassical(ta.e); return; }
		foreach(x;e.components) hoistClassical(x);
	}
	// Emits `emitBody` as the body of a loop over a range of rows, in a nested
	// function that the runtime calls for pieces of the state; rows outside the
	// current mask are skipped. Variables it introduces are its own.
	bool[string] kernelWrites; // the columns that the per-row statement being emitted writes
	string[] kernelAfter;      // what else is to be done once its rows have run
	string[string] kernelTurns; // and those that may still be classical variables before it: column -> what the variable is
	bool[string] kernelEnds;    // what holds the variables that are gone after it
	bool[string] kernelBorn;    // and those that it defines before anything else happens to them
	// A statement that runs per row as a whole. What it leaves behind of a
	// variable that it ends is not written back. One that it also defines (the
	// two that hold components that change places) is a value of the row and
	// nothing else: the first row, which would show how it is laid out, can be
	// one that does not get to it.
	void perRow(Expression e){
		string[] keys; bool[] live;
		eventsSeen=null; eventsBorn=null;
		events(e,keys,live);
		bool[string] seen;
		kernelEnds=null;
		foreach_reverse(i,k;keys) if(k !in seen){ seen[k]=true; if(!live[i]) kernelEnds[k]=true; }
		kernelBorn=eventsBorn;
		kernelBlock((){ sstmt(e); });
		kernelEnds=null; kernelBorn=null;
		if(!stretch) flags(e,kernelWrites);
	}
	// `once`: the statement is only for what it computes from the first row,
	// which is the same in every row (a value of a classical type).
	void kernelBlock(void delegate() emitBody,bool once=false){
		enforce(kernel is null,"slq2d: nested per-row statement");
		auto name=format("k%s",kernelCounter++);
		auto outerLocals=locals, outerLines=lines, outerEnclosing=enclosing;
		auto outerAround=kernelAround;
		kernelAround=Around(outerLocals,outerEnclosing,null,indent+2); kernelSizes=null;
		scope(exit) kernelAround=outerAround;
		locals=null; lines=null; enclosing=outerLocals; kernel="qi"; indent+=2; kernelWrites=null; kernelTurns=null; kernelTrees=null; kernelTreeTurns=null; kernelClassical=null; kernelNowClassical=null; kernelProbes=false; kernelAnyRow=false; kernelAfter=null; kernelScratch=null; kernelNumbers=null; kernelModuli=null;
		scope(failure){ kernel=null; }
		emitBody();
		auto numbers=kernelNumbers;
		auto inner=locals, bodyLines=lines, used=kernelTrees, classical=kernelClassical, afterwards=kernelAfter;
		bool probes=kernelProbes, anyRow=kernelAnyRow;
		outerLocals=kernelAround.locals; outerLines~=kernelAround.before;
		locals=outerLocals; lines=outerLines; enclosing=outerEnclosing; kernel=null; indent-=2; kernelTrees=null; kernelClassical=null;
		foreach(var;kernelTreeTurns.keys.sort()){
			line(format("if(qUnset(%s)){ %s = qOf!(%s)(%s); }",var,var,trees[var],kernelTreeTurns[var]));
			rebound(var);
		}
		auto residues=kernelModuli;
		kernelModuli=null;
		foreach(col;residues.keys.sort()) if(col !in saidModuli) line(col~".n = "~modCode(residues[col],null)~";");
		saidModuli=null;
		// A variable that the statement defines and that is gone after it is a
		// value of the row and nothing else: it takes no place in the rows.
		foreach(k;kernelBorn.keys.sort()) if(k in kernelWrites&&k in kernelEnds&&k !in kernelTurns){
			auto held=k~".v[qi]", now="r"~k;
			if(bodyLines.any!(l=>mentions(l,k)!=mentions(l,held))) continue;
			foreach(ref l;bodyLines) l=exchanged(l,held,now);
			inner[now]="long "~now~";";
			kernelWrites.remove(k);
		}
		// A column gets its rows when it is first written.
		// A classical vector that gets a quantum component is a quantum
		// variable from here on, with what it held in every row.
		foreach(k;kernelTurns.keys.sort()) line(format("if(!%s.isLive){ qFill(%s,%s,null); %s.live=true; }",k,k,kernelTurns[k],k));
		if(!once) foreach(k;kernelWrites.keys.sort()){
			if(stretch) stretchWrites[k]=true;
			else line("qNeed("~k~","~mask~");");
		}
		// Variables of more than one column: read at the start of a row,
		// written back at its end. One that the statement defines gets its
		// columns after the statement has been tried on the first row, which
		// shows how its values are laid out.
		string[] start, finish, before, shaped, after;
		// (A row reads into the arrays that the row before it read into. If an
		// array was put into another one there, as `x[i]:=f(x[i])` does with
		// an array of arrays, one array is part of two values after that, and
		// each row starts with new ones.)
		immutable anew=used.byValue.any!(u=>u.written&&nested(u.t));
		foreach(key;used.keys.sort()){
			auto u=used[key];
			if(u.read) start~=(anew&&hasArrays(u.t)?format("b%s = typeof(b%s).init; ",key,key):"")~format("qGather(b%s,%s,qi); %s = b%s; o%s = true;",key,u.var,key,key,key);
			// What the statement defines can have the name of a classical
			// variable of the function, which the statement may read before
			// (`x := x ~ [H(0)]`): its own variable starts as that one.
			else if(u.defined&&key in locals){
				auto was="oq"~key;
				locals[was]=u.t.cname()~" "~was~";";
				before~=was~" = "~key~";";
				start~=format("%s = %s; o%s = false;",key,was,key);
			}
			if(u.defined) start~=format("w%s = false;",key);
			// The variable went on in another layout (see `relaid`): what
			// held it before the statement goes, and a layout that it only
			// passed through was never held by anything.
			if(u.gone){ if(u.read&&!once) after~=ended(u.var); continue; }
			if(once||!u.written||u.var in kernelEnds) continue;
			// A component that is written can change how the value is laid
			// out (an array of another length in an array of arrays, a
			// classical component): then the columns are made anew as well,
			// unless the rows are those of a quantum condition, where the
			// layout has to stay what it is.
			if(u.defined||(!flat(u.t)&&mask=="null")){
				auto got="h"~key, kept="c"~key, into="d"~key;
				locals[got]="bool "~got~";"; locals[kept]=u.t.cname()~" "~kept~";"; locals[into]=trees[u.var]~" "~into~";";
				before~=got~" = false;";
				finish~=format("if(%s){ if(qProbing){ %s = slqDup(%s); %s = true; } else qScatter(%s,%s,qi); }",u.defined?"w"~key:"true",kept,key,got,into,key);
				shaped~=format("%s = %s ? qShaped(%s,%s) : %s; qNeedAll(%s,%s);",into,got,u.var,kept,u.var,into,mask);
				after~=format("qRebind(%s,%s); qLiveAll(%s);",u.var,into,u.var);
				rebound(u.var);
			}else{
				before~=format("qNeedAll(%s,%s);",u.var,mask);
				finish~=format("if(!qProbing) qScatter(%s,%s,qi);",u.var,key);
			}
		}
		// The classical variables that the statement defines: what the first
		// row makes of them is theirs once all rows have run.
		string[] defined;
		foreach(key;classical.keys.sort()){
			auto c=classical[key];
			auto got="hc"~key, kept="pc"~key, was="oc"~key;
			locals[got]="bool "~got~";"; locals[kept]=c.t.cname()~" "~kept~";";
			before~=got~" = false;";
			if(c.outer){
				locals[was]=c.t.cname()~" "~was~";";
				before~=was~" = "~key~";";
				start~=c.copied?format("%s = slqDup(%s);",key,was):key~" = "~was~";";
			}
			start~="d"~key~" = false;";
			finish~=format("if(qProbing&&d%s){ %s = slqDup(%s); %s = true; }",key,kept,key,got);
			after~=format("if(%s) %s = %s;",got,key,kept);
			if(key !in locals) locals[key]=c.t.cname()~" "~key~";";
			holds[c.name]=c.t;
			if(kinded(c.t)) defined~=c.name;
			probes=true;
		}
		foreach(key;kernelScratch.keys.sort()){
			auto was="os"~key;
			locals[was]=kernelScratch[key]~" "~was~";";
			before~=was~" = "~key~";";
			start~=key~" = "~was~";";
		}
		kernelScratch=null;
		foreach(l;before) line(l);
		string leave=mask!="null"?"\t\tif("~(anyRow?"!qProbing&&":"")~"!"~mask~".v[qi]) continue;":null;
		string[] taken, given;
		auto head=ownCopies(bodyLines,leave,outerLocals,taken,given);
		line("void "~name~"(size_t qlo,size_t qhi){");
		foreach(k;inner.keys.sort()) if(inner[k].length) line("\t"~inner[k]);
		foreach(l;head) line("\t"~l);
		line("\tforeach(qi;qlo..qhi){");
		if(leave.length) line(leave);
		foreach(l;taken) line("\t\t"~l);
		foreach(l;start) line("\t\t"~l);
		lines~=bodyLines;
		foreach(l;finish) line("\t\t"~l);
		foreach(l;given) line("\t\t"~l);
		line("\t}");
		line("}");
		if(once||shaped.length||probes) line("qProbe(&"~name~(anyRow||mask=="null"?"":","~mask)~");");
		foreach(l;shaped) line(l);
		if(stretch){
			enforce(!once&&!shaped.length&&!probes&&!after.length&&!afterwards.length&&!defined.length,"slq2d: internal error: a statement per row that has to be done as a whole");
			line(name~"(0,qn);");
			return;
		}
		if(!once) line((kernelSure?"qRowsSure(&":"qRows(&")~name~","~mask~");");
		foreach(l;after) line(l);
		foreach(l;afterwards) line(l);
		foreach(n;defined){ auto said=numbers.get(n,["0",null]); valueHas(n,said[0],said[1]); }
	}
	// What the loop over the rows would read from the frame of the function
	// around it, it would read again for every row, as a store to a row might
	// have changed it, for all that the compiler knows; and so it would find
	// out again where a column is. So the loop has copies, which are made here.
	// (`taken` and `given`: what a row takes out of the columns at its start
	// and puts back at its end, if it is one of a stretch.)
	string[] ownCopies(ref string[] body_,ref string leave,string[string] outer,out string[] taken,out string[] given){
		import std.string : indexOf;
		static bool part(char c){ return c=='_'||c>='0'&&c<='9'||c>='a'&&c<='z'||c>='A'&&c<='Z'||c>=0x80; }
		string[] head;
		bool[string] columns, names;
		bool amplitudes=false;
		foreach(l;body_~leave){
			for(size_t i=0;;){
				auto k=l[i..$].indexOf(".v[qi]");
				if(k<0) break;
				size_t b=i+k, a=b;
				while(a>0&&part(l[a-1])) a--;
				if(a<b&&(a==0||l[a-1]!='.'&&l[a-1]!=']')) columns[l[a..b]]=true;
				i=b+1;
			}
			// Every name in the line.
			for(size_t i=0;i<l.length;){
				if(!part(l[i])){ if(l[i]=='"') while(++i<l.length&&l[i]!='"') if(l[i]=='\\') i++; i++; continue; }
				immutable a=i;
				while(i<l.length&&part(l[i])) i++;
				if(a==0||l[a-1]!='.') names[l[a..i]]=true;
			}
			if(l.canFind("qTurnRow")||l.canFind("qTurnParts")) amplitudes=true;
		}
		void replace(string what,string now){ foreach(ref l;body_) l=exchanged(l,what,now); leave=exchanged(leave,what,now); }
		foreach(c;columns.keys.sort()){
			if(!stretch){ head~=format("auto y_%s = %s.v;",c,c); replace(c~".v[qi]",format("y_%s[qi]",c)); continue; }
			stretchColumns[c]=true;
			head~=format("auto y_%s = b_%s.ptr;",c,c);
			leave=exchanged(leave,c~".v[qi]",format("y_%s[qi]",c));
			replace(c~".v[qi]","w_"~c);
			if(!body_.any!(l=>mentions(l,"w_"~c)!=0)) continue;
			taken~=format("long w_%s = y_%s[qi];",c,c);
			if(body_.any!(l=>assigns(l,"w_"~c)||l.canFind("&w_"~c))) given~=format("y_%s[qi] = w_%s;",c,c);
		}
		// (Of the classical variables those that are words, and that the loop only reads.)
		static bool changes(string l,string n){
			bool found=false;
			eachOf(l,n,(size_t at){
				auto r=l[at+n.length..$].stripLeft;
				if(r.startsWith("++")||r.startsWith("--")||r.startsWith("=")&&!r.startsWith("==")) found=true;
				if(r.length>1&&r[1]=='='&&"+-*/%&|^~".canFind(r[0])||r.startsWith("<<=")||r.startsWith(">>=")||r.startsWith(">>>=")) found=true;
				if(r.startsWith(".")&&r.canFind('=')) found=true;
				auto b=l[0..at].stripRight;
				if(b.endsWith("++")||b.endsWith("--")||b.endsWith("&")&&!b.endsWith("&&")) found=true;
			});
			return found;
		}
		foreach(n;names.keys.sort()) if(auto d=n in outer){
			if(![ "long","uint","Z","Amp","double" ].canFind!(t=>*d==t~" "~n~";")) continue;
			if(body_.any!(l=>changes(l,n))) continue;
			head~=format("auto z_%s = %s;",n,n);
			replace(n,"z_"~n);
		}
		if(amplitudes) head~=stretch?"auto y_re = b_re.ptr, y_im = b_im.ptr;":"auto y_A = qAmpsNow();";
		return head;
	}
	// How often a line of code has a name, or what starts with one, and the line with something else for it.
	static size_t mentions(string l,string what){ size_t n=0; eachOf(l,what,(size_t at){ n++; }); return n; }
	static string exchanged(string l,string what,string now){
		string r; size_t from=0;
		eachOf(l,what,(size_t at){ r~=l[from..at]~now; from=at+what.length; });
		return r~l[from..$];
	}
	static void eachOf(string l,string what,scope void delegate(size_t) at){
		import std.string : indexOf;
		static bool part(char c){ return c=='_'||c>='0'&&c<='9'||c>='a'&&c<='z'||c>='A'&&c<='Z'||c>=0x80; }
		for(size_t i=0;;){
			auto k=l[i..$].indexOf(what);
			if(k<0) break;
			immutable a=i+k, b=a+what.length;
			if((a==0||!part(l[a-1]))&&(b==l.length||!part(what[$-1])||!part(l[b]))) at(a);
			i=b;
		}
	}
	// A value of a classical type that is computed from quantum variables
	// (how long an array is, a classical component) is the same in every
	// row: it is taken from the first. The rows all compute it, as any of
	// them can fail, unless there is nothing to it.
	bool onceable(Expression e){
		if(!branch||kernel!is null||!e||!e.type||cast(void*)e in lifted) return false;
		auto type=ty(e);
		if(!type.isClassical()||isTypeTy(type)||isFunTy(type)||isUnit(type)||cast(Type)e||isType(e)) return false;
		return mentionsQuantum(e)&&rowwise(e);
	}
	string onceValue(Expression e){
		auto t=cty(ty(e),e);
		auto tmp=freshLocal(t);
		bool plain=false;
		if(auto fe=cast(FieldExp)e){
			Expression x=fe.e;
			if(auto oe=cast(OpenExp)x) x=oe.e;
			plain=cast(Identifier)x !is null;
		}
		kernelBlock((){
			kernelProbes=true; kernelAnyRow=true;
			auto v=expr(e);
			line("if(qProbing) "~tmp~" = slqDup("~v~");");
		},plain);
		flags(e);
		lifted[cast(void*)e]=Lifted(tmp,false,t);
		return tmp;
	}
	void hoistOnce(Expression e){
		if(!e||cast(void*)e in lifted) return;
		// (A classical value that a block computes from what a variable with quantum components has: the block as a whole.)
		if(auto le=cast(LetExp)e){
			if(onceable(le)){ onceValue(le); return; }
			// (`let x := v in x` is `v`.)
			if(auto fwd=le.isForward(true)){
				hoistOnce(fwd);
				if(le.s.s.length==1) if(auto l=cast(void*)fwd in lifted) if(!l.column&&!l.tree) lifted[cast(void*)le]=*l;
				return;
			}
		}
		if(cast(IteExp)e||cast(LetExp)e||cast(LambdaExp)e||cast(CompoundExp)e||cast(FunctionDef)e) return;
		if(onceable(e)){ onceValue(e); return; }
		foreach(x;e.components) hoistOnce(x);
	}
	// Which columns a statement leaves holding a variable: the last thing that
	// happens to each. A use that is not a const lookup consumes the variable.
	bool[string] eventsSeen, eventsBorn; // while a statement per row is looked at: what has had an event, and what starts with its definition there
	void events(Expression e,ref string[] keys,ref bool[] live){
		void variable(Expression x,bool on){
			if(isColumn(x)){ keys~=columnOf(x); live~=on; return; }
			if(!isTree(x)) return;
			auto key=treeKey((cast(Identifier)x).meaning.getName,cty(ty(x),x));
			treeKeys[key]=true;
			keys~=key; live~=on;
		}
		void temporary(Lifted* l,bool on){
			if(l.tree) treeKeys[l.code]=true;
			if(l.column||l.tree){ keys~=l.code; live~=on; }
		}
		void note(Expression x,bool on){
			if(auto l=cast(void*)x in lifted){ temporary(l,on); return; }
			x=bare(x);
			if(auto l=cast(void*)x in lifted){ temporary(l,on); return; }
			if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) note(y,on); return; }
			// (The parts of an array that is split are defined too.)
			if(auto cat=cast(CatExp)x){ note(cat.e1,on); note(cat.e2,on); return; }
			variable(x,on);
		}
		if(!e) return;
		if(auto l=cast(void*)e in lifted){ temporary(l,false); return; }
		if(auto ls=loweredReverse(e)){ foreach(x;ls) events(x,keys,live); return; }
		if(auto we=cast(WithExp)e){ events(we.trans,keys,live); events(we.bdy,keys,live); events(we.itrans,keys,live); return; }
		// A block that gives a value: its statements, the value, and then
		// what the block forgets when it ends. (The frontend lists only the
		// statements of the block as its components, not the block.)
		if(auto le=cast(LetExp)e) if(!le.isForward(true)){
			if(le.s.blscope_) foreach(d;le.s.blscope_.forgottenVarsOnEntry) if(auto key=declColumn(d)){ keys~=key; live~=false; }
			foreach(x;le.s.s) events(x,keys,live);
			events(le.e,keys,live);
			if(le.s.blscope_) foreach(d;le.s.blscope_.forgottenVars) if(auto key=declColumn(d)){ keys~=key; live~=false; }
			return;
		}
		if(auto ce=cast(CompoundExp)e) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVarsOnEntry) if(auto key=declColumn(d)){ keys~=key; live~=false; }
		if(auto de=cast(DefineExp)e){
			events(de.e2,keys,live);
			immutable before=keys.length;
			note(de.e1,true);
			foreach(k;keys[before..$]) if(k !in eventsSeen) eventsBorn[k]=true;
			foreach(k;keys) eventsSeen[k]=true;
			return;
		}
		if(auto ae=cast(AssignExp)e){
			events(ae.e2,keys,live);
			// A quantum variable that is assigned a classical value is a
			// classical variable from there on, and one that is assigned a
			// value of another layout is held by something else: what held
			// it goes. (Rows that only differed in it are one row then, as
			// in the simulator, which assigns without a check.)
			void target(Expression x){
				x=bare(x);
				if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) target(y); return; }
				auto id=cast(Identifier)x;
				Expression nt=null;
				if(id&&id.meaning) foreach(r;ae.replacements) if(r.previous is id.meaning) if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) nt=rt(nd.vtype);
				if(!nt||!(isColumn(x)||isTree(x))){ note(x,true); return; }
				auto name=id.meaning.getName;
				auto was=isColumn(x)?columnOf(x):treeKey(name,cty(ty(x),x));
				string now=null;
				if(isQuantum(nt)&&!isFunTy(nt)){
					auto t=cty(nt,x);
					now=columnar(t)?column(name,t):treeKey(name,t);
				}
				if(now==was){ note(x,true); return; }
				if(!isColumn(x)) treeKeys[was]=true;
				keys~=was; live~=false;
				if(now){
					if(now.startsWith("qv_")) treeKeys[now]=true;
					keys~=now; live~=true;
				}
			}
			target(ae.e1);
			return;
		}
		// What is forgotten goes, and so does what was consumed to make it or
		// the value that it is forgotten as (`y` and `z` in `forget(X(y)=X(z))`).
		if(auto fe=cast(ForgetExp)e){ events(fe.var,keys,live); events(fe.val,keys,live); note(fe.var,false); return; }
		// A function that is made takes what its body consumes of the
		// variables around it; of the others it holds copies.
		void taken(FunctionDef fd){
			auto de=definingEnv(fd);
			if(!de) return;
			auto sh=shapeFor(fd,de);
			foreach(f;fieldsOf(sh)){
				if(f.d !in fd.captures||!fd.isConsumedCapture(f.d)) continue;
				if(f.t.kind==K.fn){
					if(!quantumField(f)) continue;
					auto key=treeKey(f.d.getName,f.t);
					treeKeys[key]=true;
					keys~=key; live~=false;
				}else if(f.q){
					auto key=columnar(f.t)?column(f.d.getName,f.t):treeKey(f.d.getName,f.t);
					if(!columnar(f.t)) treeKeys[key]=true;
					keys~=key; live~=false;
				}
			}
		}
		if(auto le=cast(LambdaExp)e){ if(branch&&le.fd) taken(le.fd); return; }
		if(auto fd=cast(FunctionDef)e){
			if(!branch) return;
			auto de=definingEnv(fd);
			if(!de||!fd.body_) return;
			taken(fd);
			auto sh=shapeFor(fd,de);
			if(holdsQuantum(sh)&&fd.ftype&&isQuantum(fd.ftype)){
				auto key=treeKey(fd.getName,fnTy(sh));
				treeKeys[key]=true;
				keys~=key; live~=true;
			}
			return;
		}
		if(auto id=cast(Identifier)e){
			if(branch&&id.lazyCapture) if(auto fd=cast(FunctionDef)id.meaning){ taken(fd); return; }
			if(isQVar(e)&&!(id.constLookup||id.implicitDup)) note(e,false);
			return;
		}
		// A function that can be called once and was called goes on as what
		// it still holds, under the name that the frontend gives that.
		if(auto ce=cast(CallExp)e) if(branch&&ce.newFunctionVar){
			foreach(x;e.components) events(x,keys,live);
			if(auto sh=heldAt(ce.newFunctionVar,null)) if(holdsQuantum(sh)&&isQuantum(rt(typeForDecl(ce.newFunctionVar)))){
				auto key=treeKey(ce.newFunctionVar.getName,fnTy(sh));
				treeKeys[key]=true;
				keys~=key; live~=true;
			}
			return;
		}
		// (An update leaves its variable where it is.)
		if(auto aa=cast(AAssignExp)e){ events(aa.e2,keys,live); return; }
		foreach(x;e.components) events(x,keys,live);
		if(auto ce=cast(CompoundExp)e) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(auto key=declColumn(d)){ keys~=key; live~=false; }
	}
	string declColumn(Declaration d){
		// (A function that holds quantum variables is such a variable.)
		if(branch){
			Shape sh=null;
			bool q=false;
			if(auto fd=cast(FunctionDef)d){ if(auto de=definingEnv(fd)) if(fd.body_){ sh=shapeFor(fd,de); q=fd.ftype&&isQuantum(fd.ftype); } }
			else if(auto fv=cast(VarDecl)d){ if(fv.vtype&&isFunTy(vty(fv))){ sh=heldAt(fv,null); q=isQuantum(vty(fv)); } }
			if(sh){
				if(!q||!holdsQuantum(sh)) return null;
				auto key=treeKey(d.getName,fnTy(sh));
				treeKeys[key]=true;
				return key in trees?key:null;
			}
		}
		auto vd=cast(VarDecl)d;
		if(!vd||!vd.vtype||!isQuantum(vty(vd))) return null;
		auto key="q_"~mangle(vd.getName);
		if(key in columns) return key;
		try{
			auto t=cty(vty(vd),null);
			if(columnar(t)) return null;
			key=treeKey(vd.getName,t);
			treeKeys[key]=true;
			return key in trees?key:null;
		}catch(Exception){ return null; }
	}
	// A variable that ends: its column is no longer among what tells rows
	// apart; the columns of a variable of more than one go.
	string ended(string key){
		if(key !in treeKeys&&key !in trees) return key~".live=false;";
		rebound(key);
		return "qDrop("~key~");";
	}
	void applyEvents(string[] keys,bool[] live){
		bool[string] seen;
		foreach_reverse(i,k;keys){
			if(k in seen) continue;
			seen[k]=true;
			if(!live[i]) line(ended(k));
			else if(k !in treeKeys&&k !in trees) line(k~".live=true;");
		}
	}
	// (`written`: the columns that the statement has written row by row. That of a variable which goes on counts from there
	// on, also where the variable was a classical one before, as `x` is in `x:=true; x=dup(y);` for a qubit `y`.)
	void flags(Expression e,bool[string] written=null){
		string[] keys; bool[] live;
		events(e,keys,live);
		foreach(k;written.keys.sort()) if(k.startsWith("q_")&&!keys.canFind(k)){ keys~=k; live~=true; }
		applyEvents(keys,live);
	}
	// `lhs := rhs`: what the value consumes, then what the pattern defines.
	void flagsDefine(Expression lhs,Expression rhs){
		string[] keys; bool[] live;
		events(rhs,keys,live);
		void note(Expression x){
			x=bare(x);
			if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) note(y); return; }
			if(auto cat=cast(CatExp)x){ note(cat.e1); note(cat.e2); return; }
			if(isColumn(x)){ keys~=columnOf(x); live~=true; }
			else if(isTree(x)){
				auto key=treeKey((cast(Identifier)x).meaning.getName,cty(ty(x),x));
				treeKeys[key]=true;
				keys~=key; live~=true;
			}
		}
		note(lhs);
		applyEvents(keys,live);
	}
	// A classical real number as a double, for gate angles.
	string realCode(Expression e){ return "("~exprAs(e,CTy(K.real_))~").toDouble()"; }
	// The columns a pattern defines get the moduli of their types before the rows are written.
	void moduli(Expression lhs){
		lhs=bare(lhs);
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) moduli(x); return; }
		if(!isColumn(lhs)) return;
		auto t=cty(ty(lhs),lhs);
		if(t.kind==K.mod){ line(columnOf(lhs)~".n = "~modCode(t,lhs)~";"); saidModuli[columnOf(lhs)]=true; }
	}
	CTy[string] kernelModuli;  // the columns of residues that begin in the statement per row that is being emitted
	bool[string] saidModuli;   // those whose moduli have been said
	// A call one of whose arguments fails, by what the types know (`h(xs,
	// xs[2])` for an `xs` of two qubits): the arguments before it are
	// computed, for what computing them does, and then it fails.
	bool neverCall(CallExp ce){
		if(!ce.arg||!ce.arg.type||dispatch(ce)||!never(ce.arg)) return false;
		auto tpl=cast(TupleExp)ce.arg;
		foreach(x;tpl?tpl.e:[ce.arg]){
			lift(x);
			if(never(x)){ line("cast(void)("~expr(x)~");"); break; }
			if(!mentionsQuantum(x)&&!isType(x)) line("cast(void)("~expr(x)~");");
		}
		failed=true;
		return true;
	}
	void bstmt(Expression e){
		noteMade(e);
		scope(exit) if(branches(e)) madeAs=null;
		if(standsFor(e)) return;
		if(neverUpdate(e)) return;
		if(auto ce=cast(CompoundExp)e){ bcompound(ce); return; }
		if(auto ce=cast(CommaExp)e){ traced(ce.e1); bstmt(ce.e1); traced(ce.e2); bstmt(ce.e2); return; }
		if(auto ho=cast(HoldExp)e) if(ho.type is unit){
			hold(ho);
			bstmt(ho.body);
			return;
		}
		if(auto fd=cast(FunctionDef)e){
			// A function that holds quantum variables is made row by row.
			auto de=definingEnv(fd);
			if(de&&fd.body_&&fd.ftype&&isQuantum(fd.ftype)&&holdsQuantum(shapeFor(fd,de))){ perRow(e); return; }
			sstmt(e);
			return;
		}
		if(auto fe=cast(ForgetExp)e){
			// What is forgotten can be a value that is made for it (`forget(H(x)=0)`):
			// its gates come first. Then, if a value is given, every basis state has
			// to have it there, and the columns of what is forgotten go.
			lift(fe.var);
			if(fe.val) lift(fe.val);
			if(!mentionsQuantum(fe.var)&&!(fe.val&&mentionsQuantum(fe.val))){ sstmt(e); return; }
			if(!rowwise(fe.var)||(fe.val&&!rowwise(fe.val))) unsupported(e,"this form of forget on a superposition");
			if(fe.val){
				auto t=cty(ty(fe.var),fe.var);
				hoistClassical(fe.val);
				auto bad=siteCode(fe.loc,ty(fe.var).isClassical());
				if(projectForget&&isQuantum(ty(fe.var))){
					// The rows where it is not so go, and their part of the norm with them.
					auto gone=format("t%s",tmpCounter++);
					locals[gone]="bool[] "~gone~";";
					line("qReal(); "~gone~" = new bool[qN+1];");
					kernelBlock((){ line(gone~"[qi] = "~forgotten(fe)~";"); });
					line("qProject("~gone~");");
				}else
				// (In a block that no basis state gets to it may have another value, as in the simulator: that shows where the state is printed.)
				kernelBlock((){ line(format("if (%s%s) slqFail\x02(\"bad forget\",%s);",effect(cur)&8?"!qPhantom&&":"",forgotten(fe),bad)); });
			}
			flags(e);
			line("qCheckDistinct();");
			return;
		}
		if(auto re=cast(ReturnExp)e){ breturn(re); return; }
		// Statements with a structure of their own: their conditions and bounds
		// are lifted where they are evaluated.
		if(cast(ForExp)e||cast(RepeatExp)e) if(noRounds(e)||!tracing&&roundsPerStretch(e)) return;
		if(cast(ForExp)e||cast(WhileExp)e||cast(DoWhileExp)e||cast(RepeatExp)e||cast(AssertExp)e){ sstmt(e); return; }
		if(auto ie=cast(IteExp)e){
			if(!isQuantum(ty(ie.cond))){ sstmt(e); return; }
			if(rowwise(e)&&!closesInside(e)&&!failsHere(e)&&hoistAsserts(ie)){ perRow(e); return; }
			if(!tracing&&phaseBlocks(ie)) return;
			if(hasEffect(ie.cond)||!inPlace(ie.then)||!inPlace(ie.othw)){ apartIte(ie); return; }
			// Blocks that only change variables where they are: their rows are a mask column.
			lift(ie.cond);
			auto m=format("qm%s",kernelCounter++);
			masks~=m;
			auto saved=mask;
			auto bit=cty(ty(ie.cond),ie.cond);
			// (In a `lifted` function a block can use up the variable that it stands under: `if b { (a,b):=(b,a); }`.)
			bool used(Expression block){
				bool r=false;
				auto c=cast(Identifier)bare(ie.cond);
				if(block&&c&&c.meaning) walk(block,(x){ if(auto id=cast(Identifier)x) if(id.meaning&&!id.constLookup&&!id.implicitDup&&id.meaning.getName==c.meaning.getName) r=true; });
				return r;
			}
			if(isColumn(ie.cond)&&bit.kind==K.scalar&&bit.bits==1&&!used(ie.then)&&!used(ie.othw)){
				// A qubit is its own mask, unless a mask around it restricts the rows further.
				line(format("%s = qMaskOf(%s,%s,%s);",m,m~"s",columnOf(ie.cond),saved));
			}else{
				line(format("%s = qClear(%s);",m,m~"s"));
				kernelBlock((){ line(m~".v[qi] = ("~expr(ie.cond)~")!=0;"); });
				flags(ie.cond);
			}
			auto held=turns();
			mask=m; bstmt(ie.then); if(!failed) closeScope(ie.then.blscope_);
			nextTurn(held);
			scope(exit) endTurns(held);
			failed=false;
			if(ie.othw&&(ie.othw.s.length||needsClose(ie.othw.blscope_))){
				auto m2=format("qm%s",kernelCounter++);
				masks~=m2;
				line(format("%s = qClear(%s);",m2,m2~"s"));
				mask=saved; kernelBlock((){ line(m2~".v[qi] = "~m~".v[qi]==0;"); });
				mask=m2; bstmt(ie.othw); if(!failed) closeScope(ie.othw.blscope_);
				failed=false;
			}
			mask=saved;
			return;
		}
		if(auto we=cast(WithExp)e){
			notePrior(we);
			promoteReads(we.trans);
			if(!tracing&&gateOnComponent(we)) return;
			// (Not where a component of a classical variable is written: the rows cannot write it. It is then
			// taken out, changed and put back statement by statement.)
			if(rowwise(e)&&mentionsQuantum(e)&&!writesClassicalComponent(e)){ perRow(e); return; }
			traced(we.trans);
			{
				// (Where a trace looks at the state between them: what the first ones have taken out.)
				auto savedOut=stillOut;
				immutable savedTaking=takingOut;
				scope(exit){ stillOut=savedOut; takingOut=savedTaking; }
				takingOut=trace&&takenBy(we.trans).length!=0;
				bstmt(we.trans);
			}
			{
				immutable mark=takenOut.length;
				scope(exit) takenOut.length=mark;
				takenOut~=takenBy(we.trans);
				if(!failed){ traced(we.bdy); bstmt(we.bdy); }
			}
			// (As in `sstmt`: what a component that is put back makes of its variable.)
			auto savedFrom=replacedFrom, savedLayout=layoutOf;
			replacedFrom=replacedFrom.dup;
			foreach(now,was;withReplaced(we)) replacedFrom[now]=was;
			scope(exit){ replacedFrom=savedFrom; layoutOf=savedLayout; }
			auto savedStill=stillOut;
			scope(exit) stillOut=savedStill;
			if(trace) stillOut=stillOut~takenBy(we.trans);
			if(!failed){ traced(we.itrans); bstmt(we.itrans); }
			return;
		}
		if(auto de=cast(DefineExp)e){
			auto savedFrom=replacedFrom, savedLayout=layoutOf;
			replacedFrom=replacedFrom.dup;
			replaces(de.replacements,replacedFrom);
			scope(exit){ replacedFrom=savedFrom; layoutOf=savedLayout; }
			if(de.isSwap){ bswap(de); return; }
			if(!de.witnesses.length){ bdefine(de.e1,de.e2,e); return; }
			// An array that is defined as a vector of its length, which is a
			// variable from here on: the variable is held as any other, and
			// what holds it says how long it is.
			if(de.witnesses.length==1&&de.opened.length&&cast(ArrayTy)unclassical(de.opened[0])&&cast(Identifier)de.e1&&isTree(de.e1)&&cty(ty(de.e2),de.e2).kind==K.array){
				bdefine(de.e1,de.e2,e);
				line(format("%s = Z(cast(long)%s.length);",local(de.witnesses[0].getName,CTy(K.big,0,true),true),treeOf(de.e1)));
				return;
			}
		}
		// `__qabort(τ)` for itself (see `lowerReverse`): the basis states that get here fail, each for itself.
		if(auto ce=cast(CallExp)e) if(isBuiltInCall(ce)==BuiltIn.qabort){ kernelBlock((){ sstmt(e); }); return; }
		if(auto ce=cast(CallExp)e){
			if(neverCall(ce)) return;
			if(effectOf(ce)){
				// Performed for its effect; a classical or unit result is dropped.
				lift(ce);
				auto l=cast(void*)ce in lifted;
				if(l&&l.column) line(l.code~".live=false;");
				return;
			}
			lift(ce.arg);
			hoistOnce(ce.arg);
			if(!mentionsQuantum(e)){ sstmt(e); return; }
			perRow(e);
			return;
		}
		if(choiceAssign(e)) return;
		// Assignments: the value's effects first, then once or per row.
		Expression rhs=null, lhs=null;
		if(auto ab=cast(ABinaryExp)e){ lhs=ab.e1; rhs=ab.e2; }
		if(rhs) lift(rhs);
		if(lhs) liftPlaces(lhs);
		if(rhs&&lhs&&!mentionsQuantum(lhs)) hoistOnce(rhs);
		if(!mentionsQuantum(e)&&!makesQuantum(e)){ sstmt(e); return; }
		if(rhs&&mulConst(e,lhs,rhs)) return;
		if(rhs) hoistClassical(rhs);
		if(lhs&&(cast(DefineExp)e||cast(AssignExp)e)) moduli(lhs);
		// (A classical residue that an update makes quantum is a column from here on: its modulus first.)
		if(auto aa=cast(AAssignExp)e) if(auto uid=cast(Identifier)bare(lhs)) if(uid.meaning&&!isQuantum(ty(lhs))){
			Expression nt=null;
			foreach(r;aa.replacements) if(r.previous is uid.meaning) if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) nt=rt(nd.vtype);
			if(nt&&isQuantum(nt)){
				auto mt=cty(nt,lhs);
				if(mt.kind==K.mod) line(column(uid.meaning.getName,mt)~".n = "~modCode(mt,lhs)~";");
			}
		}
		if(!rowwise(e)) unsupported(e,"statement on a superposition");
		kernelBlock((){ sstmt(e); });
		flags(e,kernelWrites);
	}
	// `x[i] &&= e` for something classical on the left: `e` is evaluated, with all that it does, only
	// if the component does not decide. The component gets what comes out, which can be quantum.
	bool choiceAssign(Expression e){
		immutable and=cast(AndThenAssignExp)e!is null;
		if(!and&&!cast(OrElseAssignExp)e) return false;
		auto ce=cast(ABinaryExp)e;
		if(!ty(ce.e1).isClassical()||cast(void*)ce.e2 in lifted) return false;
		immutable quantum=mentionsQuantum(e)||makesQuantum(e);
		if(!quantum&&!hasEffect(ce.e2)) return false;
		liftPlaces(ce.e1);
		auto tb=cty(ty(ce.e2),ce.e2);
		if(!cty(ty(ce.e1),ce.e1).word()||!tb.word()) unsupported(e,"assignment of a truth value to this type");
		immutable q=isQuantum(ty(ce.e2));
		auto cur=freshLocal(CTy.bit()), dst=q?tempColumn():freshLocal(tb);
		line(cur~" = ("~truth(expr(ce.e1),ce.e1)~")!=0;");
		line("if ("~(and?"":"!")~cur~") {"); indent++;
		immutable before=failed;
		if(q) intoColumn(dst,ce.e2,tb);
		else{ lift(ce.e2); line(dst~" = "~expr(ce.e2)~";"); }
		failed=before;
		indent--; line("} else {"); indent++;
		line(q?format("qFill(%s,%s,%s); %s.live=true;",dst,cur,mask,dst):format("%s = %s;",dst,cur));
		indent--; line("}");
		lifted[cast(void*)ce.e2]=Lifted(dst,q,tb);
		auto saved=replaced;
		replaced=null;
		foreach(r;(cast(AAssignExp)e).replacements) replaced[r.previous]=r.new_;
		scope(exit) replaced=saved;
		void write(){ assign(ce.e1,expr(ce.e2),tb,true); }
		if(quantum) kernelBlock(&write); else write();
		flags(e,quantum?kernelWrites:null);
		return true;
	}
	// Whether a classical variable is one of a quantum type from an update on (`x~=(0:𝔹,)`, `x=0:𝔹`).
	bool makesQuantum(Expression e){
		auto aa=cast(AAssignExp)e;
		if(!aa) return false;
		foreach(r;aa.replacements) if(auto now=cast(VarDecl)r.new_) if(now.vtype&&isQuantum(vty(now))) return true;
		return false;
	}
	// `x[i] := G(x[i])` for a gate, which the frontend takes apart: the
	// component is taken out, changed and put back. Here the gate acts on it
	// where it is: on a bit of a word, or on one of the columns of an array.
	bool gateOnComponent(WithExp we){
		static Expression only(CompoundExp ce){
			while(ce&&ce.s.length==1){
				if(auto inner=cast(CompoundExp)ce.s[0]){ ce=inner; continue; }
				return ce.s[0];
			}
			return null;
		}
		static DefineExp definition(CompoundExp ce){
			auto de=cast(DefineExp)only(ce);
			return de&&!de.isSwap&&!de.witnesses.length?de:null;
		}
		auto take=definition(we.trans), act=definition(we.bdy), back=definition(we.itrans);
		if(!take||!act||!back) return false;
		auto tmp=cast(Identifier)take.e1, ie=cast(IndexExp)take.e2, je=cast(IndexExp)back.e1;
		if(!tmp||!tmp.meaning||!ie||!je||!ie.a||!je.a) return false;
		auto x=cast(Identifier)ie.e, y=cast(Identifier)je.e;
		if(!x||!y||!x.meaning||!y.meaning||x.meaning.getName!=y.meaning.getName) return false;
		auto ce=cast(CallExp)act.e2;
		if(!ce||dispatch(ce)) return false;
		auto fd=target(ce).fd;
		auto g=fd?gateName(fd):null;
		if(!g||g=="P") return false;
		Expression operand=ce.arg, angle=null;
		if(g=="rX"||g=="rY"||g=="rZ"){
			auto tpl=cast(TupleExp)ce.arg;
			if(!tpl||tpl.e.length!=2) return false;
			angle=tpl.e[0]; operand=tpl.e[1];
		}
		auto o=cast(Identifier)operand, r=cast(Identifier)act.e1, b=cast(Identifier)back.e2;
		if(!o||!r||!b||!o.meaning||!r.meaning||!b.meaning) return false;
		auto name=tmp.meaning.getName;
		if(o.meaning.getName!=name||r.meaning.getName!=name||b.meaning.getName!=name) return false;
		// The same variable, held in the same way before and after, at a place that is the same in every row.
		if(!isQVar(x)||!isQVar(y)||kernel !is null||cast(void*)x in lifted) return false;
		auto t=cty(ty(x),x), et=cty(ty(ie),ie);
		if(t.key()!=cty(ty(y),y).key()||et.kind!=K.scalar||et.bits!=1) return false;
		bool plain(Expression e){ return !mentionsQuantum(e)&&!hasEffect(e)&&!any(e,z=>cast(LetExp)z||cast(CallExp)z||cast(IteExp)z||cast(VectorForExp)z); }
		if(!plain(ie.a)||angle&&!plain(angle)) return false;
		string where, n;
		if(isColumn(x)){
			if(!(t.kind==K.scalar||t.kind==K.bits)||t.bits<2) return false;
			where=columnOf(x); n=text(t.bits);
		}else{
			if(t.kind!=K.array||t.elems[0].kind!=K.scalar||t.elems[0].bits!=1) return false;
			where=treeOf(x);
			if(where in lent) return false;
		}
		lift(ie.a);
		if(angle) lift(angle);
		auto matrix=angle?format("qRot%s(%s)",g[1..$],realCode(angle)):"q"~g;
		auto index=expr(ie.a);
		if(n.length){
			auto shift=format("t%s",tmpCounter++);
			locals[shift]="uint "~shift~";";
			line(format("%s = qBitOf(%s,%s,%s);",shift,index,n,site(ie.loc)));
			line(format("qGateBit(%s,%s,qFlipOf(%s,%s,%s),%s,%s);",where,shift,shift,n,t.kind==K.scalar&&t.signed,matrix,mask));
		}else line(format("qGate(slqRef\x02(%s,%s,%s),1,%s,%s);",where,index,site(ie.loc),matrix,mask));
		return true;
	}
	// `if c { phase(φ); }`, as an oracle has it, also with a phase in the other
	// block: one loop over the rows that computes the condition and turns the
	// amplitude, instead of one that writes down for which rows it holds and
	// another one. (If the condition is a qubit nothing is written down, and
	// what tells the runs apart costs no loop at all.)
	bool phaseBlocks(IteExp ie){
		if(hasEffect(ie.cond)||isColumn(ie.cond)) return false;
		Expression[2] angles;
		if(!phasesOnly(ie,angles)) return false;
		string[2] factors;
		foreach(k,a;angles) if(a){
			auto tmp=format("t%s",tmpCounter++);
			locals[tmp]="Amp "~tmp~";";
			// (Computed once, before the condition. If that fails, it fails after it.)
			line(format("%s = qTurn(%s);",tmp,realCode(a)));
			factors[k]=tmp;
		}
		turnRows(ie,factors);
		flags(ie.cond);
		line("qTurned();");
		return true;
	}
	bool kernelSure; // it cannot fail, and changes nothing but amplitudes
	void turnRows(IteExp ie,string[2] factors){
		kernelSure=!stretch&&!hasEffect(ie.cond)&&!closesInside(ie.cond)&&sure(ie.cond);
		scope(exit) kernelSure=false;
		kernelBlock((){
			auto c=truth(expr(ie.cond),ie.cond);
			auto now=stretch?"Parts":"Row", what=stretch?"y_re[qi],y_im[qi]":"y_A[qi]";
			if(factors[0]&&factors[1]) line(format("qTurn%s(%s,(%s)?%s:%s);",now,what,c,factors[0],factors[1]));
			else line(format("qTurn%sIf((%s)%s,%s,%s);",now,c,factors[0]?"!=0":"==0",what,factors[0]?factors[0]:factors[1]));
		});
	}
	// The angles of the phases that the blocks of a condition consist of, if that is all that they do.
	bool phasesOnly(IteExp ie,out Expression[2] angles){
		// Null if a block is something else; what has no statements has no phase.
		bool phases(CompoundExp c,ref Expression angle){
			if(!c) return true;
			if(needsClose(c.blscope_)||c.s.length>1) return false;
			if(!c.s.length) return true;
			auto ce=cast(CallExp)bare(c.s[0]);
			auto fd=ce?calleeFd(ce):null;
			if(!fd||gateName(fd)!="P"||mentionsQuantum(ce.arg)||unlifted(ce.arg)) return false;
			angle=ce.arg;
			return true;
		}
		return phases(ie.then,angles[0])&&phases(ie.othw,angles[1])&&(angles[0]||angles[1]);
	}
	// ---- Loops of statements per row ----
	// `for i in 0..n sub 1 { if x[i] { x[i+1]:=X(x[i+1]); } }`, or a phase for
	// every pair of bits: nothing but statements per row, one after the other.
	// In a state that is larger than a cache, each of them would read all of
	// it from memory again. So the loop goes over a stretch of rows that the
	// cache holds, then over the next one. That is done if no row can fail on
	// the way (which one would be said to fail first?), and if what a round
	// has to compute that is classical is indices and the like. The factors
	// of phases are computed once, into a table. A stretch has copies of its
	// columns, each on its own, so that the processor can take several rows
	// at a time.
	bool roundsPerStretch(Expression loop){
		if(kernel !is null||stretch||!roundsKnown||!mentionsQuantum(loop)) return false;
		size_t phases=0, others=0;
		// (What the loop makes of a variable before its first round, a column out of a classical value, comes before all of it.)
		auto before=loopEntered;
		scope(exit) loopEntered=before;
		auto bdy=cast(ForExp)loop?(cast(ForExp)loop).bdy:cast(RepeatExp)loop?(cast(RepeatExp)loop).bdy:null;
		loopEntered=bdy;
		if(!inRounds(loop,phases,others)||phases&&rounds(loop)>1<<16) return false;
		loopEntered=before;
		loopEntry(bdy);
		loopEntered=bdy;
		string table, next;
		if(phases){
			table=format("t%s",tmpCounter++);
			locals[table]="Amp[] "~table~";";
			line(format("%s = %s[0..0]; %s.assumeSafeAppend();",table,table,table));
			void angles(Expression e){
				if(roundsOf(e,&angles)) return;
				Expression[2] as;
				if(auto ie=cast(IteExp)e) if(isQuantum(ty(ie.cond))&&phasesOnly(ie,as)) foreach(a;as) if(a) line(format("%s ~= qTurn(%s);",table,realCode(a)));
			}
			angles(loop);
		}
		auto name=format("k%s",kernelCounter++);
		auto outerLocals=locals, outerLines=lines;
		locals=outerLocals.dup; lines=null; indent++; stretch=true; stretchWrites=null; stretchColumns=null;
		{
			scope(exit){ stretch=false; indent--; }
			if(phases){ next=format("t%s",tmpCounter++); locals[next]="size_t "~next~";"; line(next~" = 0;"); }
			void emit(Expression e){
				if(roundsOf(e,&emit)) return;
				Expression[2] as;
				if(auto ie=cast(IteExp)e) if(isQuantum(ty(ie.cond))&&phasesOnly(ie,as)){
					string[2] factors;
					foreach(k,x;as) if(x){
						auto tmp=format("t%s",tmpCounter++);
						locals[tmp]="Amp "~tmp~";";
						line(format("%s = %s[%s++];",tmp,table,next));
						factors[k]=tmp;
					}
					turnRows(ie,factors);
					return;
				}
				perRow(e);
			}
			emit(loop);
		}
		auto body_=lines, inner=locals;
		locals=outerLocals; lines=outerLines;
		foreach(k;stretchWrites.keys.sort()) line("qNeed("~k~","~mask~");");
		line("void "~name~"(size_t qlo,size_t qhi){");
		// (What the loops count with is each stretch's own.)
		foreach(k;inner.keys.sort()) if(inner[k].length&&(k !in outerLocals||body_.any!(l=>assigns(l,k)))) line("\t"~inner[k]);
		line("\timmutable qn = qhi-qlo;");
		foreach(k;stretchColumns.keys.sort()) line(format("\talign(64) long[qMost] b_%s = void; qTake(b_%s.ptr,%s.v,qlo,qn);",k,k,k));
		if(phases) line("\talign(64) double[qMost] b_re = void, b_im = void; qTakeAmps(b_re.ptr,b_im.ptr,qlo,qn);");
		lines~=body_;
		foreach(k;stretchWrites.keys.sort()) if(k in stretchColumns) line(format("\tqGiveBack(b_%s.ptr,%s.v,qlo,qn);",k,k));
		if(phases) line("\tqGiveAmps(b_re.ptr,b_im.ptr,qlo,qn);");
		line("}");
		// (Nor is there a need to look at any row if there is no round, or no phase where that is all that the rounds do.)
		string some=null;
		if(phases&&!others) some=table~".length";
		else if(auto fe=cast(ForExp)loop){
			auto r=fe.aggr.isRange();
			auto from=smallWord(r.left), to=smallWord(r.right);
			if(from&&to) some=format("%s %s %s%s",from,r.rightExclusive?"<":"<=",to,r.leftExclusive?"-1":"");
		}
		line((some?"if ("~some~") ":"")~"qRowsByStretch(&"~name~","~mask~");");
		if(phases) line("qTurned();");
		return true;
	}
	// What only says which statements are done, and how often; and a `forget`
	// of a counter, which does nothing.
	bool roundsOf(Expression e,scope void delegate(Expression) statement){
		if(auto ce=cast(CompoundExp)e){ foreach(x;ce.s) statement(x); return true; }
		if(auto fe=cast(ForExp)e){ forLoop(fe,(){ statement(fe.bdy); }); return true; }
		if(auto re=cast(RepeatExp)e){ repeatLoop(re,(){ statement(re.bdy); }); return true; }
		if(cast(ForgetExp)e) return true;
		if(auto ie=cast(IteExp)e) if(!isQuantum(ty(ie.cond))){
			line("if ("~truth(expr(ie.cond),ie.cond)~") {"); indent++;
			statement(ie.then); indent--;
			if(ie.othw){ line("} else {"); indent++; statement(ie.othw); indent--; }
			line("}");
			return true;
		}
		return false;
	}
	bool stretch;                // what is emitted is done stretch by stretch
	bool[string] stretchWrites;  // the columns that it writes
	bool[string] stretchColumns; // and all that it looks at
	static bool assigns(string l,string n){
		bool found=false;
		eachOf(l,n,(size_t at){ auto r=l[at+n.length..$].stripLeft; if(r.startsWith("=")&&!r.startsWith("==")) found=true; });
		return found;
	}
	bool roundsKnown=true; // (SLQ2D_WIDTHS=0, for tests of the others)
	// How many rounds there are at most, those of the loops inside included.
	double rounds(Expression e){
		if(auto ce=cast(CompoundExp)e){ double r=1; foreach(x;ce.s) r+=rounds(x); return r; }
		if(auto fe=cast(ForExp)e){
			auto r=fe.aggr.isRange();
			auto a=span(r.left), b=span(r.right);
			return (b.hi>a.lo?cast(double)b.hi-a.lo:0)*rounds(fe.bdy);
		}
		if(auto re=cast(RepeatExp)e){ auto n=span(re.num); return (n.hi>0?cast(double)n.hi:0)*rounds(re.bdy); }
		if(auto ie=cast(IteExp)e) if(!isQuantum(ty(ie.cond))) return rounds(ie.then)+(ie.othw?rounds(ie.othw):0);
		return 1;
	}
	bool inRounds(Expression e,ref size_t phases,ref size_t others){
		if(auto ce=cast(CompoundExp)e){
			if(auto sc=ce.blscope_) if(!endsPlainly(sc)) return false;
			return ce.s.all!(x=>inRounds(x,phases,others));
		}
		if(auto fe=cast(ForExp)e) return (fe.bdy is loopEntered||entersPlainly(fe.bdy))&&withCounter(fe,()=>inRounds(fe.bdy,phases,others));
		if(auto re=cast(RepeatExp)e) return (re.bdy is loopEntered||entersPlainly(re.bdy))&&!mentionsQuantum(re.num)&&span(re.num).known&&sure(re.num)&&inRounds(re.bdy,phases,others);
		if(auto fe=cast(ForgetExp)e) return !fe.val&&(cast(TupleExp)bare(fe.var)?(cast(TupleExp)bare(fe.var)).e:[fe.var]).all!(x=>cast(Identifier)bare(x)&&!isQuantum(ty(x)));
		if(auto ie=cast(IteExp)e) if(!isQuantum(ty(ie.cond))) return !mentionsQuantum(ie.cond)&&sure(ie.cond)&&inRounds(ie.then,phases,others)&&(!ie.othw||inRounds(ie.othw,phases,others));
		if(auto ie=cast(IteExp)e) if(isQuantum(ty(ie.cond))){
			Expression[2] angles;
			if(!hasEffect(ie.cond)&&phasesOnly(ie,angles)){ phases++; return sure(ie.cond); }
		}
		if(!mentionsQuantum(e)||!rowwise(e)||closesInside(e)||failsHere(e)||!sure(e)) return false;
		// (It makes no variable but for itself, and ends none.)
		string[] keys; bool[] live;
		events(e,keys,live);
		bool[string] first, last;
		foreach(i,k;keys){ if(k !in first) first[k]=live[i]; last[k]=live[i]; }
		foreach(k,f;first) if(f?last[k]||k in treeKeys:!last[k]) return false;
		others++;
		return true;
	}
	// Whether nothing has to be done about a scope when it ends.
	bool endsPlainly(Scope sc){
		bool quantum(Declaration d){ auto vd=cast(VarDecl)d; return !vd||!vd.vtype||isQuantum(vty(vd)); }
		return !needsClose(sc)&&!sc.forgottenVarsOnEntry.any!(d=>quantum(d))&&!sc.forgottenVars.any!(d=>quantum(d));
	}
	// Something about the body of a loop over a range whose bounds are known to
	// be small, where the counter is known to be in it; false of other loops.
	bool withCounter(ForExp fe,scope bool delegate() holds){
		auto r=fe.aggr.isRange();
		if(!r||!r.left||!r.right||r.step||!fe.var||fe.pattern) return false;
		foreach(x;[r.left,r.right]) if(mentionsQuantum(x)||!span(x).known||!sure(x)) return false;
		auto defs=definitions();
		if(!defs||!defs.plainCounter(fe)) return false;
		auto outside=loopsAround;
		scope(exit) loopsAround=outside;
		loopsAround=loopsAround.dup;
		loopsAround[Definitions.counterName(fe)]=fe;
		return holds();
	}
	// Whether an expression or a statement always has a result, and has it from
	// words by a few operations: bits of words at places that are there,
	// arithmetic that wraps around or stays small, comparisons.
	bool sure(Expression e){
		if(!e) return true;
		if(cast(void*)e in lifted) return false;
		if(e.type&&cast(BottomTy)unclassical(e.type)) return false;
		if(cast(LiteralExp)e) return true;
		// A value that is a word, or a number that is known to be small.
		bool word(Expression x){
			if(!x.type||isFunTy(ty(x))||typeLike(ty(x))) return false;
			if(isInteger(x)&&span(x).known) return true;
			return cty(ty(x),x).word();
		}
		// A variable that is one word, or a bit of it.
		bool place(Expression x){
			x=bare(x);
			if(auto tpl=cast(TupleExp)x) return tpl.e.all!(y=>place(y));
			if(!x.type||!isQuantum(ty(x))) return false;
			return (cast(Identifier)x||cast(IndexExp)x)&&sure(x);
		}
		if(auto id=cast(Identifier)e) return id.meaning&&!cast(FunctionDef)id.meaning&&word(id)&&(isColumn(id)||!isQuantum(ty(id)));
		if(auto ta=cast(TypeAnnotationExp)e){
			if(!sure(ta.e)||!word(ta.e)) return false;
			auto to=cty(ty(ta),ta);
			return to.kind==K.scalar||to.key()==cty(ty(ta.e),ta.e).key();
		}
		if(auto ie=cast(IndexExp)e){
			if(!ie.a||!cast(Identifier)ie.e||isQuantum(ty(ie.a))||!sure(ie.e)||!sure(ie.a)) return false;
			auto t=cty(ty(ie.e),ie.e);
			auto at=span(ie.a);
			return (t.kind==K.scalar||t.kind==K.bits)&&at.known&&at.lo>=0&&at.hi<t.bits;
		}
		if(auto x=cast(UNotExp)e) return sure(x.e)&&word(x.e);
		if(auto x=cast(UMinusExp)e) return sure(x.e)&&word(x.e)&&word(x);
		if(auto tpl=cast(TupleExp)e) return tpl.length&&tpl.e.all!(y=>sure(y)&&word(y));
		if(auto ce=cast(CallExp)e){
			auto fd=dispatch(ce)?null:calleeFd(ce);
			if(!fd||!ce.arg) return false;
			auto prim=preludeBuiltin(fd);
			return (prim=="X"||prim=="dup")&&sure(ce.arg)&&word(ce.arg);
		}
		if(cast(DefineExp)e){
			auto de=cast(DefineExp)e;
			return !de.witnesses.length&&place(de.e1)&&sure(de.e2)&&(cast(TupleExp)bare(de.e2)||word(de.e2));
		}
		if(cast(AddAssignExp)e||cast(SubAssignExp)e||cast(MulAssignExp)e||cast(OrAssignExp)e||cast(XorAssignExp)e||cast(AndAssignExp)e||cast(BitOrAssignExp)e||cast(BitXorAssignExp)e||cast(BitAndAssignExp)e){
			auto ae=cast(AAssignExp)e;
			return !cast(TupleExp)bare(ae.e1)&&place(ae.e1)&&sure(ae.e2)&&word(ae.e2);
		}
		if(cast(AAssignExp)e||cast(AssignExp)e) return false;
		if(auto we=cast(WithExp)e) return sure(we.trans)&&sure(we.bdy)&&sure(we.itrans);
		if(auto ce=cast(CompoundExp)e) return !(ce.blscope_&&needsClose(ce.blscope_))&&ce.s.all!(x=>sure(x));
		if(auto fe=cast(ForExp)e) return withCounter(fe,()=>sure(fe.bdy));
		if(auto re=cast(RepeatExp)e) return !mentionsQuantum(re.num)&&span(re.num).known&&sure(re.num)&&sure(re.bdy);
		if(auto fe=cast(ForgetExp)e) return !fe.val;
		if(auto ie=cast(IteExp)e) return sure(ie.cond)&&word(ie.cond)&&sure(ie.then)&&sure(ie.othw);
		if(auto be=cast(ABinaryExp)e){
			if(!sure(be.e1)||!sure(be.e2)||!word(be.e1)||!word(be.e2)) return false;
			if(cast(AddExp)e||cast(SubExp)e||cast(MulExp)e||cast(BitOrExp)e||cast(BitXorExp)e||cast(BitAndExp)e) return word(e);
			if(cast(NSubExp)e){ auto a=span(be.e1), b=span(be.e2); return a.known&&b.known&&a.lo>=b.hi&&word(e); }
			if(cast(IDivExp)e||cast(ModExp)e){ auto b=span(be.e2); return !isQuantum(ty(be.e2))&&b.known&&b.lo>0&&word(e); }
			if(cast(EqExp)e||cast(NeqExp)e||cast(LtExp)e||cast(LeExp)e||cast(GtExp)e||cast(GeExp)e||cast(AndThenExp)e||cast(OrElseExp)e) return true;
		}
		return false;
	}
	// Whether a block under a quantum condition can run where the rows are, on
	// those of the condition alone: all it does is change variables in place.
	// It makes and ends none, but for what a statement needs for itself, and
	// it has no loop, no forget and no call into a superposition.
	bool inPlace(Expression e){
		if(!e) return true;
		if(tracing) return false;
		if(loweredReverse(e) !is null||cast(FailExp)e||failsHere(e)) return false;
		if(auto ce=cast(CompoundExp)e){
			if(auto sc=ce.blscope_){
				bool quantum(Declaration d){ auto vd=cast(VarDecl)d; return vd&&vd.vtype&&isQuantum(vty(vd)); }
				foreach(d;sc.forgottenVarsOnEntry) if(quantum(d)) return false;
				foreach(d;sc.forgottenVars) if(quantum(d)) return false;
				if(needsClose(sc)) return false;
			}
			foreach(s;ce.s) if(!inPlace(s)) return false;
			return true;
		}
		if(auto ce=cast(CommaExp)e) return inPlace(ce.e1)&&inPlace(ce.e2);
		if(auto ie=cast(IteExp)e) return !hasEffect(ie.cond)&&inPlace(ie.then)&&inPlace(ie.othw);
		if(cast(ForExp)e||cast(WhileExp)e||cast(DoWhileExp)e||cast(RepeatExp)e||cast(ForgetExp)e||cast(ReturnExp)e) return false;
		// One statement: a gate only as what a variable becomes, a phase, or
		// values per row; and every variable that was there is there after it.
		bool gate(Expression x){
			auto de=cast(DefineExp)x;
			if(!de||de.isSwap||de.witnesses.length||!isColumn(de.e1)) return false;
			auto ce=cast(CallExp)de.e2;
			auto fd=ce?calleeFd(ce):null;
			auto g=fd?gateName(fd):null;
			return g&&g!="P"&&!hasEffect(ce.arg);
		}
		bool shape(){
			if(rowwise(e)||gate(e)) return true;
			if(auto ce=cast(CallExp)e){
				auto fd=calleeFd(ce);
				return fd&&gateName(fd)=="P"&&!hasEffect(ce.arg);
			}
			if(auto we=cast(WithExp)e){
				if(!rowwise(we.trans)||!rowwise(we.itrans)) return false;
				auto b=cast(CompoundExp)we.bdy;
				if(!b) return false;
				foreach(x;b.s) if(!rowwise(x)&&!gate(x)) return false;
				return true;
			}
			return false;
		}
		if(!shape()) return false;
		string[] keys; bool[] live;
		events(e,keys,live);
		bool[string] first, last;
		foreach(i,k;keys){ if(k !in first) first[k]=live[i]; last[k]=live[i]; }
		foreach(k,f;first) if(f==last[k]) return false;
		return true;
	}
	// The 0/1 column of a quantum condition: the qubit itself, or a column
	// that is computed for it.
	// (`where`: what it is where the condition holds, which is 0 for `¬q` and `q=0`.)
	string condColumn(Expression cond,out string where){
		lift(cond);
		where="1";
		bool one=true;
		auto q=cond;
		for(;;){
			if(cast(void*)q in lifted) break;
			if(auto x=cast(UNotExp)q){ if(!isQuantum(ty(x.e))) break; one=!one; q=x.e; continue; }
			auto be=cast(EqExp)q?cast(ABinaryExp)q:cast(NeqExp)q?cast(ABinaryExp)q:null;
			if(!be) break;
			// (A qubit against a number that is written out.)
			auto a=be.e1, b=bare(be.e2);
			if(!isColumn(a)){ b=bare(be.e1); a=be.e2; }
			BigInt k;
			if(!isColumn(a)||!cast(LiteralExp)b||!constValue(b,k)||k!=0&&k!=1) break;
			auto at=cty(ty(a),a);
			if(at.kind!=K.scalar||at.bits!=1) break;
			if((k==1)!=(cast(EqExp)q!is null)) one=!one;
			q=a;
			break;
		}
		auto bit=cty(ty(q),q);
		if(isColumn(q)&&bit.kind==K.scalar&&bit.bits==1){
			// (Looked at, and not used up.)
			auto id=cast(Identifier)q;
			if(q is cond||id&&(id.constLookup||id.implicitDup)){ if(!one) where="0"; return columnOf(q); }
		}
		auto m=format("qm%s",kernelCounter++);
		masks~=m;
		auto c=m~"s";
		kernelBlock((){ kernelWrites[c]=true; line(c~".v[qi] = ("~expr(cond)~")!=0;"); });
		if(printsState()) line(c~".asked = true;");
		flags(cond);
		return c;
	}
	// A conditional under a quantum condition whose blocks do more than
	// change variables in place: each runs on a state of its own (see the
	// runtime, "States apart").
	void apartIte(IteExp ie){
		apartBlocks(ie.cond,(){
			bstmt(ie.then); if(!failed) closeScope(ie.then.blscope_);
		},ie.othw?(){
			bstmt(ie.othw); if(!failed) closeScope(ie.othw.blscope_);
		}:null,ie.then);
	}
	// An index or a bound that the types know to be out of range, and a
	// function that the frontend cannot turn around where it would run
	// backwards: these fail in the simulator also where no basis state gets
	// to them, so a condition around them does not run row by row.
	static bool failsAlways(Expression e){
		return cast(FailExp)e||(cast(IndexExp)e||cast(SliceExp)e)&&e.type&&cast(BottomTy)unclassical(e.type);
	}
	bool failsHere(Expression e){
		bool found=false;
		walk(e,(x){ if(failsAlways(x)) found=true; });
		return found;
	}
	// A block somewhere in the statement ends with a variable that is
	// something else than it was (a classical one that is quantum from there).
	bool closesInside(Expression e){
		bool found=false;
		walk(e,(x){ if(auto ce=cast(CompoundExp)x) if(needsClose(ce.blscope_)) found=true; });
		return found;
	}
	// The classical variables of the function that a block assigns, as what
	// holds them: the other block of a quantum condition starts with what
	// they were.
	// A block of a statement per row can update classical variables of the
	// function if it always fails (`if c { if i>=10 { a[2]=6; assert(false);
	// } }` for a qubit `c`): nothing is left of what it does. It works on
	// copies then, which are those of the row.
	void scratch(CompoundExp b){
		if(!b||kernel is null||!alwaysFails(b)) return;
		foreach(kt;assignedIn(b,true)){
			auto key=kt[0];
			if(key !in enclosing||key in locals) continue;
			locals[key]=kt[1]~" "~key~";"; rowLocal[key]=true;
			kernelScratch[key]=kt[1];
			line(key~" = slqDup("~key~");");
		}
	}
	string[string] kernelScratch;
	static bool alwaysFails(Expression e){
		if(!e) return false;
		if(auto ce=cast(CompoundExp)e) return ce.s.any!(x=>alwaysFails(x));
		if(auto ie=cast(IteExp)e) return ie.othw&&alwaysFails(ie.then)&&alwaysFails(ie.othw);
		if(cast(ReturnExp)e) return false;
		if(auto de=cast(DefineExp)e) if(de.e2&&de.e2.type&&cast(BottomTy)unclassical(de.e2.type)) return true;
		return e.type&&cast(BottomTy)unclassical(e.type);
	}
	// (`inRow`: also those that a statement per row only reads so far.)
	string[2][] assignedIn(Expression block,bool inRow=false){
		string[2][] r;
		bool[string] seen;
		void target(Expression lhs){
			walk(lhs,(y){
				auto id=cast(Identifier)y;
				if(!id||!id.meaning||cast(FunctionDef)id.meaning) return;
				auto name=id.meaning.getName;
				auto h=name in holds;
				if(!h) return;
				auto key=slotKey(name,*h);
				if(key in seen||(key !in locals&&!(inRow&&key in enclosing))) return;
				seen[key]=true;
				r~=[key,h.cname()];
			});
		}
		walk(block,(x){
			if(auto de=cast(DefineExp)x) target(de.e1);
			else if(auto ae=cast(AAssignExp)x) target(ae.e1);
		});
		return r;
	}
	// The two blocks of a quantum condition, each on a state of its own. A
	// block can leave a variable in another column than it was in (a call
	// gives back a column of its own): each block starts with the columns
	// that the variables had before, and after both, the columns of the
	// first block are those of the variables, the values that the second
	// block left elsewhere having moved there.
	bool[string][] rebinds; // per condition around: the names of columns that its blocks may give another column
	int apartCounter;
	void rebound(string key){
		if(key in trees) treeDefined[key]=true;
		foreach(ref set;rebinds) set[key]=true;
	}
	void apartBlocks(Expression cond,void delegate() then,void delegate() othw,Expression firstBlock=null){
		enforce(mask=="null","slq2d: internal error: a state apart inside a block that runs in place");
		string where;
		auto c=condColumn(cond,where);
		immutable id=apartCounter++;
		// What the first block assigns of the classical variables is not what the second starts with.
		string save, restore;
		if(firstBlock) foreach(i,kt;assignedIn(firstBlock)){
			auto was=format("c%s_%s",id,i);
			locals[was]=kt[1]~" "~was~";";
			save~=format("%s = slqDup(%s); ",was,kt[0]);
			restore~=format(" %s = %s;",kt[0],was);
		}
		if(save.length) line(save.stripRight);
		immutable atFork=lines.length;
		line("qFork("~c~","~where~");");
		apart++;
		rebinds~=(bool[string]).init;
		auto held=turns();
		immutable before_=failed;
		then();
		nextTurn(held);
		failed=before_;
		scope(exit){ endTurns(held); failed=before_; }
		immutable atOther=lines.length;
		bool other=false;
		if(restore.length) line(restore.stripLeft);
		immutable atElse=lines.length;
		if(othw){
			line("qOther();");
			othw();
			other=lines.length>atElse+1;
			if(!other) lines=lines[0..atElse];
		}
		apart--;
		auto names=rebinds[$-1].keys.sort().release;
		rebinds=rebinds[0..$-1];
		if(!names.length){ line("qUnfork();"); return; }
		// (The lines above have their places: what is put in is put into them.)
		string before, between, pairs, first, second;
		foreach(k;names){
			auto was=format("s%s%s",id,k), one=format("u%s%s",id,k);
			auto type=trees.get(k,"Col");
			locals[was]=type~" "~was~";"; locals[one]=type~" "~one~";";
			before~=format("%s = qSnap(%s); ",was,k);
			if(other){
				between~=format(" %s = %s; %s = qSnap(%s);",one,k,k,was);
				pairs~=format("qPairAll(%s,%s); ",one,k);
				first~=format(" %s = %s;",k,one);
			}else{
				pairs~=format("qPairAll(%s,%s); ",k,was);
				second~=format(" %s = %s;",k,was);
			}
		}
		lines[atFork]=lines[atFork][0..$-lines[atFork].stripLeft.length]~before~lines[atFork].stripLeft;
		if(other) lines[atElse]~=between;
		// qUnfork says whether the state of the second block alone is what stays.
		line(pairs~(other?"if(!qUnfork()){"~first~" }":"if(qUnfork()){"~second~" }"));
	}
	// `x ·= c` on a column of residues with a classical factor: one pass with
	// a multiplication that needs no division.
	bool mulConst(Expression e,Expression lhs,Expression rhs){
		if(!cast(MulAssignExp)e||!isColumn(lhs)||mentionsQuantum(rhs)) return false;
		auto t=cty(ty(lhs),lhs);
		if(t.kind!=K.mod) return false;
		line(format("qMulConst(%s,%s,%s);",columnOf(lhs),exprAs(rhs,t),mask));
		return true;
	}
	// `lhs := rhs` in a function that works on a superposition. A pair of
	// tuples is defined component by component, so that each can be classical,
	// a gate, or a value per row on its own.
	void bdefine(Expression lhs,Expression rhs,Expression at){
		if(auto rce=cast(CallExp)bare(rhs)) if(neverCall(rce)) return;
		auto ltpl=cast(TupleExp)lhs, rtpl=cast(TupleExp)rhs;
		if(ltpl&&rtpl&&ltpl.e.length==rtpl.e.length&&ltpl.e.length>0&&!ltpl.e.any!(x=>unlifted(x))&&separable(ltpl,rtpl)){
			foreach(i;0..ltpl.e.length) bdefine(ltpl.e[i],rtpl.e[i],at);
			return;
		}
		if(auto lce=cast(CallExp)unwrap(lhs)){
			// `G(x) := e` for a gate: `x` is what the gate would turn into `e`.
			auto lfd=calleeFd(lce);
			auto g=lfd?gateName(lfd):null;
			if(g&&g!="P"){
				Expression pat=lce.arg;
				if(g=="rX"||g=="rY"||g=="rZ"){
					auto tpl=cast(TupleExp)lce.arg;
					if(!tpl||tpl.e.length!=2) unsupported(at,"rotation arguments");
					pat=tpl.e[1];
				}
				pat=unwrap(pat);
				if(!isColumn(pat)) unsupported(at,"gate that is undone into something that is not a variable");
				auto dst=columnOf(pat);
				gate(dst,lce,at,rhs);
				line(dst~".live=true;");
				return;
			}
		}
		auto ce=cast(CallExp)rhs;
		// (A call of one of several functions is a conditional value: see `dispatch`.)
		if(ce&&dispatch(ce)) ce=null;
		auto tg=ce?target(ce):Target.init;
		auto fd=tg.fd;
		if(fd&&isTree(lhs)&&tg.inst&&needsBranch(tg.inst)&&isQuantum(codOf(tg.inst))){
			auto lt=cty(ty(lhs),lhs), rt=retCTy(tg.inst,ce);
			if(!columnar(rt)&&lt.key()==rt.key()&&cty(ty(ce),ce).key()==lt.key()){
				// What holds the result holds the variable.
				auto code=bcall(ce,tg);
				rebind(treeOf(lhs),code);
				flagsDefine(lhs,ce);
				return;
			}
		}
		if(fd&&isColumn(lhs)){
			auto g=gateName(fd);
			auto lt=cty(ty(lhs),lhs);
			if(g&&g!="P"&&lt.word()){
				// The gate acts where the result lives.
				auto dst=columnOf(lhs);
				gate(dst,ce,at);
				line(dst~".live=true;");
				return;
			}
			if(tg.inst&&needsBranch(tg.inst)&&isQuantum(codOf(tg.inst))&&sameColumn(lt,cty(ty(ce),ce))&&sameColumn(lt,retCTy(tg.inst,ce))){
				auto code=bcall(ce,tg);
				adopt(columnOf(lhs),code);
				flagsDefine(lhs,ce);
				return;
			}
		}
		lift(rhs);
		liftPlaces(lhs);
		if(goesOn(lhs,rhs)) return;
		if(!mentionsQuantum(lhs)) hoistOnce(rhs);
		if(!mentionsQuantum(lhs)&&!mentionsQuantum(rhs)){ assign(lhs,expr(rhs),cty(ty(rhs),rhs),true); return; }
		if(!rowwise(rhs)) unsupported(at,"definition on a superposition");
		hoistClassical(rhs);
		moduli(lhs);
		kernelBlock((){ assign(lhs,expr(rhs),cty(ty(rhs),rhs),true); });
		flagsDefine(lhs,rhs);
	}
	// What holds variables that are used up can hold what is made of them: a
	// tuple of variables is their columns, and so is what a pattern takes out
	// of one. No row is touched then. `heldBy` is the code for what holds the
	// value of an expression, laid out as `t`, if it is made of such things;
	// null, and nothing emitted, otherwise.
	string heldBy(Expression e,CTy t){
		string[] given;
		auto r=mask=="null"&&kernel is null?heldAs(e,t,given):null;
		if(!r||!given.length) return null; // (Made of classical values only, it is as well computed row by row.)
		foreach(k;given) rebound(k);
		return r;
	}
	private string heldAs(Expression e,CTy t,ref string[] given){
		if(t.kind==K.fn||t.kind==K.sum||t.kind==K.bits&&!cast(Identifier)bare(e)&&cast(void*)e !in lifted) return null;
		string column(string code){ given~=code; return t.kind==K.wide?format("%s(qGive(%s))",t.signed?"QS":"QU",code):format("qGive(%s)",code); }
		auto l=cast(void*)e in lifted;
		if(!l){
			if(!e.type||!sameLayout(ty(e),e,t)) return null;
			auto said=e;
			e=bare(e);
			l=cast(void*)e in lifted;
			// (`x coerce ℤmod[n+1]`: that `x` is no such residue is found out row by row.)
			if(e !is said&&(l||e.type&&sameLayout(ty(e),e,t))&&!sameModuli(l?l.t:cty(ty(e),e),t)) return null;
		}
		if(l){
			if(l.t.key()!=t.key()) return null;
			if(l.column) return column(l.code);
			if(l.tree){ given~=l.code; return format("qTake(%s)",l.code); }
			return null;
		}
		if(!e.type||!sameLayout(ty(e),e,t)) return null;
		if(auto id=cast(Identifier)e) if(isQVar(e)){
			if(id.constLookup||id.implicitDup) return null;
			if(isColumn(e)) return column(columnOf(e));
			if(!isTree(e)||treeOf(e) in lent) return null;
			given~=treeOf(e);
			return format("qTake(%s)",treeOf(e));
		}
		auto parts=cast(TupleExp)e?(cast(TupleExp)e).e:cast(VectorExp)e?(cast(VectorExp)e).e:null;
		if(parts.length&&(t.kind==K.tuple&&t.elems.length==parts.length||t.kind==K.array)){
			string[] held;
			foreach(i,x;parts){
				auto h=heldAs(x,t.kind==K.tuple?t.elems[i]:t.elems[0],given);
				if(!h) return null;
				held~=h;
			}
			return t.kind==K.tuple?format("%s(%s)",qrep(t),held.join(",")):"["~held.join(",")~"]";
		}
		return null;
	}
	// `lhs := rhs` where what holds the right side holds the variables on the
	// left from there on: `y := x`, `(x,y) := t`, `(x,y) := f(…)`.
	bool goesOn(Expression lhs,Expression rhs){
		if(mask!="null"||kernel !is null||!rhs.type) return false;
		CTy t;
		try t=cast(void*)rhs in lifted?lifted[cast(void*)rhs].t:cty(ty(rhs),rhs);
		catch(Exception) return false;
		if(cast(BottomTy)unclassical(ty(rhs))) return false;
		// The variables on the left have to be laid out as their parts of the value are.
		bool fits(Expression x,CTy t,bool within){
			while(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
			if(auto id=cast(Identifier)x){
				if(!id.type||!id.meaning||!isQuantum(ty(id))||isFunTy(ty(id))||!sameLayout(ty(id),id,t)) return false;
				return isColumn(id)?columnar(t):isTree(id);
			}
			auto tpl=cast(TupleExp)x;
			if(!tpl||!tpl.e.length||t.kind!=K.tuple&&t.kind!=K.array||t.kind==K.tuple&&t.elems.length!=tpl.e.length) return false;
			foreach(i,y;tpl.e) if(!fits(y,t.kind==K.tuple?t.elems[i]:t.elems[0],true)) return false;
			return true;
		}
		if(!fits(lhs,t,false)) return false;
		auto held=heldBy(rhs,t);
		if(!held) return false;
		void spread(Expression x,CTy t,string part,bool within){
			while(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
			if(cast(Identifier)x){
				if(isColumn(x)){ adoptPart(columnOf(x),t.kind==K.wide?part~".c":part); return; }
				auto var=treeOf(x);
				line(format("qRebind(%s,%s);",var,within?format("qTake(%s)",part):part));
				rebound(var);
				return;
			}
			auto tpl=cast(TupleExp)x;
			foreach(i,y;tpl.e) spread(y,t.kind==K.tuple?t.elems[i]:t.elems[0],t.kind==K.tuple?format("%s.f%s",part,i):format("%s[%s]",part,i),true);
		}
		if(cast(TupleExp)bare(lhs)){
			auto tmp=tempTree(t);
			line(format("%s = %s;",tmp,held));
			rebound(tmp);
			if(t.kind==K.array) line(format("slqCheckLength(%s,%s,false);",tmp,(cast(TupleExp)bare(lhs)).e.length));
			spread(lhs,t,tmp,false);
			line(format("%s = typeof(%s).init;",tmp,tmp));
		}else if(isColumn(bare(lhs))) adoptPart(columnOf(bare(lhs)),t.kind==K.wide?held~".c":held);
		else spread(lhs,t,held,false);
		flagsDefine(lhs,rhs);
		return true;
	}
	void adoptPart(string dst,string code){
		line(format("{ auto r = %s; qAdopt(%s,r,%s); }",code,dst,own(dst)));
		rebound(dst);
	}
	// Whether the components of `lhs := rhs` can be defined one after another:
	// no value may read a name that an earlier component has already defined.
	bool separable(TupleExp lhs,TupleExp rhs){
		bool[string] defined;
		foreach(i;0..lhs.e.length){
			bool clash=false;
			walk(rhs.e[i],(x){ if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.getName in defined) clash=true; });
			if(clash) return false;
			walk(lhs.e[i],(x){ if(auto id=cast(Identifier)x) if(id.meaning) defined[id.meaning.getName]=true; });
		}
		return true;
	}
	// What a gate acts on: a column that holds the operand, or the code of a
	// classical operand, which is then the same in every row.
	static struct GateOperand{ string col; string matrix; string fresh; }
	// Prepares the operand of a gate. With a destination the operand is
	// brought there; without one a variable that the gate consumes is
	// transformed where it is, and only another operand gets a column of its own.
	// `undo`: the gate is to be undone on a value given apart, as in
	// `G(x) := e`, which makes `x` what the gate would turn into `e`.
	GateOperand gateOperand(string dst,CallExp ce,Expression at,Expression undo=null){
		auto g=gateName(calleeFd(ce));
		Expression operand=ce.arg; string matrix="q"~g;
		if(g=="rX"||g=="rY"||g=="rZ"){
			auto tpl=cast(TupleExp)ce.arg;
			if(!tpl||tpl.e.length!=2) unsupported(at,"rotation arguments");
			lift(tpl.e[0]);
			// A rotation is undone by the rotation the other way; the other gates undo themselves.
			matrix=format("qRot%s(%s(%s))",g[1..$],undo?"-":"",realCode(tpl.e[0])); operand=tpl.e[1];
		}
		if(undo) operand=undo;
		auto ot=cty(ty(operand),operand);
		if(ot.kind!=K.scalar||ot.bits!=1) unsupported(at,"gate on a value that is not a single bit");
		auto ice=cast(CallExp)bare(operand);
		auto ifd=ice?calleeFd(ice):null;
		// A gate on the result of a gate: the inner one first, in the same place.
		if(ifd&&gateName(ifd)&&gateName(ifd)!="P") return GateOperand(gate(dst,ice,at),matrix,null);
		lift(operand);
		if(!mentionsQuantum(operand)) return GateOperand(dst,matrix,expr(operand));
		if(auto l=cast(void*)operand in lifted){
			if(dst is null||l.code==dst) return GateOperand(l.code,matrix,null);
			line(format("qCopyCol(%s,%s);",dst,l.code));
			line(l.code~".live=false;");
			return GateOperand(dst,matrix,null);
		}
		if(!rowwise(operand)) unsupported(at,"gate operand");
		auto id=cast(Identifier)operand;
		if(id&&isColumn(operand)&&!(id.constLookup||id.implicitDup)){
			auto src=columnOf(operand);
			if(dst is null||dst==src) return GateOperand(src,matrix,null);
		}
		if(dst is null) dst=tempColumn();
		kernelBlock((){ kernelWrites[dst]=true; line(dst~".v[qi] = "~expr(operand)~";"); });
		flags(operand);
		return GateOperand(dst,matrix,null);
	}
	// `G(operand)`: applies the gate and returns the column that holds the result.
	string gate(string dst,CallExp ce,Expression at,Expression undo=null){
		auto a=gateOperand(dst,ce,at,undo);
		if(a.fresh.length){
			if(a.col is null) a.col=tempColumn();
			line(format("qFresh(%s,%s,%s,%s);",a.col,a.fresh,a.matrix,mask));
		}else line(format("qGate(%s,1,%s,%s);",a.col,a.matrix,mask));
		return a.col;
	}
	// Call of another branch-mode function: quantum arguments are its columns.
	// The arguments of a call as D code: the closure if the instance has one,
	// then what is passed for each parameter. A quantum argument of a function
	// that works on a superposition is a column.
	// The representation in which an argument is handed over. The simulator
	// does not convert an argument to the type of its parameter, and the width
	// of that type may be something that only the function called knows (`n`
	// in `def f[n:!ℕ](x:uint[n])`): an integer is passed as the number it is,
	// also inside a tuple or an array.
	static CTy passed(CTy t){
		if(t.kind==K.wide||t.kind==K.sum) t.param=null;
		if(t.elems.length){
			t.elems=t.elems.dup;
			foreach(ref e;t.elems) e=passed(e);
		}
		return t;
	}
	string[] passedColumns; // the columns that the call last translated hands over
	string[string] passedIn; // those of them that are held by a variable of more than one column: that variable
	// The column where a word of a variable of more than one column is held.
	static string colOf(string rep,CTy t){ return t.kind==K.wide?rep~".c":rep; }
	// What is computed for a call without being handed over: a function that
	// holds nothing is known from the program, but computing it can print
	// something or fail (`f(3)(4)` for a `def f(x:!ℕ){ print(x); return
	// λ(y:!ℕ)⇒y; }`); a value of the type `𝟙` the same.
	void computeUnused(Expression e){
		bool inert(Expression x){
			x=bare(x);
			if(!x||cast(Identifier)x||cast(LambdaExp)x||cast(LiteralExp)x||cast(Type)x||cast(HeldExp)x) return true;
			if(auto ae=cast(AltExp)x) return inert(ae.f);
			if(auto te=cast(TupleExp)x) return te.e.all!(y=>inert(y));
			if(auto ve=cast(VectorExp)x) return ve.e.all!(y=>inert(y));
			if(auto ce=cast(CallExp)x){
				if(ce.type&&isTypeTy(ty(ce))) return true; // (see `typeArgument`)
				if(dispatch(ce)) return false;
				auto fd=target(ce).fd;
				// (A template that is given values gives the function inside.)
				return fd&&(preludeBuiltin(fd)=="dup"||templateBody(fd))&&inert(ce.e)&&inert(ce.arg);
			}
			return x.type&&isTypeTy(ty(x));
		}
		if(inert(e)||cast(void*)e in lifted) return;
		if(branch&&kernel is null&&mentionsQuantum(e)){
			// (One out of a variable of a quantum type: looked at in one row.)
			kernelBlock((){
				kernelProbes=true; kernelAnyRow=true;
				line("if(qProbing) cast(void)("~expr(e)~");");
			});
			return;
		}
		line("cast(void)("~expr(e)~");");
	}
	ulong ownArgs; // of the call that was translated last: the `const` parameters that are handed what they can keep
	bool ownVia;   // and whether that includes something that the function itself was handed so
	ulong lentArgs; // and the other parameters that are lent what the caller goes on using
	string[] callArgs(CallExp ce,Target t,bool columns){
		auto inst=t.inst;
		string[] cargs;
		ulong own=0, lentHere=0;
		bool via=false;
		ownArgs=0; ownVia=false; lentArgs=0;
		Inst stated=null;
		Expression[int] integers;
		scope(success){ ownArgs=own; ownVia=via; lentArgs=lentHere; statedOf=stated; statedArguments=integers; statedCounters=null; }
		passedColumns=null; passedIn=null; passedSame=null;
		immutable shown=columns&&(effect(inst)&8)!=0;
		// Where what is in the square brackets reads what the arguments
		// define (the witness of an argument that is opened, in
		// `first[n₍₁₎](lengths(4))`), the arguments are computed first, as
		// in the simulator.
		string[size_t] early;
		if(ce.argumentsFirst&&!t.packed) foreach(i,a;t.args[t.square..$]){
			bool skip;
			paramCTy(inst,t.params[t.square+i],a,skip);
			// (What is held in columns is there already: see `bcall`.)
			if(skip||columns&&mentionsQuantum(a)) continue;
			auto from=cty(ty(a),a);
			auto tmp=freshLocal(from);
			line(tmp~" = "~expr(a)~";");
			early[t.square+i]=tmp;
		}
		if(hasCtx(inst)){
			if(columns&&holdsQuantum(inst.shape)){
				// What holds the function is handed over. Columns that the
				// body consumes can come back as its result, like columns
				// that are passed; what else it consumes leaves the function.
				auto fe=cast(void*)t.fun in lifted?t.fun:bare(t.fun);
				auto var=treeOf(fe);
				string[] parts;
				bool rebuilt=false;
				foreach(i,f;fieldsOf(inst.shape)){
					immutable q=f.t.kind==K.fn?fnQ(f.t):f.q;
					immutable consumed=consumedCapture(inst.shape,f.d);
					auto part=format("%s.f%s",var,i);
					if(q&&columnar(f.t)){ if(consumed){ passedColumns~=colOf(part,f.t); passedIn[colOf(part,f.t)]=var; } }
					else if(q&&consumed){ part="qTake("~part~")"; rebuilt=true; }
					parts~=part;
				}
				cargs~=rebuilt?qrep(fnTy(inst.shape))~"("~parts.join(",")~")":var;
			}else{
				auto fv=expr(t.fun);
				// A function that uses up what it captured is called by
				// each row with captures of its own (see `sharedUse`).
				if(kernel!is null&&!fv.startsWith("slqDup(")&&fieldsOf(inst.shape).any!(f=>consumedCapture(inst.shape,f.d)&&stored(f.t))) fv="slqDup("~fv~")";
				cargs~=fv;
			}
		}else if(!inst.merged&&t.fun&&cast(void*)t.fun !in lifted){
			typeArguments(t.fun);
			computeUnused(t.fun);
		}
		foreach(i,g;t.given){
			immutable mark=lines.length;
			auto code=exprAs(g,ctyIn(inst.env,inst.env.values[i].vtype,g));
			if(!columns) settle(cargs,mark);
			cargs~=code;
		}
		if(auto parts=cast(void*)ce in packedParts){
			// (The components of one value, each held by itself: see `unpack`.)
			foreach(part;*parts){
				cargs~=part.code;
				if(part.column) passedColumns~=part.code;
			}
			return cargs;
		}
		if(t.packed&&columns&&isQuantum(ty(t.packed))){
			// The components of one quantum value as the arguments: what
			// holds each component is handed over, as what holds a variable is.
			auto pt=cty(ty(t.packed),t.packed);
			auto var=treeOf(cast(void*)t.packed in lifted?t.packed:bare(t.packed));
			foreach(i,p;t.params){
				bool skip;
				auto ct=passed(paramCTy(inst,p,ce,skip));
				if(skip) continue;
				auto et=pt.elems[i];
				auto part=format("%s.f%s",var,i);
				// (What is classical in the value is the same in every row: it is read from the first.)
				if(ct.kind==K.fn&&!fnQ(ct)){ cargs~=coerce(part,et,ct,ce); continue; }
				if(!isQuantum(rtIn(inst.env,p.vtype))){ cargs~=coerce(format("qFirst!(%s)(%s)",et.cname(),part),et,ct,ce); continue; }
				if(qrep(et)!=qrep(ct)) unsupported(ce,"quantum arguments passed as the components of one value that is laid out otherwise"); // (see `unpack`)
				if(columnar(ct)){
					cargs~=colOf(part,ct);
					if(!p.isConst){ passedColumns~=colOf(part,ct); passedIn[colOf(part,ct)]=var; }
				}else cargs~=p.isConst?part:"qTake("~part~")";
			}
			return cargs;
		}
		if(t.packed){
			auto pt=cty(ty(t.packed),t.packed);
			auto tmp=freshLocal(pt);
			line(tmp~" = "~expr(t.packed)~";");
			if(pt.kind==K.array) line(format("slqCheckLength(%s,%s,false);",tmp,t.params.length));
			foreach(i,p;t.params){
				bool skip;
				auto ct=passed(paramCTy(inst,p,ce,skip));
				if(skip) continue;
				if(columns&&isQuantum(rtIn(inst.env,p.vtype))) unsupported(ce,"quantum arguments passed as the components of one value");
				if(pt.kind==K.tuple&&pt.elems.length==t.params.length) cargs~=coerce(format("%s.f%s",tmp,i),pt.elems[i],ct,ce);
				else if(pt.kind==K.array) cargs~=coerce(format("%s[%s]",tmp,i),pt.elems[0],ct,ce);
				else if(pt.kind==K.bits&&pt.bits==t.params.length) cargs~=coerce(format("slqBit(%s,%s,%s)",tmp,i,pt.bits),CTy.bit(),ct,ce);
				else unsupported(ce,"arguments passed as one value of this type");
			}
			return cargs;
		}
		// A parameter whose value the types of later parameters mention
		// (`[m:!ℕ](xs:uint[m][])`): where an argument is converted to such a
		// type, the name means what was given for the parameter, not a
		// variable of the caller that happens to be called the same (or is
		// the same, in a function that calls itself). So the name is
		// replaced, in the type, by a variable of its own for what was given.
		MapSX!(Id,Expression) dependent;
		void*[] made;
		scope(exit) foreach(k;made) given.remove(k);
		Said[] numbers;
		foreach(i,a;t.args){
			bool skip;
			immutable mark=lines.length, earlier=cargs.length;
			scope(success) if(!columns) settle(cargs[0..earlier],mark);
			auto ct=passed(paramCTy(inst,t.params[i],a,skip));
			if(skip){
				if(a.type&&typeLike(ty(a))) typeArgument(a);
				else computeUnused(a);
				continue;
			}
			if((ct.kind==K.big||ct.kind==K.scalar)&&!(columns&&isQuantum(rtIn(inst.env,t.params[i].vtype)))){
				auto pi=parameterIndex(inst,t.params[i]);
				if(pi>=0) integers[cast(int)pi]=a;
			}
			// A `const` parameter that the function would copy, or hand on: is what it gets given to it?
			bool keeps=false;
			if(!columns&&t.params[i].isConst&&mayHandOver&&ct.kind!=K.fn&&stored(ct)&&!(effect(inst)&8)){
				auto pi=parameterIndex(inst,t.params[i]);
				auto bodyFd=bodyOf(inst);
				if(pi>=0&&bodyFd&&bodyFd.body_&&t.params[i].getName in lastUses(bodyFd).names){
					immutable before=handedUses;
					if(handsOver(a)){ own|=1UL<<pi; keeps=true; if(handedUses!=before) via=true; }
				}
			}
			scope(success) if(keeps&&ct.kind==K.array) cargs[$-1]=format("cast(%s)(%s)",ct.cname(),cargs[$-1]);
			// Another one that the caller goes on using, and that the function does not change: is it enough to lend it?
			bool lends=false;
			if(!columns&&stored(ct)&&i !in early&&!isQuantum(ty(a))&&cast(void*)a !in lifted){
				auto pi=parameterIndex(inst,t.params[i]);
				immutable before=handedUses;
				// (A function that is made for a `const` parameter can hold what it uses as it is, too.)
				if(t.params[i].isConst) lends=ct.kind==K.fn&&!free(a)&&cast(LambdaExp)unwrap(a)&&leftAlone(a,t.args[0..i]~t.args[i+1..$]);
				else if(pi>=0&&!free(a)&&lendable(inst,t.params[i])&&leftAlone(a,t.args[0..i]~t.args[i+1..$])){ lentHere|=1UL<<pi; lends=true; }
				handedUses=before;
			}
			if(auto e=i in early){
				cargs~=coerce(*e,cty(ty(a),a),dependent.length?retyped(ct,dependent):ct,a);
				if(kinded(ct)) numbers~=say(inst,t.params[i],a);
				continue;
			}
			if(columns&&isQuantum(rtIn(inst.env,t.params[i].vtype))&&(ct.kind!=K.fn||fnQ(ct))){
				scope(success) if(shown&&t.params[i].isConst) sameValues(rtIn(inst.env,t.params[i].vtype),ct,cargs[$-1],a);
				if(columnar(ct)){ cargs~=columnOf(a); passedColumns~=cargs[$-1]; }
				else{
					// What holds the variable is handed over: to be read, or for good.
					auto var=treeOf(cast(void*)a in lifted?a:bare(a));
					if(t.params[i].isConst) cargs~=var;
					else{ cargs~="qTake("~var~")"; rebound(var); }
				}
			}else{
				auto wanted=dependent.length?retyped(ct,dependent):ct;
				auto code=lends?lentTo(a,wanted):exprAs(a,wanted);
				// (What a `forget` compares with is only looked at, and a function in it can use up what it is given.)
				if(!lends&&!t.params[i].isConst&&a.constLookup&&stored(ct)&&!code.startsWith("slqDup(")){ long[] path; if(LastUses.root(a,path)) code="slqDup("~code~")"; }
				auto pd=t.params[i];
				bool later=false;
				if(pd.name&&ct.integral()) foreach(q;t.params[i+1..$]) if(q.vtype&&q.vtype.freeIdentifiers.any!(id=>id.id==pd.name.id)){ later=true; break; }
				if(later){
					auto tmp=freshLocal(ct);
					line(tmp~" = "~code~";");
					code=tmp;
					auto name=new Identifier(Id.intern(format("`for%s_%s",tmpCounter++,pd.getName)));
					name.loc=a.loc;
					auto decl=new VarDecl(name);
					decl.vtype=rtIn(inst.env,pd.vtype);
					decl.loc=a.loc;
					decl.setSemCompleted();
					auto use=new Identifier(name.id);
					use.loc=a.loc; use.meaning=decl; use.type=decl.vtype; use.constLookup=true;
					use.setSemCompleted();
					dependent[pd.name.id]=use;
					given[cast(void*)decl]=Bound(tmp,ct);
					made~=cast(void*)decl;
				}
				cargs~=code;
				if(kinded(ct)) numbers~=say(inst,pd,a);
			}
		}
		stated=inst;
		tell(inst,numbers,cargs);
		return cargs;
	}
	static struct Bound{ string code; CTy t; }
	Bound[void*] given;
	static struct PackedPart{ string code; bool column; }
	PackedPart[][void*] packedParts;
	// A type as it is laid out, with other expressions for what its widths and moduli mention.
	static CTy retyped(CTy t,MapSX!(Id,Expression) subst){
		auto r=t;
		if(r.param) r.param=r.param.substitute(subst);
		if(r.elems.length){
			r.elems=r.elems.dup;
			foreach(ref x;r.elems) x=retyped(x,subst);
		}
		return r;
	}
	// A function that works on a superposition gives a quantum word back as a
	// column that holds it, live: one of the columns that it was handed, if
	// that is what it returns, else one that it made. So the rows are told
	// apart by their live columns at every moment, and nothing is copied. The
	// column becomes the column of `dst`; a variable whose column came back
	// under another name gets a new one for what it holds next.
	bool givesColumn(CTy t){ return columnar(t); }
	string own(string key){ auto c=columns.get(key,"local"); return c.length&&!c.startsWith("=")?"true":key~" !is i"~key; }
	string cameBack(string except){
		string fix;
		bool[string] seen;
		foreach(a;passedColumns) if(a!=except&&a !in seen){ seen[a]=true; fix~=format(" if(r is %s) %s = qNew();",a,a); rebound(passedIn.get(a,a)); }
		return fix;
	}
	// The same where the result is of more than one column: a column that was
	// handed over can be one of these.
	string cameBackIn(){
		string fix;
		bool[string] seen;
		foreach(a;passedColumns) if(a !in seen){ seen[a]=true; fix~=format(" if(qHolds(r,%s)) %s = qNew();",a,a); rebound(passedIn.get(a,a)); }
		return fix;
	}
	void rebind(string var,string code){
		auto fix=cameBackIn();
		line(fix.length?format("{ auto r = %s;%s qRebind(%s,r); }",code,fix,var):format("qRebind(%s,%s);",var,code));
		rebound(var);
	}
	void adopt(string dst,string code){
		line(format("{ auto r = %s;%s qAdopt(%s,r,%s); }",code,cameBack(dst),dst,own(dst)));
		rebound(dst);
	}
	// `f(t)` for a value `t` whose components are the arguments. Where the function expects quantum ones,
	// each is handed over as what holds a variable.
	void unpack(CallExp ce,Target t){
		auto inst=t.inst;
		lift(t.packed);
		auto pt=cty(ty(t.packed),t.packed);
		immutable q=isQuantum(ty(t.packed)), tuple=pt.kind==K.tuple&&pt.elems.length==t.params.length;
		static struct Part{ size_t i; CTy ct; bool quantum, isConst; string code; }
		Part[] parts;
		foreach(i,p;t.params){
			bool skip;
			auto ct=passed(paramCTy(inst,p,ce,skip));
			if(!skip) parts~=Part(i,ct,isQuantum(rtIn(inst.env,p.vtype))&&(ct.kind!=K.fn||fnQ(ct)),p.isConst);
		}
		if(!q&&!parts.any!(p=>p.quantum)) return;
		if(q&&tuple&&!columnar(pt)&&parts.all!(p=>!p.quantum||qrep(pt.elems[p.i])==qrep(p.ct))){
			// Held as a tuple, one component per parameter: what
			// holds each component is handed over (see `callArgs`).
			auto pe=bare(t.packed);
			auto l=cast(void*)t.packed in lifted;
			if(l&&l.tree&&qrep(l.t)==qrep(pt)) return;
			if(!l&&isTree(pe)){
				if((cast(Identifier)pe).implicitDup){
					auto tmp=tempTree(pt);
					line(format("%s = qDupAll(%s);",tmp,treeOf(pe)));
					lifted[cast(void*)t.packed]=Lifted(tmp,false,pt,true);
				}
			}else materialiseAs(t.packed,pt);
			return;
		}
		// Held otherwise (two qubits in one word, an array), laid out otherwise, or the
		// same in every row: each component gets columns of its own.
		if(q&&cast(void*)t.packed !in lifted&&!rowwise(t.packed)) unsupported(ce,"quantum arguments passed as the components of one value with a gate or a measurement in it");
		string value(){
			auto v=freshLocal(pt);
			line(v~" = "~expr(t.packed)~";");
			if(pt.kind==K.array) line(format("slqCheckLength(%s,%s,false);",v,t.params.length));
			return v;
		}
		string part(string v,Part p){
			if(tuple) return coerce(format("%s.f%s",v,p.i),pt.elems[p.i],p.ct,ce);
			if(pt.kind==K.array) return coerce(format("%s[%s]",v,p.i),pt.elems[0],p.ct,ce);
			if(pt.kind==K.bits&&pt.bits==t.params.length) return coerce(format("slqBit(%s,%s,%s)",v,p.i,pt.bits),CTy.bit(),p.ct,ce);
			unsupported(ce,"arguments passed as one value of this type");
			assert(0);
		}
		foreach(ref p;parts){
			p.code=!p.quantum?freshLocal(p.ct):columnar(p.ct)?tempColumn():tempTree(p.ct);
			if(p.quantum&&p.ct.kind==K.mod) line(p.code~".n = "~modCode(p.ct,ce)~";");
		}
		if(!q){
			auto v=value();
			foreach(p;parts){
				auto code=part(v,p);
				if(!p.quantum) line(p.code~" = "~code~";");
				else if(!columnar(p.ct)) line(format("qRebind(%s,qOf!(%s)(%s));",p.code,trees[p.code],code));
				else{
					if(p.ct.kind==K.mod) code=format("slqModRaw(%s,%s)",p.code,code);
					else if(p.ct.kind==K.wide) code=format("slqWideRaw(%s,%s)",code,p.ct.signed);
					line(format("qFill(%s,%s,%s); %s.live=true;",p.code,code,mask,p.code));
				}
			}
		}else{
			hoistClassical(t.packed);
			if(parts.any!(p=>p.quantum)) kernelBlock((){
				auto v=value();
				foreach(p;parts) if(p.quantum){
					auto code=part(v,p);
					if(columnar(p.ct)){ kernelWrites[p.code]=true; line(colWrite(p.code,p.ct,code)); }
					else line(treeLocal(p.code,"v"~p.code,p.ct,true)~" = slqDup("~code~");");
				}
			});
			// (What is classical in the value is the same in every row: it is taken from one of them.)
			if(parts.any!(p=>!p.quantum)) kernelBlock((){
				kernelProbes=true; kernelAnyRow=true;
				line("if(qProbing) {"); indent++;
				auto v=value();
				foreach(p;parts) if(!p.quantum) line(p.code~" = slqDup("~part(v,p)~");");
				indent--; line("}");
			});
			foreach(p;parts) if(p.quantum&&columnar(p.ct)) line(p.code~".live=true;");
			flags(t.packed);
		}
		packedParts[cast(void*)ce]=parts.map!(p=>PackedPart(p.quantum&&!columnar(p.ct)&&!p.isConst?"qTake("~p.code~")":p.code,p.quantum&&columnar(p.ct))).array;
	}
	string bcall(CallExp ce,Target t){
		auto inst=t.inst;
		request(inst);
		// The arguments in order: effects first, and a quantum argument that is
		// not a variable becomes a column of its own.
		void callee(){
			if(!hasCtx(inst)) return;
			lift(t.fun);
			if(!holdsQuantum(inst.shape)&&cast(void*)t.fun !in lifted&&mentionsQuantum(t.fun)){
				// (A function that holds nothing quantum.)
				fromOneRow(t.fun,fnTy(inst.shape));
			}
			// (A function that is not a variable is made first, as one.)
			if(holdsQuantum(inst.shape)) if(auto fl=cast(void*)t.fun in lifted) if(!fl.tree){
				// (A function that holds values where its definition holds
				// quantum variables, one that was measured: the values are in every row.)
				auto ft=fnTy(inst.shape);
				auto tmp=tempTree(ft);
				line(format("qRebind(%s,qOf!(%s)(%s));",tmp,trees[tmp],coerce(fl.code,fl.t,ft,ce)));
				lifted[cast(void*)t.fun]=Lifted(tmp,false,ft,true);
			}
			if(holdsQuantum(inst.shape)&&cast(void*)t.fun !in lifted){
				auto fe=bare(t.fun);
				auto fid=cast(Identifier)fe;
				if(auto ae=cast(AltExp)fe) fid=cast(Identifier)bare(ae.f);
				auto ft=fnTy(inst.shape);
				if(!isTree(fe)) materialiseAs(t.fun,ft);
				else if(fid&&fid.implicitDup){
					auto tmp=tempTree(ft);
					line(format("%s = qDupAll(%s);",tmp,treeOf(fe)));
					lifted[cast(void*)t.fun]=Lifted(tmp,false,ft,true);
				}
			}
		}
		if(!ce.argumentsFirst){
			callee();
			if(!hasCtx(inst)&&!inst.merged&&t.fun&&cast(void*)t.fun !in lifted){
				// (A function that holds nothing is not handed over. What
				// computing it does comes before the arguments all the same.)
				typeArguments(t.fun);
				lift(t.fun);
				if(cast(void*)t.fun !in lifted){
					computeUnused(t.fun);
					auto ft=fnTy(inst.shape);
					lifted[cast(void*)t.fun]=Lifted(ft.cname()~"()",false,ft);
				}
			}
			// (`f[n](x)` is one call here. In the simulator `f[n]` is one of
			// its own, which gives back the function that is called then.)
			if(inst.merged&&(tracing&&!quiet(inst.fd)||saysCalls(inst.fd))) if(auto se=cast(CallExp)bare(ce.e)) if(cast(void*)se !in lifted){
				lift(se);
				lifted.remove(cast(void*)se);
			}
		}
		if(t.packed) unpack(ce,t);
		t.args=t.args.dup;
		foreach(i,ref a;t.args){
			auto pt=rtIn(inst.env,t.params[i].vtype);
			// (Nothing is handed over for `()`, but `f(phase(π))` turns the phase.)
			if(isUnit(pt)){ lift(a); continue; }
			lift(a);
			// (An array of quantum values that is handed over as a vector of its length: what holds the one holds the
			// other, and says how long it is.)
			if(auto oe=cast(OpenExp)bare(a)) if(isQuantum(pt)&&!isFunTy(pt)&&cast(void*)a !in lifted&&opensArray(oe)&&oe.witnesses.length==1&&cty(ty(oe.e),oe.e).kind==K.array){
				auto at=cty(ty(oe.e),oe.e);
				bool skip;
				if(qrep(at)==qrep(passed(paramCTy(inst,t.params[i],a,skip)))&&!skip){
					auto held=oe.e;
					if(cast(void*)held !in lifted&&!isTree(bare(held))) materialiseAs(held,at);
					if(oe.declares) line(format("%s = Z(cast(long)%s.length);",local(oe.witnesses[0].getName,CTy(K.big,0,true),true),treeOf(cast(void*)held in lifted?held:bare(held))));
					a=held;
				}
			}
			// (A variable whose type is one of several, of which this one is classical: `x:[𝔹,!ℕ][i]` for a function on `!ℕ`.)
			if(!isQuantum(pt)&&!isFunTy(pt)&&!typeLike(pt)&&cast(void*)a !in lifted&&mentionsQuantum(a)) fromOneRow(a,cty(ty(a),a));
			if(isQuantum(pt)&&isFunTy(pt)){
				// A function that holds quantum variables is handed over as what holds it.
				bool fskip;
				auto fct=passed(paramCTy(inst,t.params[i],a,fskip));
				if(!fskip&&fnQ(fct)){
					auto fa=cast(void*)a in lifted?a:bare(a);
					auto fl=cast(void*)fa in lifted;
					auto fid=cast(Identifier)fa;
					if(fl&&fl.tree&&fl.t.fn==fct.fn){}
					else if(!fl&&isTree(fa)&&cty(ty(fa),fa).fn==fct.fn){
						if(fid.implicitDup){
							auto tmp=tempTree(fct);
							line(format("%s = qDupAll(%s);",tmp,treeOf(fa)));
							lifted[cast(void*)a]=Lifted(tmp,false,fct,true);
						}
					}else materialiseAs(a,fct);
				}
			}
			if(isQuantum(pt)&&!isFunTy(pt)){
				// A variable is handed over as the column that it is, unless the
				// function would consume a copy of it: then the copy is made.
				// One of more than one column the same way, if it is laid out
				// as the function expects.
				bool skip;
				auto ct=passed(paramCTy(inst,t.params[i],a,skip));
				auto id=cast(Identifier)a;
				immutable dup=id&&id.implicitDup;
				auto l=cast(void*)a in lifted;
				if(columnar(ct)){
					// (A variable of a type that is one of several, as one of them.)
					immutable several=!l&&isTree(a)&&!columnar(cty(ty(a),a));
					if(!l&&!several&&(!isColumn(a)||dup)&&columnar(cty(ty(a),a))) materialise(a);
					else if(several||(l?!l.column:!isColumn(a))){
						// What was computed as a value of more than one
						// column (a tuple of qubits for a `𝔹^2`, an array
						// for a vector whose length is known): into one.
						auto tmp=tempColumn();
						intoColumn(tmp,a,ct);
						lifted[cast(void*)a]=Lifted(tmp,true,ct);
					}
				}
				else if(l&&l.tree&&qrep(l.t)==qrep(ct)){}
				else if(!l&&isTree(a)&&qrep(cty(ty(a),a))==qrep(ct)){
					if(dup){
						auto tmp=tempTree(ct);
						line(format("%s = qDupAll(%s);",tmp,treeOf(a)));
						lifted[cast(void*)a]=Lifted(tmp,false,ct,true);
					}
				}else materialiseAs(a,ct);
			}
		}
		// `f(y,y)` for a function that only looks at the first and changes the second: it is to see what `y` was all the time,
		// so it looks at a copy. (There is one `y` more than there was, which the frontend allows if it knows how to forget it.)
		{
			string holder(Expression a){
				if(auto l=cast(void*)a in lifted) return l.column||l.tree?l.code:null;
				a=bare(a);
				return isColumn(a)?columnOf(a):isTree(a)?treeOf(a):null;
			}
			bool given(size_t i){ return isQuantum(rtIn(inst.env,t.params[i].vtype)); }
			if(!t.packed) foreach(i,a;t.args) if(t.params[i].isConst&&given(i)) if(auto h=holder(a)){
				bool changed=false;
				foreach(j,b;t.args) if(j!=i&&!t.params[j].isConst&&given(j)&&holder(b)==h) changed=true;
				if(!changed) continue;
				bool skip;
				auto ct=passed(paramCTy(inst,t.params[i],a,skip));
				if(skip) continue;
				if(columnar(ct)){
					auto tmp=tempColumn();
					intoColumn(tmp,a,ct);
					lifted[cast(void*)a]=Lifted(tmp,true,ct);
				}else{
					auto tmp=tempTree(ct);
					line(format("%s = qDupAll(%s);",tmp,h));
					lifted[cast(void*)a]=Lifted(tmp,false,ct,true);
				}
			}
		}
		// (It reads the witnesses of what the arguments open: see `callArgs`.)
		if(ce.argumentsFirst){
			if(!t.packed) foreach(i,a;t.args[t.square..$]){
				bool skip;
				paramCTy(inst,t.params[t.square+i],a,skip);
				if(skip||mentionsQuantum(a)||cast(void*)a in lifted) continue;
				auto from=cty(ty(a),a);
				auto tmp=freshLocal(from);
				line(tmp~" = "~expr(a)~";");
				lifted[cast(void*)a]=Lifted(tmp,false,from);
			}
			callee();
		}
		auto code=called(inst,callArgs(ce,t,true),ce.loc);
		// What is called can get to a `dump`, which prints this function's variables too (see `emitDump`).
		return framed(inst,code,ce);
	}
	void breturn(ReturnExp re){
		if(tracing&&openRounds.length&&!apart&&!retBlocks.length){
			line("{"); indent++;
			line("scope(success){"); indent++;
			tracedReturn(); indent--;
			line("}");
			auto left=openRounds;
			openRounds=null;
			scope(exit) openRounds=left;
			breturn(re); indent--;
			line("}");
			return;
		}
		Expression rhs=bare(re.e);
		auto ce=cast(CallExp)rhs;
		if(ce&&dispatch(ce)) ce=null;
		auto tg=ce?target(ce):Target.init;
		// Each block of a quantum condition returns for its own rows only:
		// see `returningIte`.
		immutable inBlock=retBlocks.length!=0;
		if(mask!="null"||(apart&&(!inBlock||apart!=retBlocks[$-1].apart))) unsupported(re,"return under a quantum condition");
		if(!inBlock&&tg.inst&&needsBranch(tg.inst)&&rhs is re.e){
			auto cod=codOf(tg.inst);
			if(isQuantum(cod)==retQuantum&&retQuantum&&(!isFunTy(cod)||fnQ(curRet))&&retCTy(tg.inst,re).key()==curRet.key()){
				auto code=bcall(ce,tg);
				line("{ auto r = "~code~";"~(givesColumn(curRet)?cameBack(null):cameBackIn()));
				flags(ce.arg);
				line("return r; }");
				return;
			}
		}
		lift(re.e);
		if(!retQuantum){
			hoistOnce(re.e);
			if(mentionsQuantum(re.e)){
				// A value of a classical type that is made of quantum
				// variables (an array of no qubits): the same in every row.
				if(!rowwise(re.e)) unsupported(re,"classical result computed from quantum variables");
				auto tmp=freshLocal(curRet);
				kernelBlock((){
					kernelProbes=true; kernelAnyRow=true;
					line("if(qProbing) "~tmp~" = slqDup("~exprAs(re.e,curRet,true)~");");
				});
				flags(re.e);
				if(inBlock){ if(retHolder.length) line(retHolder~" = "~tmp~";"); leaveBlock(re); return; }
				line("return "~tmp~";");
				return;
			}
			if(inBlock){
				auto v=exprAs(re.e,curRet,true);
				if(retHolder.length) line(retHolder~" = "~v~";");
				else line("cast(void)("~v~");");
				leaveBlock(re);
				return;
			}
			sstmt(re);
			return;
		}
		if(!rowwise(re.e)) unsupported(re,"return on a superposition");
		if(givesColumn(curRet)){
			// A variable that is returned goes as the column that it is; any
			// other value gets a column, which is live before what it was
			// computed from ends.
			string col=null;
			if(sameColumn(curRet,cty(ty(re.e),re.e))&&cty(ty(re.e),re.e).key()==curRet.key()){
				if(auto l=cast(void*)re.e in lifted){ if(l.column) col=l.code; }
				else if(auto id=cast(Identifier)re.e){ if(isColumn(re.e)&&!(id.constLookup||id.implicitDup)) col=columnOf(re.e); }
			}
			if(!col) if(auto held=heldBy(re.e,curRet)){
				if(curRet.kind==K.wide) held~=".c";
				if(!inBlock){ line("return "~held~";"); return; }
				col=tempColumn();
				line(col~" = "~held~";");
			}
			if(!col){
				col=tempColumn();
				if(curRet.kind==K.mod) line(col~".n = "~modCode(curRet,re)~";");
				kernelBlock((){
					kernelWrites[col]=true;
					line(colWrite(col,curRet,exprAs(re.e,curRet)));
				});
				line(col~".live=true;");
				flags(re.e);
			}
			// (The column is given away: its name gets another, for what is released at the end.)
			if(inBlock){
				line(format("{ auto r = %s; %s = qNew(); qAdopt(%s,r,true); }",col,col,retHolder));
				rebound(col); rebound(retHolder);
				leaveBlock(re);
				return;
			}
			line(format("{ auto r = %s; %s = qNew(); return r; }",col,col));
			return;
		}
		// A value of more than one column is given back as what holds it: the
		// variable's own columns if a variable is returned, else columns that
		// are made for the value.
		string var=null;
		auto vt=cty(ty(re.e),re.e);
		if(vt.key()==curRet.key()){
			if(auto l=cast(void*)re.e in lifted){ if(l.tree&&l.t.key()==curRet.key()) var=l.code; }
			else if(auto id=cast(Identifier)re.e){ if(isTree(re.e)&&!(id.constLookup||id.implicitDup)) var=treeOf(re.e); }
		}
		if(!var) if(auto held=heldBy(re.e,curRet)){
			if(!inBlock){ line("return "~held~";"); return; }
			var=tempTree(curRet);
			line(format("%s = %s;",var,held));
		}
		if(!var){
			var=tempTree(curRet);
			hoistClassical(re.e);
			kernelBlock((){
				auto v=treeLocal(var,"v"~var,curRet,true);
				line(v~" = "~exprAs(re.e,curRet)~";");
			});
			flags(re.e);
		}
		if(inBlock){
			line(format("qRebind(%s,qTake(%s));",retHolder,var));
			rebound(var); rebound(retHolder);
			leaveBlock(re);
			return;
		}
		line(format("return qTake(%s);",var));
	}
	// Order of two values of a type, as the interpreter sorts the terms of a state.
	string lessCode(Expression type,string a,string b,long[] place=null){
		int level=0;
		for(;;){
			if(auto ct=cast(ClassicalTy)type) type=ct.inner;
			else if(bindsType(cast(UnionTy)type)) type=memberType(cast(UnionTy)type,null,place,level++);
			else if(auto ut=cast(UnionTy)type){ if(carries(ut)){ a="("~a~").f0"; b="("~b~").f0"; } type=ut.cod; }
			else break;
		}
		auto t=cty(type,type,place);
		if(t.never) return "false"; // (there is no value of the type ⊥)
		final switch(t.kind){
			case K.scalar: return t.bits==64&&!t.signed?format("(cast(ulong)%s<cast(ulong)%s)",a,b):format("(%s<%s)",a,b);
			case K.bits: return format("(slqRev(%s,%s)<slqRev(%s,%s))",a,t.bits,b,t.bits);
			case K.big,K.wide,K.rat,K.real_,K.mod: return format("(%s<%s)",a,b);
			case K.cplx: return "false"; // (always classical, so the same in every term of a state)
			case K.array:
				auto et=elementOf(type);
				enforce(et!is null,"slq2d: cannot order values of type "~type.toString());
				auto x=format("x%s",place.length), y=format("y%s",place.length);
				if(hasFn(t)) return format("slqLessIn!((%s,%s)=>%s)(%s,%s)",x,y,lessCode(et,x,y,place~-1L),a,b);
				return format("slqLessBy!((%s,%s)=>%s)(%s,%s)",x,y,lessCode(et,x,y,place~-1L),a,b);
			case K.fn: return lessClosure(shapeList[t.fn],a,b);
			case K.sum:
				string less="false";
				auto types=distinct(optionsOf(type));
				foreach_reverse(k,x;types) less=format("(%s.tag==%s?%s:%s)",a,k,lessCode(x,format("%s.f%s",a,k),format("%s.f%s",b,k),place),less);
				return format("(%s.tag!=%s.tag?%s.tag<%s.tag:%s)",a,b,a,b,less);
			case K.tuple: break;
		}
		// (Types as values are the same in every term of a state: any order of them will do.)
		if(t.typeVal) return format("(%s.text<%s.text)",a,b);
		auto tt=type.isTupleTy();
		enforce(tt&&tt.length==t.elems.length,"slq2d: cannot order values of type "~type.toString());
		string r="false";
		foreach_reverse(i;0..tt.length){
			auto x=format("%s.f%s",a,i), y=format("%s.f%s",b,i);
			r=lessThen(t.elems[i],(x,y)=>lessCode(tt[i],x,y,place~cast(long)i),x,y,r);
		}
		return r;
	}

	// A value of one representation as another. Silq inserts no node for
	// subtyping (an integer used as a rational, a vector as an array), so every
	// such boundary goes through here: convert, or fail loudly. As in the
	// simulator, a number keeps its kind across such a boundary, and only an
	// `explicit` conversion (an annotation, a return, a join of branches)
	// turns an exact number of type ℝ into a float.
	string coerce(string code,CTy from,CTy to,Expression at,bool explicit=false){
		// (What the type of the value was: a value of a union can need it, see `repack`.)
		auto savedPacking=packing;
		scope(exit) packing=savedPacking;
		if(!packing&&(pairs(to)||to.outer)) packing=convertedType(at,from);
		if(to.outer&&!to.pair&&packing) to=withWitness(to);
		// What has the type ⊥ never gets as far as being converted; and no
		// value can be converted to it, which the simulator says when it tries.
		if(from.never) return to.never?code:format("slqNever!(%s)(%s)",to.cname(),code);
		if(empty(from)&&from.key()!=to.key()) return format("slqNever!(%s)(slqNeverOf(false,0,%s))",to.cname(),code);
		if(to.never){
			string what=null;
			if(auto ta=cast(TypeAnnotationExp)at) if(ta.e&&ta.e.type) what=ta.e.type.toString();
			// (The simulator names the type of the value: an integer is a `!ℤ` to it.)
			if(what=="!ℕ") what="!ℤ";
			auto message=dString("cannot convert `"~(what?what:"a value")~"` to `⊥`");
			// (With the numbers that a length or a width is while the program runs.)
			if(auto ta=cast(TypeAnnotationExp)at) if(what&&{ foreach(id;ta.e.type.freeIdentifiers) return true; return false; }()){
				immutable mark=lines.length, depth=indent, saved=anyNumber;
				anyNumber=true;
				scope(exit) anyNumber=saved;
				try message=format("\"cannot convert `\"~(%s).text~\"` to `⊥`\"",typeValueOf(rt(ta.e.type),at));
				catch(Exception){ lines.length=mark; indent=depth; }
			}
			return format("slqNoValue(%s,%s,%s)",code,message,at?siteCode(at.loc,failsClassically(at,"slqNoValue")):"0");
		}
		if(from.pair||to.pair) return repack(code,from,to,at,explicit);
		if((from.kind==K.sum||to.kind==K.sum)&&from.key()!=to.key()) return from.kind==K.sum?unpick(code,from,to,at,explicit):pick(code,from,to,at,explicit);
		if(from.key()==to.key()){
			if(to.kind==K.real_) return explicit?"slqFloat("~code~")":code;
			if(to.kind==K.cplx) return explicit?"slqComplex("~code~")":code;
			if(to.kind==K.wide&&to.param !is null&&from.param !is to.param) return norm(to,code,at);
			if(to.kind==K.mod&&explicit&&from.param !is to.param){
				// Another way to write the modulus: it has to be the same number.
				code=format("slqSameModulus(%s,%s,%s)",code,modCode(to,at),(from.star?1:0)|(to.star?2:0));
			}
			if(to.kind==K.mod&&to.star&&!from.star&&explicit) return "slqUnit("~code~")";
			// An aggregate that already has the type is left alone, also by the
			// simulator: its components keep the kinds they have. (Residues in it have to be residues of the modulus.)
			if(explicit&&(to.kind==K.tuple||to.kind==K.array)&&!sameModuli(from,to)){
				auto whole=format("t%s",tmpCounter++);
				line("auto "~whole~" = "~code~";");
				moduliIn(whole,from,to,at);
				return whole;
			}
			return code;
		}
		if(to.kind==K.scalar&&to.truth&&explicit&&!(from.kind==K.scalar&&from.bits==1)&&from.kind!=K.tuple&&from.kind!=K.array&&from.kind!=K.fn){
			// Any number becomes a truth value by being non-zero.
			final switch(from.kind){
				case K.scalar,K.bits: return "(cast(long)(("~code~")!=0))";
				case K.big,K.wide: return "(cast(long)(("~code~")!=Z(0)))";
				case K.mod: return "(cast(long)(("~code~").v!=Z(0)))";
				case K.rat: return "(cast(long)(("~code~").num!=Z(0)))";
				case K.real_,K.cplx: return "(cast(long)!("~code~").isZero())";
				case K.tuple,K.array,K.fn,K.sum: assert(0);
			}
		}
		// The value as an unbounded integer, if it is an integer.
		string z=null;
		if(from.kind==K.scalar) z=from.bits==64&&!from.signed?"Z.fromU(cast(ulong)("~code~"))":from.bits<=62?tiny(code):"Z("~code~")";
		else if(from.kind==K.big||from.kind==K.wide) z=code;
		else if(from.kind==K.mod) z="("~code~").v";
		// A complex number is converted like the real number that it has to be then.
		if(from.kind==K.cplx&&to.kind!=K.cplx&&to.kind!=K.tuple&&to.kind!=K.array&&to.kind!=K.fn)
			return coerce(format("slqRealPart(%s,\"%s\")",code,to.kind==K.real_?"ℝ":to.kind==K.rat?"ℚ":"ℤ"),CTy(K.real_),to,at,explicit);
		final switch(to.kind){
			case K.scalar:
				if(from.kind==K.scalar) return wrap(to,code);
				if(from.kind==K.bits&&from.bits==to.bits) return wrap(to,code);
				// (Bits as an integer of another width: the simulator fails when the conversion runs.)
				if(from.kind==K.bits&&!to.truth) return mismatch(code,to,"fixed-size integer");
				if(from.kind==K.tuple&&!to.truth&&from.elems.length<=64&&from.elems.all!(x=>x.kind==K.scalar&&x.bits==1))
					return coerce(coerce(code,from,CTy(K.bits,cast(int)from.elems.length,false),at,explicit),CTy(K.bits,cast(int)from.elems.length,false),to,at,explicit);
				if(from.kind==K.array&&!to.truth&&from.elems[0].kind==K.scalar&&from.elems[0].bits==1) return wrap(to,format("slqBitsToZ(%s,%s,%s).low()",code,to.bits,to.signed));
				// (A residue read as an integer of a width, `x pun uint[3]`: the width has to be that of the modulus.)
				if(from.kind==K.mod&&!to.truth) return wrap(to,format("slqModToWord(%s,%s).low()",code,to.bits));
				BigInt known;
				if(z&&isBigLiteral(z,known)) return wrap(to,intLiteral(low64(known),to));
				if(z) if(auto w=wordIn(z)) return wrap(to,w);
				if(z) return wrap(to,"("~z~").low()");
				if(from.kind==K.rat||from.kind==K.real_) return wrap(to,"slqRound("~code~").low()");
				break;
			case K.bits:
				if(from.kind==K.scalar&&from.bits==to.bits) return code;
				if((from.kind==K.scalar&&!from.truth)||(from.kind==K.bits&&from.bits!=to.bits)) return mismatch(code,to,"vector");
				if(from.kind==K.tuple&&from.elems.length!=to.bits) return mismatch(code,to,"vector");
				break;
			case K.big:
				if(z) return z;
				if(from.kind==K.rat||from.kind==K.real_) return "slqRound("~code~")";
				break;
			case K.wide:
				if(z&&to.param is null) return z; // as it is: see `passed`
				if(from.kind==K.mod) return norm(to,format("slqModToWord(%s,%s)",code,widthCode(to,at)),at);
				if(z) return norm(to,z,at);
				if(from.kind==K.array&&from.elems[0].kind==K.scalar&&from.elems[0].bits==1) return format("slqBitsToZ(%s,%s,%s)",code,widthCode(to,at),to.signed);
				if(from.kind==K.bits) return norm(to,format("slqBitsOfWidth(Z(%s),%s,%s)",code,from.bits,widthCode(to,at)),at);
				if(from.kind==K.tuple&&from.elems.length<=64&&from.elems.all!(x=>x.kind==K.scalar&&x.bits==1))
					return coerce(coerce(code,from,CTy(K.bits,cast(int)from.elems.length,false),at,explicit),CTy(K.bits,cast(int)from.elems.length,false),to,at,explicit);
				break;
			case K.rat:
				if(z) return "Q("~z~")";
				if(from.kind==K.real_) return "slqToQ("~code~")";
				break;
			case K.real_:
				if(z) return (explicit?"slqFloat(Q(":"R(Q(")~z~"))";
				if(from.kind==K.rat) return (explicit?"slqFloat(":"R(")~code~")";
				break;
			case K.cplx:
				// What is not complex stays what it is until something asks for a complex number.
				if(z) return (explicit?"slqComplex(X(R(Q(":"X(R(Q(")~z~(explicit?"))))":")))");
				if(from.kind==K.rat) return (explicit?"slqComplex(X(R(":"X(R(")~code~(explicit?")))":"))");
				if(from.kind==K.real_) return (explicit?"slqComplex(X(":"X(")~code~(explicit?"))":")");
				break;
			case K.mod:
				// (An integer of a width read as a residue, `x pun ℤmod[5]`: it has to be
				// one of the residues as they are written, in the width of the modulus.)
				if((from.kind==K.scalar&&!from.truth)||(from.kind==K.wide&&from.param !is null)){
					auto m=format("slqWordToMod(%s,%s,%s)",z,from.kind==K.scalar?text(from.bits):widthCode(from,at),modCode(to,at));
					return to.star?"slqUnit("~m~")":m;
				}
				if(z){ auto m=format("slqResidue(%s,%s)",modCode(to,at),z); return to.star?"slqUnit("~m~")":m; }
				break;
			case K.array,K.tuple,K.fn,K.sum: break;
		}
		string fresh(CTy t){ return freshLocal(t); }
		// Items of a fixed-length source, as code.
		string[] items(string src){
			string[] r;
			if(from.kind==K.bits) foreach(i;0..from.bits) r~=format("slqBit(%s,%s,%s)",src,i,from.bits);
			else foreach(i,x;from.elems) r~=format("%s.f%s",src,i);
			return r;
		}
		CTy item(size_t i){ return from.kind==K.bits?CTy.bit():from.elems[i]; }
		// A component, whose type is that component of the type.
		auto whole=packing;
		string part(string x,CTy f,CTy t,long i){
			packing=whole?typeAt(whole,[i]):null;
			scope(exit) packing=whole;
			return coerce(x,f,t,at,explicit);
		}
		if(to.kind==K.array&&(from.kind==K.tuple||from.kind==K.bits)){
			auto src=fresh(from);
			line(src~" = "~code~";");
			string[] r;
			foreach(i,x;items(src)) r~=part(x,item(i),to.elems[0],i);
			return "cast("~to.cname()~")["~r.join(",")~"]";
		}
		if(to.kind==K.tuple&&!to.never&&!to.typeVal&&(from.kind==K.tuple&&!from.never&&!from.typeVal||from.kind==K.bits)&&to.elems.length!=(from.kind==K.bits?from.bits:from.elems.length))
			return mismatch(code,to,to.vec||!to.elems.length?"vector":"tuple");
		// An integer as its bits. (As an array of real numbers they are still
		// exact: the simulator makes that of them, and converts nothing.)
		if(from.kind==K.scalar&&!from.truth&&(to.kind==K.array||to.kind==K.tuple)){
			auto bits=CTy(K.bits,from.bits,false);
			return coerce(code,bits,to,at,false);
		}
		if(to.kind==K.tuple&&(from.kind==K.tuple||from.kind==K.bits)&&to.elems.length==(from.kind==K.bits?from.bits:from.elems.length)){
			auto src=fresh(from),dst=fresh(to);
			line(src~" = "~code~";");
			foreach(i,x;items(src)) line(format("%s.f%s = %s;",dst,i,part(x,item(i),to.elems[i],i)));
			return dst;
		}
		// Bits that are side by side in a tuple, as the bits of one word.
		if(to.kind==K.bits&&from.kind==K.tuple&&from.elems.length==to.bits){
			auto src=fresh(from);
			line(src~" = "~code~";");
			string[] parts;
			// (Each as a truth value: a number that is converted is 1 if it is not zero.)
			auto bit=CTy(K.scalar,1,false);
			bit.truth=true;
			foreach(i,x;from.elems) parts~=format("(cast(long)((cast(ulong)(%s)&1)<<%s))",coerce(format("%s.f%s",src,i),x,bit,at,explicit),i);
			return parts.length?"("~parts.join("|")~")":"0L";
		}
		// A vector whose length is a parameter is an array inside its function but
		// has a fixed length at a call with a literal argument: check and repack.
		if(from.kind==K.array&&to.kind==K.bits&&from.elems[0].word()){
			// Bits of a word that lie at a place that is computed: without an array.
			if(auto inner=argumentsOf(code,"slqBitsSlice")) return format("slqBitsJoined(%s,%s%s)",to.bits,inner,code["slqBitsSlice".length]==placedMark?"":",0");
			return format("slqArrToBits(%s,%s)",code,to.bits);
		}
		if(from.kind==K.array&&to.kind==K.bits&&explicit){
			// Numbers: each is 1 if it is not zero.
			auto bit=CTy(K.scalar,1,false);
			bit.truth=true;
			auto bits=CTy(K.array,0,false,[bit]);
			return coerce(coerce(code,from,bits,at,true),bits,to,at,true);
		}
		if(from.kind==K.array&&to.kind==K.tuple){
			auto src=format("t%s",tmpCounter++),dst=fresh(to);
			locals[src]="const("~from.elems[0].cname()~")[] "~src~";";
			line(src~" = "~code~";");
			line(format("slqCheckLength(%s,%s,%s);",src,to.elems.length,to.vec||!to.elems.length));
			// (The elements are read through a view that also takes a table of the program; what is read is a value of its own.)
			foreach(i,x;to.elems) line(format("%s.f%s = %s;",dst,i,part(format("(cast(%s)slqAt(%s,%s))",from.elems[0].cname(),src,i),from.elems[0],x,i)));
			return dst;
		}
		if(from.kind==K.array&&to.kind==K.array){
			auto src=format("t%s",tmpCounter++),dst=fresh(to),i=format("t%s",tmpCounter++);
			locals[src]="const("~from.elems[0].cname()~")[] "~src~";";
			line(src~" = "~code~";");
			line(format("%s = new %s[%s.length];",dst,to.elems[0].cname(),src));
			line(format("foreach (%s; 0..%s.length) {",i,src)); indent++;
			line(format("%s[%s] = %s;",dst,i,part(format("(cast(%s)%s[%s])",from.elems[0].cname(),src,i),from.elems[0],to.elems[0],0)));
			indent--; line("}");
			return dst;
		}
		// An integer of a width that is computed, as its bits.
		if(from.kind==K.wide&&from.param !is null&&(to.kind==K.array||to.kind==K.bits||to.kind==K.tuple)){
			auto bit=CTy.bit();
			auto bits=CTy(K.array,0,false,[bit]);
			auto code2=format("slqZToBits(%s,%s)",code,widthCode(from,at));
			if(to.kind==K.array&&to.elems[0].key()==bit.key()) return code2;
			return coerce(code2,bits,to,at,false);
		}
		if(from.kind==K.fn&&to.kind==K.fn) return widen(code,shapeList[from.fn],shapeList[to.fn],at);
		unsupported(at,format("conversion from %s to %s",from.key(),to.key()));
		assert(0);
	}
	// Values of union types that have their witness beside them (`carries`).
	// One that becomes a value of its member, or of another type, leaves the
	// witness behind; one of another union with the same binder keeps it.
	// What becomes a value of such a union needs a witness: the one that the
	// frontend finds for the type that the value had before (`packing`, or
	// the type of the expression that is converted), computed here, or, as in
	// the simulator, what the lengths of the value say.
	Expression packing;
	static bool pairs(CTy t){ return t.pair||t.kind==K.sum||t.elems.any!(e=>pairs(e)); }
	// A value of a type that is one of several (see `optionsOf`), as a value
	// of another type: what each of its types becomes. Which it is, the value
	// says; the types that cannot become the other are not the one, or the
	// frontend would not have the conversion.
	string unpick(string code,CTy from,CTy to,Expression at,bool explicit){
		auto src=freshLocal(from), dst=freshLocal(to);
		line(src~" = "~code~";");
		auto types=from.param?distinct(optionsOf(from.param)):null;
		auto was=packing;
		scope(exit) packing=was;
		line(format("switch (%s.tag) {",src)); indent++;
		foreach(k,x;from.elems){
			line(format("case %s: {",k)); indent++;
			immutable mark=lines.length;
			try{
				packing=k<types.length?types[k]:null;
				auto v=coerce(format("%s.f%s",src,k),x,to,at,explicit);
				line(format("%s = %s;",dst,v));
			}catch(Unsupported){
				lines.length=mark; lines.assumeSafeAppend();
				line("slqFail(\"a value of another type\");");
			}
			line("break;");
			indent--; line("}");
		}
		line("default: assert(0,\"slq: a value of no type\");");
		indent--; line("}");
		return dst;
	}
	// A value as one of a type that is one of several: of the type that it
	// has, where that is among them; else the type is picked here as the
	// program picks it, or it is the only one that the value can become.
	string pick(string code,CTy from,CTy to,Expression at,bool explicit){
		auto was=packing;
		scope(exit) packing=was;
		auto all=to.param?optionsOf(to.param):null;
		auto types=distinct(all);
		string into(size_t k){
			auto src=freshLocal(from), dst=freshLocal(to);
			line(src~" = "~code~";");
			packing=was;
			line(format("%s = %s.init; %s.tag = %s; %s.f%s = %s;",dst,to.cname(),dst,k,dst,k,coerce(src,from,to.elems[k],at,explicit)));
			return dst;
		}
		if(was) foreach(k,x;types) if(x==was) return into(k);
		// (By how it is laid out: of two types that are laid out alike, either will do.)
		string alike(){
			foreach(k,x;to.elems) if(x.key()==from.key()) return into(k);
			return null;
		}
		if(!types.length){
			if(auto r=alike()) return r;
			unsupported(at,"value of a type that is one of several, which are not known here");
		}
		string index=null;
		auto t=unclassical(to.param);
		packing=null;
		try{
			if(auto ie=cast(IndexExp)t) index="("~exprAs(ie.a,CTy(K.big,0,true))~").toLong()";
			else if(auto ite=cast(IteExp)t) index="("~exprAs(ite.cond,CTy.bit())~"?0L:1L)";
		}catch(Exception){ index=null; } // (it mentions what is not here)
		if(index){
			auto src=freshLocal(from), dst=freshLocal(to);
			line(src~" = "~code~";");
			line(format("%s = %s.init;",dst,to.cname()));
			line(format("switch (%s) {",index)); indent++;
			foreach(k,x;types){
				string cases;
				foreach(j,y;all) if(y==x) cases~=format("case %s: ",j);
				line(cases~"{"); indent++;
				immutable mark=lines.length;
				try{
					packing=was;
					auto v=coerce(src,from,to.elems[k],at,explicit);
					line(format("%s.tag = %s; %s.f%s = %s;",dst,k,dst,k,v));
				}catch(Unsupported){
					lines.length=mark; lines.assumeSafeAppend();
					line("slqFail(\"a value of another type\");");
				}
				line("break;");
				indent--; line("}");
			}
			line("default: slqFail(\"index out of bounds\");");
			indent--; line("}");
			return dst;
		}
		size_t[] fitting;
		if(was) foreach(k,x;types) if(isSubtype(was,x)) fitting~=k;
		if(fitting.length==1) return into(fitting[0]);
		if(auto r=alike()) return r;
		unsupported(at,"value of a type that is one of several, which are not told apart here");
		assert(0);
	}
	// The type of the value that is converted at an expression, if that is its value.
	Expression convertedType(Expression at,CTy from){
		if(!at||!at.type) return null;
		if(auto ta=cast(TypeAnnotationExp)at) if(ta.e&&ta.e.type&&sameLayout(ty(ta.e),ta.e,from)) return ty(ta.e);
		return sameLayout(ty(at),at,from)?ty(at):null;
	}
	// (A residue of another modulus is laid out the same way, but has to be found out about.)
	bool sameModuli(CTy a,CTy b){
		if(a.kind==K.mod&&b.kind==K.mod&&a.param !is b.param){
			BigInt m,n;
			if(!a.param||!b.param) return false;
			return a.param==b.param||constValue(a.param,m)&&constValue(b.param,n)&&m==n;
		}
		if(a.elems.length==b.elems.length) foreach(i,x;a.elems) if(!sameModuli(x,b.elems[i])) return false;
		return true;
	}
	// Statements that look at the residues in a value for that.
	void moduliIn(string value,CTy from,CTy to,Expression at){
		if(to.kind==K.mod) line(format("cast(void)(slqSameModulus(%s,%s,%s));",value,modCode(to,at),(from.star?1:0)|(to.star?2:0)));
		else if(to.kind==K.array){
			auto part=format("e%s",tmpCounter++);
			line("foreach("~part~";"~value~"){"); indent++;
			moduliIn(part,from.elems[0],to.elems[0],at);
			indent--; line("}");
		}else foreach(i,x;to.elems) if(!sameModuli(from.elems[i],x)) moduliIn(format("%s.f%s",value,i),from.elems[i],x,at);
	}
	bool sameLayout(Expression type,Expression e,CTy t){
		try return cty(type,e).key()==t.key();
		catch(Exception) return false;
	}
	static bool sameBinder(UnionTy a,UnionTy b){
		if(a is b) return true;
		if(!a||!b||!a.name||!b.name||!isSubtype(a.dom,b.dom)&&!isSubtype(b.dom,a.dom)) return false;
		auto n=a.freshName(b);
		auto x=a.relabel(n).cod, y=b.relabel(n).cod;
		if(isSubtype(x,y)||isSubtype(y,x)) return true;
		auto z=namedLike(y,x);
		return z !is y&&(isSubtype(x,z)||isSubtype(z,x));
	}
	// A type with the variables that another type mentions where it mentions
	// some of the same names: the result type of a function has its
	// parameters as the type binds them, what the function returns has them as
	// its variables, and the frontend does not take the one for the other.
	static Expression namedLike(Expression t,Expression like){
		MapSX!(Id,Expression) subst;
		foreach(i;t.freeIdentifiers) foreach(j;like.freeIdentifiers) if(i.id==j.id&&i.meaning !is j.meaning){ subst[i.id]=j; break; }
		return subst.length?t.substitute(subst):t;
	}
	// A representation with what it takes from the type as another type of the same layout says it.
	// A tuple or an array of a union whose witness the lengths in the value
	// say, with a union inside that mentions it (`⋃[n:!ℕ]. !ℕ^n × ⋃[m:!ℕ].
	// !int[n+m]`): with the witness of a value of the type `packing` in its place.
	// (`sizedBy`: or with a width or a modulus that mentions it.)
	static bool sizedBy(CTy t,Id witness){
		if((t.kind==K.wide||t.kind==K.mod)&&t.param&&t.param.hasFreeVar(witness)) return true;
		return (t.kind==K.tuple||t.kind==K.array)&&!t.typeVal&&t.elems.any!(x=>sizedBy(x,witness));
	}
	CTy withWitness(CTy to){
		Expression t=to.outer;
		to.outer=null;
		for(auto u=cast(UnionTy)unclassical(t);u&&!carries(u);u=cast(UnionTy)unclassical(t)){
			UnionTy relabeled;
			auto found=unionWitness(packing,u,relabeled);
			if(!found) if(auto c=packing.getClassical()) found=unionWitness(c,u,relabeled);
			if(!found) return to;
			t=relabeled.name?relabeled.cod.substitute(relabeled.name,found):relabeled.cod;
		}
		return withType(to,t);
	}
	CTy withType(CTy t,Expression type){
		type=unclassical(type);
		if(auto ut=cast(UnionTy)type){
			if(!t.pair) return withType(t,ut.cod);
			// (The unions whose witnesses the value says are not there in the representation.)
			Expression outer=null;
			if(!carries(ut)){
				outer=ut;
				while(ut&&!carries(ut)) ut=cast(UnionTy)unclassical(ut.cod);
				if(!ut) return t;
			}
			t.outer=outer; t.param=ut;
			t.elems=t.elems.dup;
			t.elems[0]=withType(t.elems[0],ut.cod);
			return t;
		}
		if(t.kind==K.wide){ if(auto it=isFixedIntTy(type)) t.param=it.bits; return t; }
		if(t.kind==K.mod){ if(auto zm=isℤmodTy(type)) t.param=zm.N; return t; }
		if(t.kind==K.array||t.kind==K.tuple){
			t.elems=t.elems.dup;
			foreach(i,ref e;t.elems) if(auto et=typeAt(type,[cast(long)i])) e=withType(e,et);
		}
		return t;
	}
	string repack(string code,CTy from,CTy to,Expression at,bool explicit){
		if(from.pair&&to.pair&&(corresponding||sameBinder(cast(UnionTy)from.param,cast(UnionTy)to.param))){
			if(from.key()==to.key()) return code;
			auto src=freshLocal(from), dst=freshLocal(to);
			line(src~" = "~code~";");
			line(format("%s.f0 = %s; %s.f1 = %s;",dst,coerce(src~".f0",from.elems[0],to.elems[0],at,explicit),dst,coerce(src~".f1",from.elems[1],to.elems[1],at)));
			return dst;
		}
		if(from.pair){
			auto src=freshLocal(from);
			line(src~" = "~code~";");
			auto saved=packing;
			scope(exit) packing=saved;
			packing=null;
			auto inner=from.elems[0];
			VarDecl witness=null;
			scope(exit) if(witness) given.remove(cast(void*)witness);
			if(pairs(to)) if(auto fu=cast(UnionTy)from.param) if(fu.name){
				// (A part keeps the witness of the whole: a `𝔹×(⋃[n:!ℕ]. !int[n+2])` out of a `⋃[n:!ℕ]. 𝔹×!int[n+2]`. The type says it.)
				auto name=new Identifier(Id.intern(format("`of%s",tmpCounter++)));
				auto loc=at?at.loc:fu.loc;
				name.loc=loc;
				witness=new VarDecl(name);
				witness.vtype=fu.dom; witness.loc=loc;
				witness.setSemCompleted();
				auto use=new Identifier(name.id);
				use.loc=loc; use.meaning=witness; use.type=fu.dom; use.constLookup=true;
				use.setSemCompleted();
				given[cast(void*)witness]=Bound(src~".f1",from.elems[1]);
				packing=fu.cod.substitute(fu.name,use);
				inner=withType(inner,packing);
			}
			return coerce(src~".f0",inner,to,null,explicit);
		}
		auto ut=cast(UnionTy)to.param;
		enforce(ut!is null,"slq2d: internal error: a pair without its union");
		auto was=packing;
		scope(exit) packing=was;
		// (The type as the program states it, if this is the value of an expression and not a part of one.)
		Expression stated=null, open=null;
		if(was&&at&&at.type){
			auto e=at;
			if(ty(e) is was) stated=statedType(e);
			if(!stated) if(auto ta=cast(TypeAnnotationExp)at) if(ta.e&&ta.e.type&&ty(ta.e) is was) e=ta.e;
			if(ty(e) is was){ if(!stated) stated=statedType(e); open=beforeConstants(e.type); }
		}
		packing=null; // (what is computed for the witness has types of its own)
		auto src=freshLocal(from), dst=freshLocal(to);
		line(src~" = "~code~";");
		string witness=null;
		Expression member=null;
		if(was){
			UnionTy relabeled;
			Expression search(UnionTy u){
				Expression found=null;
				if(open) found=unionWitness(open,u,relabeled,null,stated);
				if(!found) found=unionWitness(was,u,relabeled,null,stated);
				// (The type of a part, with the constants that the function was given: see `picks`.)
				if(!found) if(auto v=cast(UnionTy)rt(u)) if(v !is u) found=unionWitness(was,v,relabeled,null,stated);
				if(!found) if(auto c=was.getClassical()) found=unionWitness(c,u,relabeled);
				if(!found) if(auto v=cast(UnionTy)namedLike(u,was)) if(v !is u) found=unionWitness(was,v,relabeled,null,stated);
				return found;
			}
			// (Its type can mention what the unions around it bind.)
			if(to.outer){
				auto own=ut;
				size_t depth(Expression t){ size_t n=0; for(auto u=cast(UnionTy)unclassical(t);u;u=cast(UnionTy)unclassical(u.cod)) n++; return n; }
				auto t=to.outer;
				while(t&&depth(t)>depth(own)){
					auto u=cast(UnionTy)unclassical(t);
					auto found=search(u);
					t=found?relabeled.name?relabeled.cod.substitute(relabeled.name,found):relabeled.cod:null;
				}
				if(t) if(auto u=cast(UnionTy)unclassical(t)) ut=u;
			}
			auto found=search(ut);
			if(found&&found.type&&found.freeIdentifiers.all!(id=>id.meaning!is null)){
				try witness=exprAs(found,to.elems[1]);
				catch(Exception){ witness=null; } // (it mentions what is no longer there)
				if(witness) member=relabeled.name?relabeled.cod.substitute(relabeled.name,found):relabeled.cod;
			}
		}
		if(!witness) witness=witnessOf(ut,ut.cod,src,from,to.elems[1],at);
		if(!witness) unsupported(at,"union witnesses ("~ut.toString()~")");
		line(format("%s.f1 = %s;",dst,witness));
		// The member, with the witness where the type mentions it: in a width, a modulus,
		// and in another union where this one binds more than one name.
		auto mt=to.elems[0];
		if(member) mt=withType(mt,member);
		packing=was;
		line(format("%s.f0 = %s;",dst,coerce(src,from,mt,at,explicit)));
		return dst;
	}
	// A conversion between lengths that are not the same: the value is
	// computed, and then the conversion fails as in the simulator.
	string mismatch(string code,CTy to,string what){
		line("cast(void)("~code~");");
		line(format("slqFail(\"length mismatch for conversion to %s\");",what));
		if(to.kind==K.tuple&&!to.elems.length&&!to.typeVal&&!to.never) return to.cname()~"()";
		return freshLocal(to);
	}
	string exprAs(Expression e,CTy to,bool explicit=false){
		if(to.kind==K.scalar&&!to.truth) if(auto w=smallWord(e)) return wrap(to,w);
		return coerce(expr(e),cty(ty(e),e),to,e,explicit);
	}

	// The conversions that the frontend records where control flow joins: a
	// variable that the branches left with different types continues with
	// their join, and the simulator converts it at the end of each branch.
	// Whether values of a type have functions in them.
	bool holdsFunctions(Expression t){
		if(!t) return false;
		if(isFunTy(t)) return true;
		long[][] places;
		fnPlaces(t,null,places);
		return places.length!=0;
	}
	// How a variable is laid out as one of its declarations: the functions
	// in it are those that the declaration holds. False if that is not known.
	bool declCTy(Declaration d,Expression type,out CTy r){
		auto saved=shapeSource;
		shapeSource=(long[] place)=>heldAt(d,place);
		scope(exit) shapeSource=saved;
		try r=cty(type,null); catch(Unsupported){ return false; }
		return true;
	}
	// A variable that holds functions goes on as another declaration, after
	// a block or where a loop starts, which can hold more functions than
	// the one before: the value moves to where a value of the new
	// declaration is kept, and says there which function it is.
	bool functionsDiffer(Declaration was,Declaration now,Expression from,Expression to){
		CTy f,t;
		// (What is known afterwards and not known before is refused: see `convertFunctions`.)
		return declCTy(now,to,t)&&(!declCTy(was,from,f)||f.key()!=t.key());
	}
	void convertFunctions(Declaration was,Declaration now,Expression from,Expression to,Expression at){
		CTy f,t;
		// (Not known what it holds afterwards: every use of it is refused.)
		if(!declCTy(now,to,t)) return;
		if(!declCTy(was,from,f)) unsupported(at,"variable `"~was.getName~"` that holds a function that is not known, where its block ends");
		if(f.key()==t.key()) return;
		convertVariable(was.getName,from,to,f,t,at,false);
	}
	bool needsClose(Scope sc){
		if(!sc) return false;
		// (A witness of the merge gets its value at the end of each block, also of one without statements.)
		if(auto bs=cast(BlockScope)sc) if(bs.mergeWitnesses.length) return true;
		foreach(merged;sc.mergedVars) if(merged.mergedInto){
			auto from=rt(typeForDecl(merged)),to=rt(typeForDecl(merged.mergedInto));
			if(!from||!to) continue;
			if(holdsFunctions(to)){ if(functionsDiffer(merged,merged.mergedInto,from,to)) return true; continue; }
			try{
				auto f=cty(from,null),t=cty(to,null);
				if((branch&&isQuantum(from))!=(branch&&isQuantum(to))) return true;
				if(slotClass(f)!=slotClass(t)||t.kind==K.real_||t.kind==K.cplx) return true;
			}catch(Exception){}
		}
		return false;
	}
	void closeScope(Scope sc,bool onlyWider=false){
		if(!sc) return;
		// Where the blocks of a condition leave a variable with types that
		// differ in what only the blocks know (a length), the variable goes
		// on with the type of a union, opened: its witnesses are constants
		// of the scope around, which each block gives its value at its end.
		if(auto bs=cast(BlockScope)sc) foreach(w;bs.mergeWitnesses){
			auto wt=cty(w[0].vtype,null);
			auto v=exprAs(w[1],wt);
			line(local(w[0].getName,wt,true)~" = "~v~";");
		}
		foreach(merged;sc.mergedVars) if(merged.mergedInto){
			auto from=rt(typeForDecl(merged)),to=rt(typeForDecl(merged.mergedInto));
			if(!from||!to) continue;
			if(holdsFunctions(to)){ convertFunctions(merged,merged.mergedInto,from,to,null); continue; }
			if(onlyWider&&from==to) continue;
			CTy f,t;
			try{ f=cty(from,null); t=cty(to,null); }catch(Exception){ continue; }
			convertVariable(merged.getName,from,to,f,t,null,true);
		}
	}
	// A variable from outside whose type a loop widens at its start.
	CompoundExp loopEntered; // the loop with this body has had that done to its variables before
	void loopEntry(CompoundExp bdy){
		auto bs=bdy?cast(BlockScope)bdy.blscope_:null;
		if(!bs||bdy is loopEntered) return;
		foreach(c;bs.entryConversions){
			CTy f,t;
			auto from=rt(c[1]),to=rt(c[2]);
			try{ f=cty(from,bdy); t=cty(to,bdy); }catch(Exception){ continue; }
			// The simulator leaves the value as it is here; it only moves to
			// the slot of the wider type.
			convertVariable(c[0].getName,from,to,f,t,bdy,false);
		}
		// A variable that holds functions and that the body changes is, in
		// the body, what it was before or what the body leaves (see `backEdges`).
		foreach(merged;bs.mergedVars) if(merged.mergedInto) foreach(head;bs.splitVars){
			if(head is merged||head.getName!=merged.getName||!head.splitFrom) continue;
			auto type=typeForDecl(head);
			if(!type||!holdsFunctions(rt(type))) continue;
			auto before=typeForDecl(head.splitFrom);
			convertFunctions(head.splitFrom,head,before?rt(before):rt(type),rt(type),bdy);
		}
	}
	// Whether that leaves every variable where it is.
	bool entersPlainly(CompoundExp bdy){
		auto bs=bdy?cast(BlockScope)bdy.blscope_:null;
		if(bs) foreach(c;bs.entryConversions){
			auto from=rt(c[1]),to=rt(c[2]);
			if(holdsFunctions(from)||holdsFunctions(to)) return false;
			try{
				auto f=cty(from,bdy), t=cty(to,bdy);
				if(branch&&isQuantum(from)!=isQuantum(to)||slotClass(f)!=slotClass(t)) return false;
			}catch(Exception){ return false; }
		}
		return true;
	}
	void convertVariable(string name,Expression from,Expression to,CTy f,CTy t,Expression at,bool explicit){
		// (A function is a quantum variable if it holds one.)
		bool fq=branch&&isQuantum(from)&&(f.kind!=K.fn||fnQ(f)), tq=branch&&isQuantum(to)&&(t.kind!=K.fn||fnQ(t));
		auto savedPacking=packing;
		scope(exit) packing=savedPacking;
		packing=from;
		if(tq&&!fq){
			// A classical value becomes a quantum variable: the same in every row.
			// (A type with one value: nothing was stored for it.)
			immutable single=f.kind==K.tuple&&!f.elems.length&&!f.never&&!f.typeVal||f.kind==K.fn&&!carries(shapeList[f.fn]);
			if(kernel!is null){
				// (In a statement per row, each row gives it to its own.)
				if(!single&&slotKey(name,f) !in locals&&slotKey(name,f) !in enclosing) return;
				if(t.kind==K.mod) unsupported(at,"classical variable `"~name~"` that turns quantum inside a per-row statement");
				writeLocal(name,t,true,coerce(single?f.cname()~"()":local(name,f,false),f,t,at));
				quantumBorn[name]=true;
				return;
			}
			if(!single&&slotKey(name,f) !in locals) return;
			if(!columnar(t)){
				// (An array or a tuple: what holds it gets columns with the value in every row.)
				auto var=tree(name,t);
				auto held=single?f.cname()~"()":local(name,f,false);
				line(format("qRebind(%s,qOf!(%s)(%s));",var,trees[var],coerce(held,f,t,at)));
				rebound(var);
				quantumBorn[name]=true;
				return;
			}
			auto col=column(name,t);
			auto src=single?f.cname()~"()":local(name,f,false);
			quantumBorn[name]=true;
			if(t.kind==K.mod){
				auto m=freshLocal(t);
				line(m~" = "~coerce(src,f,t,at)~";");
				line(col~".n = "~m~".n;");
				line(format("qFill(%s,slqModRaw(%s,%s),%s);",col,col,m,mask));
			}else if(t.kind==K.wide) line(format("qFill(%s,slqWideRaw(%s,%s),%s);",col,coerce(src,f,t,at),t.signed,mask));
			else line(format("qFill(%s,%s,%s);",col,coerce(src,f,t,at),mask));
			line(col~".live=true;");
			return;
		}
		if(fq&&tq){
			if(slotClass(f)==slotClass(t)&&columnar(f)==columnar(t)) return;
			// A quantum variable that goes on in another layout (a vector of
			// qubits that a loop takes apart is an array of qubits in the
			// loop): its value moves there row by row.
			if(kernel!is null) unsupported(at,"change of representation of the quantum variable `"~name~"` inside a per-row statement");
			if(mask!="null") unsupported(at,"change of representation of the quantum variable `"~name~"` under a quantum condition");
			immutable fc=columnar(f), tc=columnar(t);
			auto was=fc?"q_"~mangle(name):treeKey(name,f);
			if(fc?was !in columns:was !in treeDefined) return; // never held this representation here
			if(!fc&&was in lent) unsupported(at,"change of representation of a quantum variable that is only lent");
			kernelBlock((){
				auto src=readLocal(name,f,true);
				auto v=coerce(src,f,t,at,explicit);
				if(!fc) kernelTrees[slotKey(name,f)].gone=true;
				writeLocal(name,t,true,v);
			});
			quantumBorn[name]=true;
			if(fc&&!tc) line(was~".live=false;");
			if(tc){ auto col=column(name,t); if(t.kind==K.mod) line(col~".n = "~modCode(t,at)~";"); line(col~".live=true;"); }
			return;
		}
		if(fq&&t.kind==K.tuple&&!t.elems.length&&!t.typeVal&&!t.never&&kernel is null&&mask=="null"){
			// (A vector of qubits that has none from here on, `𝔹^0`: that it has none is looked at, and nothing is kept.)
			immutable fc=columnar(f);
			auto was=fc?"q_"~mangle(name):treeKey(name,f);
			if(fc?was !in columns:was !in treeDefined) return;
			kernelBlock((){
				kernelProbes=true; kernelAnyRow=true;
				line("if(qProbing) cast(void)("~coerce(readLocal(name,f,true),f,t,at,explicit)~");");
			});
			if(fc) line(was~".live=false;");
			else if(was !in lent){ line("qDrop("~was~");"); rebound(was); }
			return;
		}
		if(fq||tq){
			if(slotClass(f)!=slotClass(t)) unsupported(at,"change of representation of the quantum variable `"~name~"`");
			return;
		}
		if(slotClass(f)==slotClass(t)&&explicit&&kinded(t)&&kernel is null){
			// The components are converted unless the value has this type already.
			auto k=slotKey(name,t);
			if(k !in locals&&k !in enclosing) return;
			immutable n=typeNumber(memberFor(to,from));
			line(format("if (%s != %s) { %s = slqOwnKinds(%s); %s = %s; }",askNumber(name),n,k,k,numberName(name),n));
			return;
		}
		if(slotClass(f)==slotClass(t)&&!(explicit&&(t.kind==K.real_||t.kind==K.cplx))) return;
		auto key=slotKey(name,f);
		// (A type with one value, as of `ys := ()` before a loop that appends to `ys`: nothing was stored for it.
		// Nor for a function that holds nothing.)
		immutable single=(f.kind==K.tuple&&!f.elems.length&&!f.never&&!f.typeVal)||(f.kind==K.fn&&!carries(shapeList[f.fn]));
		if(!single&&key !in locals&&key !in enclosing) return; // never held this representation here
		auto src=single?f.cname()~"()":local(name,f,false);
		if(explicit&&kinded(t)&&kernel is null&&!single){
			// (The same where the components that the variable was given since are laid out in another way.)
			immutable n=typeNumber(memberFor(to,from));
			auto dst=local(name,t,true);
			line(format("if (%s == %s) {",askNumber(name),n)); indent++;
			line(dst~" = "~coerce(src,f,t,at,false)~";"); indent--;
			line("} else {"); indent++;
			line(dst~" = "~coerce(src,f,t,at,true)~";"); indent--;
			line("}");
			line(format("%s = %s;",numberName(name),n));
			return;
		}
		line(local(name,t,true)~" = "~coerce(src,f,t,at,explicit)~";");
		if(explicit&&!(branch&&isQuantum(to))) valueHas(name,text(typeNumber(memberFor(to,from))));
	}

	// The representation in which two numbers are compared: the wider one.
	CTy meet(CTy a,CTy b,Expression at){
		int rank(CTy t){
			final switch(t.kind){
				case K.scalar,K.bits: return 0;
				case K.wide,K.big,K.mod: return 1;
				case K.rat: return 2;
				case K.real_: return 3;
				case K.cplx: return 4;
				case K.tuple,K.array,K.fn,K.sum: unsupported(at,"arithmetic or comparison on an aggregate or a function"); assert(0);
			}
		}
		auto ra=rank(a),rb=rank(b);
		if(ra==4||rb==4) return CTy(K.cplx);
		if(ra==3||rb==3) return CTy(K.real_);
		if(ra==2||rb==2) return CTy(K.rat);
		if(ra==1||rb==1) return CTy(K.big,0,true);
		return a;
	}
	// `=` on values of any supported shape. Operands with different layouts
	// (say a tuple literal against a packed bit vector) are first brought to one.
	string equality(string op,Expression a,Expression b){
		auto ta=cty(ty(a),a),tb=cty(ty(b),b);
		foreach(pair;[[a,b],[b,a]]){
			auto tu=cty(ty(pair[0]),pair[0]);
			BigInt lv;
			if(tu.kind==K.scalar&&tu.bits==64&&!tu.signed&&cast(LiteralExp)pair[1]&&constValue(pair[1],lv)&&lv>=0&&lv<(BigInt(1)<<64))
				return format("(cast(long)((%s)%s(%s)))",expr(pair[0]),op,intLiteral(lv,tu));
		}
		static bool agg(CTy t){ return t.kind==K.tuple&&!t.never&&!t.typeVal||t.kind==K.array||t.kind==K.bits; }
		if(pairs(ta)||pairs(tb)){
			// (A value of a union type compares as its member.)
			string ca,cb; both(ca,cb,expr(a),expr(b));
			auto x=viewLocal(ta), y=viewLocal(tb);
			line(x~" = "~ca~"; "~y~" = "~cb~";");
			return format("(cast(long)(%s%s1))",sameValue(x,ta,y,tb,a),op);
		}
		if(ta.word()&&tb.word()&&!((ta.kind==K.bits||tb.kind==K.bits)&&ta.bits!=tb.bits)){
			string ca,cb; both(ca,cb,expr(a),expr(b));
			// A long holds uint[64] as a bit pattern: against a signed type, equal bits are not equal values.
			auto ua=ta.kind==K.scalar&&ta.bits==64&&!ta.signed,ub=tb.kind==K.scalar&&tb.bits==64&&!tb.signed;
			if(ua!=ub) return format("(cast(long)(slqSameU64(%s,%s)))",ua?ca:cb,ua?cb:ca);
			return format("(cast(long)((%s)%s(%s)))",ca,op,cb);
		}
		if(!agg(ta)&&!agg(tb)){
			auto m=meet(ta,tb,a);
			string ca,cb; both(ca,cb,exprAs(a,m),exprAs(b,m));
			if(m.kind==K.big&&exact(a)&&exact(b)){ ca=exactWord(a,ca); cb=exactWord(b,cb); }
			return format("(cast(long)((%s)%s(%s)))",ca,op,cb);
		}
		string ca,cb; both(ca,cb,expr(a),expr(b));
		if(ta.key()==tb.key()) return format("(cast(long)((%s)%s(%s)))",ca,op,cb);
		// Two aggregates that are laid out differently: equal if they are
		// as long as one another and their components are equal.
		auto x=viewLocal(ta), y=viewLocal(tb);
		line(x~" = "~ca~";");
		line(y~" = "~cb~";");
		return format("(cast(long)(%s%s1))",sameValue(x,ta,y,tb,a),op);
	}
	// A local that only looks at a value: an array is taken as it is, also where it is a table of the program.
	string viewLocal(CTy t){
		if(t.kind!=K.array) return freshLocal(t);
		auto v=format("t%s",tmpCounter++);
		locals[v]="const("~t.elems[0].cname()~")[] "~v~";";
		return v;
	}
	// Whether two values are equal, each in its own layout, as code that
	// gives 1 or 0. `ca` and `cb` are variables or components of variables.
	string sameValue(string ca,CTy ta,string cb,CTy tb,Expression at){
		while(ta.pair){ ca="("~ca~").f0"; ta=ta.elems[0]; }
		while(tb.pair){ cb="("~cb~").f0"; tb=tb.elems[0]; }
		if((ta.kind==K.sum||tb.kind==K.sum)&&ta.key()!=tb.key()){
			// (The value of the one of its types that it has.)
			if(ta.kind!=K.sum) return sameValue(cb,tb,ca,ta,at);
			auto r=format("t%s",tmpCounter++);
			locals[r]="long "~r~";";
			line(format("switch ((%s).tag) {",ca)); indent++;
			foreach(k,x;ta.elems){
				line(format("case %s: {",k)); indent++;
				immutable mark=lines.length;
				try line(format("%s = %s;",r,sameValue(format("(%s).f%s",ca,k),x,cb,tb,at)));
				catch(Unsupported){ lines.length=mark; lines.assumeSafeAppend(); line(r~" = 0;"); }
				line("break;");
				indent--; line("}");
			}
			line("default: assert(0,\"slq: a value of no type\");");
			indent--; line("}");
			return r;
		}
		static bool agg(CTy t){ return t.kind==K.tuple&&!t.never&&!t.typeVal||t.kind==K.array||t.kind==K.bits||t.kind==K.sum; }
		static size_t count(CTy t){ return t.kind==K.tuple?t.elems.length:t.kind==K.bits?t.bits:size_t.max; }
		if(!agg(ta)&&!agg(tb)){
			if(ta.word()&&tb.word()){
				auto ua=ta.kind==K.scalar&&ta.bits==64&&!ta.signed,ub=tb.kind==K.scalar&&tb.bits==64&&!tb.signed;
				if(ua!=ub) return format("(cast(long)(slqSameU64(%s,%s)))",ua?ca:cb,ua?cb:ca);
				return format("(cast(long)((%s)==(%s)))",ca,cb);
			}
			auto m=meet(ta,tb,at);
			return format("(cast(long)((%s)==(%s)))",coerce(ca,ta,m,at),coerce(cb,tb,m,at));
		}
		if(!agg(ta)||!agg(tb)) unsupported(at,"comparison of an aggregate and a number");
		if(ta.key()==tb.key()) return format("(cast(long)((%s)==(%s)))",ca,cb);
		auto r=format("t%s",tmpCounter++);
		locals[r]="long "~r~";";
		immutable la=count(ta), lb=count(tb);
		CTy item(CTy t,size_t i){ return t.kind==K.bits?CTy.bit():t.kind==K.array?t.elems[0]:t.elems[i]; }
		string part(string v,CTy t,string i){
			if(t.kind==K.bits) return format("slqBit(%s,%s,%s)",v,i,t.bits);
			if(t.kind==K.array) return format("(cast(%s)%s[%s])",t.elems[0].cname(),v,i);
			return format("%s.f%s",v,i);
		}
		if(la!=size_t.max&&lb!=size_t.max){
			if(la!=lb) return "0L";
			line(r~" = 1;");
			foreach(i;0..la){
				line(format("if (%s) {",r)); indent++;
				line(format("%s = %s;",r,sameValue(part(ca,ta,text(i)),item(ta,i),part(cb,tb,text(i)),item(tb,i),at)));
				indent--; line("}");
			}
			return r;
		}
		if(la==size_t.max&&lb==size_t.max){
			// Two arrays whose components are laid out differently.
			auto k=format("t%s",tmpCounter++);
			line(format("%s = %s.length==%s.length;",r,ca,cb));
			line(format("if (%s) foreach (%s; 0..%s.length) {",r,k,ca)); indent++;
			line(format("%s = %s;",r,sameValue(part(ca,ta,k),ta.elems[0],part(cb,tb,k),tb.elems[0],at)));
			line(format("if (!%s) break;",r));
			indent--; line("}");
			return r;
		}
		// An array and a tuple or a vector of bits.
		immutable n=la==size_t.max?lb:la;
		line(format("%s = %s.length==%s;",r,la==size_t.max?ca:cb,n));
		foreach(i;0..n){
			line(format("if (%s) {",r)); indent++;
			line(format("%s = %s;",r,sameValue(part(ca,ta,text(i)),item(ta,i),part(cb,tb,text(i)),item(tb,i),at)));
			indent--; line("}");
		}
		return r;
	}
	// An array that belongs to a caller, or to the program, is constant in D.
	// As a part of a value it has the type of any other: if the value is to
	// have it for itself, the expression is one that copies.
	string lentPart(string code,CTy t,Expression e){
		if(t.kind!=K.array) return code;
		while(auto ta=cast(TypeAnnotationExp)e) e=ta.e;
		if(e&&(e.implicitDup||cast(CallExp)e&&!isBuiltInCall(cast(CallExp)e)||cast(TupleExp)e||cast(VectorExp)e)) return code;
		return format("slqLent!(%s)(%s)",t.cname(),code);
	}
	// A tuple or array literal, built in the layout of its own type.
	string aggregate(Expression e,Expression[] items,bool explicit=false){
		auto t=cty(ty(e),e);
		auto et=explicit?elementOf(ty(e)):null;
		string item(Expression x,CTy it){ return lentPart(et&&kinded(it)?converted(x,expr(x),et,it,e):exprAs(x,it,explicit),it,x); }
		if(t.kind==K.array){
			string[] r;
			foreach(x;items) r~=item(x,t.elems[0]);
			return "cast("~t.cname()~")["~r.join(",")~"]";
		}
		auto tmp=freshLocal(t);
		if(t.kind==K.bits){
			enforce(items.length==t.bits,"bit vector literal length mismatch");
			line(tmp~" = 0;");
			foreach(i,x;items) line(format("%s |= cast(long)((cast(ulong)(%s)&1)<<%s);",tmp,expr(x),i));
			return tmp;
		}
		if(t.kind!=K.tuple||t.elems.length!=items.length) unsupported(e,"literal");
		foreach(i,x;items) line(format("%s.f%s = %s;",tmp,i,item(x,t.elems[i])));
		return tmp;
	}
	// The value of an expression (`given`, laid out as its type) converted to
	// a type. One that has the type already stays as it is (see `kinded`).
	string converted(Expression x,string given,Expression to,CTy t,Expression at){
		auto from=cty(ty(x),x);
		if(kinded(from)&&kinded(t)&&kernel is null&&!(branch&&isQuantum(to))&&!typeLike(to)){
			string all(){ return from.key()==t.key()?"slqOwnKinds("~given~")":coerce(given,from,t,at,true); }
			string variable;
			auto number=valueNumber(x,variable);
			immutable n=typeNumber(memberFor(to,ty(x)));
			if(variable.length){
				askNumber(variable);
				auto tmp=freshLocal(t);
				line(format("if (%s == %s) {",number,n)); indent++;
				line(tmp~" = "~lentPart(coerce(given,from,t,at,false),t,x)~";"); indent--;
				line("} else {"); indent++;
				line(tmp~" = "~all()~";"); indent--;
				line("}");
				return tmp;
			}
			return number==text(n)?coerce(given,from,t,at,false):all();
		}
		return coerce(given,from,t,at,true);
	}

	// Arithmetic with the result type of the expression. Fixed-width results
	// wrap; everything else is exact or, for ℝ, as exact as its operands.
	// An operation on numbers of one kind. One on real or complex numbers can
	// overflow, so it is told its place.
	// ---- Integers that are small ----
	// A number of any size (`Z`) is a word or a pointer to a longer one, and
	// everything that computes with it looks which it is. Where it is known
	// how large a number can get, as for the counter of a loop, the length of
	// an array, an integer of a fixed width, and what is computed from those,
	// it is a word, `Z.tiny(w)`; what is done with one is done with `w`.
	static struct Span{ // the numbers that it can be, if that is `known`: from `lo` to `hi`
		long lo, hi;
		bool known;
		Span join(Span b){ return known&&b.known?Span(min(lo,b.lo),max(hi,b.hi),true):Span.init; }
	}
	enum long spanLimit=(1L<<62)-1; // (what a `Z` has in itself, see there)
	enum long mostRounds=1L<<56, mostLength=1L<<48; // of a loop (see `slqRounds`), and of an array
	static Span spanOf(BigInt lo,BigInt hi){
		return lo<=hi&&lo>=-spanLimit&&hi<=spanLimit?Span(lo.toLong(),hi.toLong(),true):Span.init;
	}
	Span[void*] spanMemo;     // in the function being translated
	Span[string] spanOfName;
	Definitions[void*] definitionsMemo;
	string[string] counters;  // the counters of the loops around, in a function that works on one state
	ForExp[string] loopsAround; // the loops around what is asked about whose counters' names mean nothing else there
	Definitions definitions(){ return cur?definitions(cur):null; }
	Definitions definitions(Inst inst){
		auto key=cast(void*)inst.fd;
		if(auto p=key in definitionsMemo) return *p;
		auto inner=inst.merged?templateBody(inst.fd):null;
		return definitionsMemo[key]=new Definitions(inner?[inst.fd,inner]:[inst.fd]);
	}
	Span span(Expression e){
		if(!e||!e.type||!cur) return Span.init;
		auto key=cast(void*)e;
		if(auto p=key in spanMemo) return *p;
		spanMemo[key]=Span.init; // (one that depends on itself is not known)
		Span r;
		try r=newSpan(e); catch(Unsupported){}
		return spanMemo[key]=r;
	}
	// Of an expression whose type is one of integers.
	Span newSpan(Expression e){
		BigInt v;
		if(cast(TypeAnnotationExp)e is null&&constValue(e,v)) return spanOf(v,v);
		auto t=ty(e);
		while(auto ct=cast(ClassicalTy)t) t=ct.inner;
		if(isBoolTy(t)||isFixedIntTy(t)){
			auto all=Span(0,1,true);
			if(auto it=isFixedIntTy(t)){
				BigInt n;
				if(!sizeValue(it.bits,n)||n<1||n>62) return Span.init;
				auto m=BigInt(1)<<(n.toInt()-(it.isSigned?1:0));
				all=spanOf(it.isSigned?-m:BigInt(0),m-1);
			}
			// (What a call or a parameter gives can be known better than by its type.)
			Span r;
			if(auto id=cast(Identifier)e) if(id.meaning&&!cast(FunctionDef)id.meaning&&!(id.meaning.scope_&&cast(TopScope)id.meaning.scope_)){
				auto defs=definitions();
				if(defs) if(auto of=id.meaning.getName in defs.of) if((*of).length==1&&(*of)[0].parameter>=0) r=spanNamed(id.meaning.getName);
			}
			if(auto ce=cast(CallExp)e) r=resultSpan(ce);
			return r.known&&within(r,all)?r:all;
		}
		if(t!=ℕt(true)&&t!=ℤt(true)&&t!=ℕt(false)&&t!=ℤt(false)) return Span.init;
		if(auto ta=cast(TypeAnnotationExp)e) return isInteger(ta.e)?span(ta.e):Span.init;
		if(auto id=cast(Identifier)e){
			if(!id.meaning||cast(FunctionDef)id.meaning) return Span.init;
			auto name=id.meaning.getName;
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_){
				auto vd=cast(VarDecl)id.meaning;
				return vd&&vd.initializer&&isInteger(vd.initializer)?span(vd.initializer):Span.init;
			}
			return spanNamed(name);
		}
		if(auto fe=cast(FieldExp)e) return fe.f.name=="length"?Span(0,mostLength,true):Span.init;
		if(auto le=cast(LetExp)e) return span(le.e);
		if(auto ce=cast(CallExp)e) return resultSpan(ce);
		if(auto ie=cast(IteExp)e) return ie.then&&ie.othw&&ie.then.s.length==1&&ie.othw.s.length==1&&isInteger(ie.then.s[0])&&isInteger(ie.othw.s[0])?span(ie.then.s[0]).join(span(ie.othw.s[0])):Span.init;
		if(auto um=cast(UMinusExp)e){ auto a=integerSpan(um.e); return a.known?spanOf(-BigInt(a.hi),-BigInt(a.lo)):Span.init; }
		if(cast(ModExp)e||cast(IDivExp)e){
			auto be=cast(ABinaryExp)e;
			auto a=integerSpan(be.e1), d=integerSpan(be.e2);
			if(!isInteger(be.e1)||!d.known||d.lo<0) return Span.init;
			// (By zero it fails, and what does not end gives nothing.)
			auto least=max(1,d.lo), most=max(1,d.hi);
			if(cast(ModExp)e) return Span(0,a.known&&a.lo>=0?min(most-1,a.hi):most-1,true);
			if(!a.known) return Span.init;
			static long down(long x,long v){ return x>=0?x/v:-((-x+(v-1))/v); }
			return Span(min(down(a.lo,least),down(a.lo,most)),max(down(a.hi,least),down(a.hi,most)),true);
		}
		if(cast(AddExp)e||cast(SubExp)e||cast(MulExp)e||cast(NSubExp)e){
			auto be=cast(ABinaryExp)e;
			auto a=integerSpan(be.e1), b=integerSpan(be.e2);
			if(!a.known||!b.known) return Span.init;
			auto al=BigInt(a.lo),ah=BigInt(a.hi),bl=BigInt(b.lo),bh=BigInt(b.hi);
			if(cast(AddExp)e) return spanOf(al+bl,ah+bh);
			if(cast(SubExp)e) return spanOf(al-bh,ah-bl);
			if(cast(NSubExp)e) return spanOf(BigInt(0),max(BigInt(0),ah-bl)); // (it fails where that is not so)
			auto xs=[al*bl,al*bh,ah*bl,ah*bh];
			return spanOf(xs.minElement,xs.maxElement);
		}
		return Span.init;
	}
	// The one number that a constant or a variable can be, if there is only
	// one. (Not of anything else: what gives the number can fail, or print.)
	bool knownValue(Expression e,ref BigInt v){
		if(constValue(e,v)) return true;
		if(!cast(Identifier)e) return false;
		auto r=integerSpan(e);
		if(!r.known||r.lo!=r.hi) return false;
		v=BigInt(r.lo);
		return true;
	}
	// ---- What parameters and results can be ----
	// Over all calls of a function. While functions are translated for the
	// first time, not all calls are known, so nothing is known about what
	// parameters are given. When all are translated, that is found out from
	// the arguments of all calls and from what the `return`s give, and the
	// functions for which it says something are translated again. What a
	// function was translated by has to hold for all calls that there are in
	// the end: see `refine`.
	static struct Called{ Inst inst; bool stated; Expression[int] arguments; ForExp[int] counters; Env env; ForExp[string] loops; }
	static struct Returned{ Expression e; Env env; ForExp[string] loops; }
	// What occurs in the translation of a function, by the name under which it is translated.
	static struct Occurring{
		Inst inst;
		Called[] calls;
		Returned[] returned; // if the result is an integer
		Span[int] assumed;   // what it went by, of its parameters and of the results of others
		Span[Inst] results;
	}
	Occurring[string] occurring;
	string translatingAs;    // the name of what is being translated
	Span[int][Inst] assumed; // of the parameters
	Span[Inst] results;
	bool[Inst] entered;      // called from outside too
	bool settling;           // `settleSpans` asks
	Span parameterSpan(Inst inst,int k){
		if(auto p=inst in assumed) if(auto q=k in *p) return *q;
		return Span.init;
	}
	Span resultSpan(CallExp ce){
		if(isBuiltInCall(ce)||dispatch(ce)) return Span.init;
		auto t=target(ce);
		if(!t.inst||!t.fd||preludeBuiltin(t.fd)||gateName(t.fd)) return Span.init;
		auto r=results.get(t.inst,Span.init);
		if(!settling) if(auto o=translatingAs in occurring) o.results[t.inst]=r;
		return r;
	}
	Inst statedOf;                // the call whose arguments were translated last, and
	Expression[int] statedArguments; // the integers among them, or
	ForExp[int] statedCounters;      // of which loop they are the number
	void noteCall(Inst inst){
		auto c=Called(inst,statedOf is inst,null,null,env,loopsAround);
		if(c.stated){ c.arguments=statedArguments; c.counters=statedCounters; }
		statedOf=null; statedArguments=null; statedCounters=null;
		if(auto o=translatingAs in occurring) o.calls~=c;
	}
	static bool within(Span a,Span b){ return !b.known||a.known&&a.lo>=b.lo&&a.hi<=b.hi; }
	int refinements;
	enum mostRefinements=3;
	bool[Inst] pinned; // for which nothing is assumed any more
	// What is known, starting from nothing: every round goes by the one
	// before, so that what is known in the end holds whenever that stops.
	void settleSpans(){
		auto savedCur=cur; auto savedEnv=env; auto savedMemo=spanMemo; auto savedNamed=spanOfName; auto savedLoops=loopsAround;
		scope(exit){ cur=savedCur; env=savedEnv; spanMemo=savedMemo; spanOfName=savedNamed; loopsAround=savedLoops; settling=false; }
		settling=true;
		assumed=null; results=null;
		auto names=occurring.keys.sort.array;
		foreach(round;0..200){
			Span[int][Inst] given;
			Span[Inst] gives;
			bool[Inst] unclear;
			foreach(name;names){
				auto o=name in occurring;
				cur=o.inst;
				env=null; spanMemo=null; spanOfName=null;
				void at(Env there,ForExp[string] loops){
					if(env !is there){ env=there; spanMemo=null; spanOfName=null; }
					loopsAround=loops;
				}
				foreach(ref c;o.calls){
					if(!c.stated||c.inst in entered||c.inst in pinned){ unclear[c.inst]=true; continue; }
					at(c.env,c.loops);
					Span[int] here;
					foreach(k,x;c.arguments) here[k]=integerSpan(x);
					foreach(k,fe;c.counters) here[k]=spanOfCounter(fe);
					if(auto sofar=c.inst in given) foreach(k,ref x;*sofar) x=x.join(here.get(k,Span.init));
					else given[c.inst]=here;
				}
				// (In a function that works on a superposition, not every `return` is one in D.)
				if(!needsBranch(o.inst)) foreach(i,ref r;o.returned){
					at(r.env,r.loops);
					auto x=integerSpan(r.e);
					gives[o.inst]=i?gives[o.inst].join(x):x;
				}
			}
			foreach(inst;unclear.byKey) given[inst]=null;
			bool same=gives==results;
			if(same) foreach(inst,ref g;given) if(g!=assumed.get(inst,null)){ same=false; break; }
			assumed=given; results=gives;
			if(same) break;
		}
	}
	bool refine(){
		immutable last=refinements>=mostRefinements;
		refinements++;
		settleSpans();
		string[] again;
		foreach(name;occurring.keys.sort){
			auto o=name in occurring;
			bool wrong=false, better=false;
			void compare(Span went,Span now){
				if(!within(now,went)) wrong=true;
				else if(now.known&&!within(went,now)) better=true;
			}
			auto now=assumed.get(o.inst,null);
			foreach(k,ref w;o.assumed) compare(w,now.get(k,Span.init));
			foreach(k,ref n;now) if(k !in o.assumed) compare(Span.init,n);
			if(wrong&&last) pinned[o.inst]=true;
			foreach(inst,ref r;o.results) compare(r,results.get(inst,Span.init));
			if(wrong||better&&!last) again~=name;
		}
		if(pinned.length&&last) settleSpans();
		// (For work on slq2d itself: SLQ2D_SHOW=spans says what is known, round by round.)
		{ import std.process: environment; if(environment.get("SLQ2D_SHOW","")=="spans") foreach(name;again){
			auto inst=occurring[name].inst;
			string[] said;
			foreach(k;assumed.get(inst,null).keys.sort){ auto r=assumed[inst][k]; if(r.known) said~=format("%s: %s..%s",k,r.lo,r.hi); }
			auto r=results.get(inst,Span.init);
			stderr.writefln("// round %s %s(%s)%s",refinements,name,said.join(", "),r.known?format(" gives %s..%s",r.lo,r.hi):"");
		} }
		foreach(name;again){
			auto inst=occurring[name].inst;
			if(auto h=name in handedOver){ h.changes=false; h.calls=null; emit(inst,*h); }
			else emit(inst);
		}
		return again.length!=0;
	}
	static bool isInteger(Expression e){
		auto t=e?e.type:null;
		while(auto ct=cast(ClassicalTy)t) t=ct.inner;
		return t&&(isBoolTy(t)||isFixedIntTy(t)||t==ℕt(true)||t==ℤt(true)||t==ℕt(false)||t==ℤt(false));
	}
	Span integerSpan(Expression e){ return isInteger(e)?span(e):Span.init; }
	// Of a variable: of all that it is ever given.
	Span spanNamed(string name){
		if(auto fe=name in loopsAround) return spanOfCounter(*fe);
		if(auto p=name in spanOfName) return *p;
		spanOfName[name]=Span.init;
		auto defs=definitions();
		if(!defs||name in defs.unclear) return Span.init;
		foreach(f;fieldsOf(cur.shape)) if(f.d.getName==name) return Span.init;
		auto of=name in defs.of;
		if(!of) return Span.init;
		Span r;
		foreach(i,ref d;*of){
			Span s;
			auto here=loopsAround;
			loopsAround=d.loops;
			scope(exit) loopsAround=here;
			if(d.loop) s=spanOfCounter(d.loop);
			else if(d.value) s=integerSpan(d.value);
			else if(d.parameter>=0) s=parameterSpan(cur,d.parameter);
			r=i?r.join(s):s;
			if(!r.known) return r;
		}
		return spanOfName[name]=r;
	}
	Span spanOfCounter(ForExp fe){
		auto r=fe.aggr.isRange();
		if(!r||!r.left||!r.right||r.step) return Span.init;
		auto here=loopsAround;
		auto name=Definitions.counterName(fe);
		if(name in here){ loopsAround=here.dup; loopsAround.remove(name); }
		scope(exit) loopsAround=here;
		auto lo=integerSpan(r.left),hi=integerSpan(r.right);
		if(!lo.known) return Span.init;
		auto first=BigInt(lo.lo)+(r.leftExclusive?1:0);
		auto last=hi.known?BigInt(hi.hi)-(r.rightExclusive?1:0):BigInt(lo.hi)+mostRounds;
		return spanOf(first,max(first,last));
	}
	// The word of a number that is known to be small, from the code for the
	// number; null if that does not say so.
	static string wordIn(string code){
		if(code.startsWith("Z.tiny(")&&code[$-1]==')'){
			int depth=0;
			foreach(i,c;code["Z.tiny".length..$]){
				if(c=='(') depth++;
				else if(c==')'&&!--depth) return "Z.tiny".length+i+1==code.length?code["Z.tiny(".length..$-1]:null;
				else if(c=='"'||c=='\''||c=='`') return null;
			}
			return null;
		}
		if(code.startsWith("Z(")&&code.endsWith("L)")&&code.length>4){
			auto digits=code[2..$-2];
			if(digits.startsWith("-")) digits=digits[1..$];
			if(digits.length&&digits.all!(c=>c>='0'&&c<='9')) return code[2..$-1];
		}
		return null;
	}
	static string tiny(string word){ return "Z.tiny("~word~")"; }
	// The code for an index: the word, if it is known to be small.
	string indexCode(Expression a){ auto w=smallWord(a); return w?w:expr(a); }
	// Whether an index is known to be one of a word of so many bits; a bit of
	// the word there, and the word with another bit there. (`i`: see `indexCode`.)
	bool within(Expression index,int bits){
		auto at=integerSpan(index);
		return at.known&&at.lo>=0&&at.hi<bits;
	}
	string bitCode(string word,Expression index,string i,int bits){
		return format(within(index,bits)?"slqBitIn(%s,%s,%s)":"slqBit(%s,%s,%s)",word,i,bits);
	}
	string withBit(string word,CTy t,Expression index,string i,string bit){
		if(within(index,t.bits)){
			auto r=format("slqSetBitIn(%s,%s,%s,%s)",word,i,bit,t.bits);
			return t.kind==K.scalar&&t.signed?wrap(t,r):r;
		}
		return wrap(t,format("slqSetBit(%s,%s,%s,%s)",word,i,bit,t.bits));
	}
	// The word of an operand, whose span is known.
	string wordOfOperand(Expression x){
		auto code=exprAs(x,CTy(K.big,0,true));
		auto w=wordIn(code);
		return w?w:"("~code~").tinyVal";
	}
	// The same for any expression of an integer type that a `Z` is made for; null if it is not known to be small.
	string smallWord(Expression e){
		if(!e||!isInteger(e)||cty(ty(e),e).kind!=K.big||!span(e).known) return null;
		return wordOfOperand(e);
	}
	// Whether an integer is one that a word holds: a small one, or one of a type of 64 bits with a sign.
	bool exact(Expression e){
		if(!isInteger(e)) return false;
		auto t=cty(ty(e),e);
		return t.kind==K.scalar?!u64(t):t.kind==K.big&&span(e).known;
	}
	// That word, from the code for it as a number of any size.
	static string exactWord(Expression e,string code){
		auto w=wordIn(code);
		if(w) return w;
		if(code.startsWith("Z(")&&code[$-1]==')'){
			// (A word that a `Z` is made of.)
			int depth=0;
			foreach(i,c;code[1..$]){
				if(c=='(') depth++;
				else if(c==')'&&!--depth){ if(i+2==code.length) return code[2..$-1]; break; }
				else if(c=='"'||c=='`') break;
			}
		}
		return "("~code~").exact";
	}
	string arith(string op,CTy t,string x,string y){
		if(t.kind!=K.real_&&t.kind!=K.cplx) return format("%s(%s,%s)",op,x,y);
		return format("%s%s(%s,%s,%s)",op,placedMark,x,y,here(op));
	}
	string binop(Expression e,string op,Expression a,Expression b){
		auto t=cty(ty(e),e);
		if(t.kind==K.scalar){
			// An unbounded operand of a fixed-width operation counts with its low bits.
			string operand(Expression x){ return cty(ty(x),x).word()?expr(x):exprAs(x,t); }
			string x,y; both(x,y,operand(a),operand(b));
			return wrap(t,format("%s(%s,%s)",op,x,y));
		}
		if(t.kind==K.big&&span(e).known&&integerSpan(a).known&&integerSpan(b).known){
			string x,y; both(x,y,wordOfOperand(a),wordOfOperand(b));
			return tiny(format("%s(%s,%s)",op,x,y));
		}
		if(t.kind==K.big||t.kind==K.rat||t.kind==K.real_||t.kind==K.cplx||t.kind==K.mod){
			string x,y; both(x,y,exprAs(a,t),exprAs(b,t));
			return arith(op,t,x,y);
		}
		if(t.kind==K.wide){
			auto z=CTy(K.big,0,true);
			string x,y; both(x,y,exprAs(a,z),exprAs(b,z));
			return norm(t,format("%s(%s,%s)",op,x,y),e);
		}
		unsupported(e,"arithmetic on this type");
		assert(0);
	}
	// `div` and `%`: computed in the type the operands meet in.
	string divmod(Expression e,string op,Expression a,Expression b){
		auto t=cty(ty(e),e),ta=cty(ty(a),a),tb=cty(ty(b),b);
		if(wordly(t,a,ta,b,tb)){
			string x,y; both(x,y,wordOperand(a,ta),wordOperand(b,tb));
			return wordDivmod(op,t,ta,tb,x,y,a,b);
		}
		auto m=meet(ta,tb,e);
		if(m.word()) m=CTy(K.big,0,true);
		if(m.kind==K.big&&integerSpan(a).known&&integerSpan(b).lo>0){
			auto word=CTy(K.scalar,64,true);
			string x,y; both(x,y,wordOfOperand(a),wordOfOperand(b));
			return coerce(tiny(wordDivmod(op,word,word,word,x,y,a,b)),m,t,e);
		}
		string x,y; both(x,y,exprAs(a,m),exprAs(b,m));
		// A floor quotient is an integer whatever was divided; a remainder has the type of its operands.
		return coerce(format("%s(%s,%s)",op,x,y),op=="slqFdiv"?CTy(K.big,0,true):m,t,e);
	}
	// `div` and `%` in words, where the result is a word and so is each
	// operand, or it is a number that is written out and fits one (`x div
	// 65536` for an `x:int[32]`): a word is its exact value in a long, so the
	// quotient and the remainder are the exact ones, which the type of the
	// result then wraps, as it wraps what unbounded integers give. A
	// `uint[64]` counts on to 2^64-1 and takes the unsigned operations.
	static bool u64(CTy c){ return c.kind==K.scalar&&c.bits==64&&!c.signed; }
	bool wordly(CTy t,Expression a,CTy ta,Expression b,CTy tb){
		if(t.kind!=K.scalar||!(ta.word()||tb.word())) return false;
		immutable unsigned=u64(ta)||u64(tb);
		bool fits(Expression x,CTy c,bool divisor){
			if(c.word()) return true;
			BigInt v;
			if(c.kind!=K.big||!constValue(x,v)) return false;
			if(divisor&&v==0) return false; // (the message for that is the one of the unbounded integers)
			return v>=(unsigned?BigInt(0):BigInt(long.min))&&v<=BigInt(long.max);
		}
		return fits(a,ta,false)&&fits(b,tb,true);
	}
	string wordOperand(Expression x,CTy c){
		if(c.word()) return expr(x);
		BigInt v;
		constValue(x,v);
		return intLiteral(v,CTy(K.scalar,64,true));
	}
	// (`x` is the code for `dividend`, `y` that for `divisor`.)
	string wordDivmod(string op,CTy t,CTy ta,CTy tb,string x,string y,Expression dividend,Expression divisor){
		immutable unsigned=u64(ta)||u64(tb);
		// By a power of two that is written out, the floor quotient is a
		// shift and the remainder the low bits.
		BigInt v;
		if(knownValue(divisor,v)&&v>0&&v<=(BigInt(1)<<62)&&(v&(v-1))==0){
			int k=0;
			while((BigInt(1)<<k)<v) k++;
			if(op=="slqFmod") return wrap(t,format("((%s)&%sL)",x,text(v-1)));
			return wrap(t,unsigned?format("(cast(long)(cast(ulong)(%s)>>%s))",x,k):format("((%s)>>%s)",x,k));
		}
		// Where neither can be negative, nor the divisor zero, the quotient
		// rounds down by itself; the shorter the numbers, the faster.
		auto sx=integerSpan(dividend), sy=integerSpan(divisor);
		if(!unsigned&&sx.known&&sx.lo>=0&&sy.known&&sy.lo>0){
			auto w=max(sx.hi,sy.hi)<=uint.max?"uint":"ulong";
			return wrap(t,format("(cast(long)(cast(%s)(%s)%scast(%s)(%s)))",w,x,op=="slqFmod"?"%":"/",w,y));
		}
		return wrap(t,format("%s%s(%s,%s)",op,unsigned?"U":"",x,y));
	}
	string power(Expression e,Expression a,Expression b){
		auto t=cty(ty(e),e),tb=cty(ty(b),b);
		auto z=CTy(K.big,0,true);
		bool intExp=tb.integral();
		if(t.kind==K.scalar&&t.bits==1&&!t.signed&&intExp){
			// A bit to a power: 1 unless the bit is 0 and the exponent is not.
			string x,y; both(x,y,expr(a),exprAs(b,z));
			return format("(cast(long)((%s)!=0||(%s)==Z(0)))",x,y);
		}
		if((t.kind==K.big||t.kind==K.rat||t.kind==K.mod||t.kind==K.real_||t.kind==K.cplx)&&intExp){
			string x,y; both(x,y,exprAs(a,t),exprAs(b,z));
			return format("slqPow(%s,%s)",x,y);
		}
		if(t.kind==K.real_){
			// (A bit to the power of something that is not an integer: 1 is the number itself in the simulator, which prints it so.)
			auto ta=cty(ty(a),a);
			if(ta.kind==K.scalar&&ta.bits==1&&!ta.signed){
				string x,y; both(x,y,expr(a),exprAs(b,t));
				return format("slqPowBit(%s,%s)",x,y);
			}
			string x,y; both(x,y,exprAs(a,t),exprAs(b,t));
			return format("slqPow(%s,%s)",x,y);
		}
		unsupported(e,"power with these types");
		assert(0);
	}
	// The representation in which two values are put in order: one that
	// both convert to, component by component where they have as many, as
	// arrays where they do not (a tuple against a vector of another length).
	CTy ordered(CTy a,CTy b,Expression at){
		while(a.pair) a=a.elems[0];
		while(b.pair) b=b.elems[0];
		static bool agg(CTy t){ return t.kind==K.tuple||t.kind==K.array||t.kind==K.bits; }
		if(!agg(a)&&!agg(b)){
			if(a.kind==K.fn||b.kind==K.fn||a.kind==K.cplx||b.kind==K.cplx||a.kind==K.mod||b.kind==K.mod) unsupported(at,"ordering comparison of these values");
			auto m=meet(a,b,at);
			return m.word()||m.kind==K.wide?CTy(K.big,0,true):m;
		}
		if(!agg(a)||!agg(b)) unsupported(at,"ordering comparison of an aggregate and a number");
		static CTy[] items(CTy t){
			if(t.kind==K.array) return [t.elems[0]];
			if(t.kind==K.tuple) return t.elems.dup;
			CTy[] r;
			foreach(i;0..t.bits) r~=CTy.bit();
			return r;
		}
		auto ia=items(a), ib=items(b);
		if(a.kind!=K.array&&b.kind!=K.array&&ia.length==ib.length&&(a.kind==K.tuple||b.kind==K.tuple)){
			auto r=CTy(K.tuple);
			foreach(i;0..ia.length) r.elems~=ordered(ia[i],ib[i],at);
			declareStruct(r);
			return r;
		}
		auto e=CTy(K.big,0,true);
		bool have=false;
		foreach(x;ia~ib){ e=have?ordered(e,x,at):ordered(x,x,at); have=true; }
		auto r=CTy(K.array);
		r.elems=[e];
		return r;
	}
	// Two values side by side as a value of the type `t`, which is a tuple
	// or a vector of bits: an array among them has to have the length that
	// is left for it.
	string concat(string ca,CTy ta,string cb,CTy tb,CTy t,Expression e){
		if(t.kind==K.array) return "("~coerce(ca,ta,t,e)~"~"~coerce(cb,tb,t,e)~")";
		static size_t count(CTy o){ return o.kind==K.tuple?o.elems.length:o.kind==K.bits?o.bits:size_t.max; }
		immutable n=t.kind==K.tuple?t.elems.length:t.kind==K.bits?t.bits:size_t.max;
		auto na=count(ta),nb=count(tb);
		if(n==size_t.max) unsupported(e,"concatenation");
		if(na==size_t.max&&nb==size_t.max){
			// Two arrays: side by side they have to be as long as the type says.
			if(ta.kind!=K.array||tb.kind!=K.array||ta.elems[0].key()!=tb.elems[0].key()) unsupported(e,"concatenation");
			return coerce("("~ca~"~"~cb~")",ta,t,e);
		}
		if(na==size_t.max){ if(ta.kind!=K.array||nb>n) unsupported(e,"concatenation"); na=n-nb; }
		if(nb==size_t.max){ if(tb.kind!=K.array||na>n) unsupported(e,"concatenation"); nb=n-na; }
		if(na+nb!=n) unsupported(e,"concatenation");
		auto a=freshLocal(ta),b=freshLocal(tb);
		line(a~" = "~ca~";");
		line(b~" = "~cb~";");
		if(t.kind==K.tuple){
			string[] fields;
			void take(string src,CTy o,size_t m,size_t at){
				if(o.kind==K.array) line(format("slqCheckLength(%s,%s,false);",src,m));
				foreach(k;0..m){
					if(o.kind==K.tuple) fields~=coerce(format("%s.f%s",src,k),o.elems[k],t.elems[at+k],e);
					else if(o.kind==K.bits) fields~=coerce(format("slqBit(%s,%s,%s)",src,k,o.bits),CTy.bit(),t.elems[at+k],e);
					else fields~=coerce(format("%s[%s]",src,k),o.elems[0],t.elems[at+k],e);
				}
			}
			take(a,ta,na,0); take(b,tb,nb,na);
			return t.cname()~"("~fields.join(",")~")";
		}
		// Bits: those of the first below those of the second.
		string word(string src,CTy o,size_t m){
			if(o.kind==K.bits) return src;
			if(o.kind==K.array&&!o.elems[0].word()) unsupported(e,"concatenation");
			return m?coerce(src,o,CTy(K.bits,cast(int)m,false),e):"0L";
		}
		auto wa=word(a,ta,na), wb=word(b,tb,nb);
		if(!nb) return wrap(t,wa);
		if(!na) return wrap(t,wb);
		return wrap(t,format("slqOr(%s,cast(long)(cast(ulong)(%s)<<%s))",wa,wb,na));
	}
	string cmp(string op,Expression a,Expression b,Expression at){
		auto ta=cty(ty(a),a),tb=cty(ty(b),b);
		if(ta.kind==K.scalar&&tb.kind==K.scalar){
			// A long holds every fixed-width value exactly except uint[64] above 2^63-1.
			auto ua=ta.bits==64&&!ta.signed,ub=tb.bits==64&&!tb.signed;
			if(ua&&ub){ string x,y; both(x,y,expr(a),expr(b)); return format("(cast(long)(cast(ulong)(%s)%scast(ulong)(%s)))",x,op,y); }
			if(!ua&&!ub){ string x,y; both(x,y,expr(a),expr(b)); return format("(cast(long)((%s)%s(%s)))",x,op,y); }
		}
		if(ta.kind==K.tuple||ta.kind==K.array||tb.kind==K.tuple||tb.kind==K.array||ta.kind==K.bits||tb.kind==K.bits){
			// Tuples, vectors and arrays are in order as their first
			// components that differ are, and a shorter one that the longer
			// one starts with comes first.
			static size_t count(CTy t){ return t.kind==K.tuple&&!t.never&&!t.typeVal?t.elems.length:t.kind==K.bits?t.bits:size_t.max; }
			immutable la=count(ta), lb=count(tb);
			if(la!=size_t.max&&lb!=size_t.max&&la!=lb){
				// Of two lengths that are known: the components that both have, then the lengths.
				// (What only one of them has is compared with nothing.)
				auto x=freshLocal(ta), y=freshLocal(tb), r=format("t%s",tmpCounter++);
				locals[r]="int "~r~";";
				line(x~" = "~expr(a)~";");
				line(y~" = "~expr(b)~";");
				line(r~" = 0;");
				CTy item(CTy t,size_t i){ return t.kind==K.bits?CTy.bit():t.elems[i]; }
				string part(string v,CTy t,size_t i){ return t.kind==K.bits?format("slqBit(%s,%s,%s)",v,i,t.bits):format("%s.f%s",v,i); }
				foreach(i;0..min(la,lb)){
					auto m=ordered(item(ta,i),item(tb,i),a);
					line(format("if (%s == 0) {",r)); indent++;
					auto ca=coerce(part(x,ta,i),item(ta,i),m,a), cb=coerce(part(y,tb,i),item(tb,i),m,b);
					line(format("%s = slqOrd(%s,%s);",r,ca,cb));
					indent--; line("}");
				}
				line(format("if (%s == 0) %s = %s;",r,r,la<lb?"-1":"1"));
				return format("(cast(long)(%s%s0))",r,op);
			}
			auto m=ordered(ta,tb,a);
			string x,y; both(x,y,exprAs(a,m),exprAs(b,m));
			return format("(cast(long)(slqOrd(%s,%s)%s0))",x,y,op);
		}
		auto m=meet(ta,tb,a);
		if(m.word()) m=CTy(K.big,0,true);
		string x,y; both(x,y,exprAs(a,m),exprAs(b,m));
		if(m.kind==K.big&&exact(a)&&exact(b)){ x=exactWord(a,x); y=exactWord(b,y); }
		// (The frontend lets some through that the simulator refuses when it gets there: a complex number and an `int[8]`.)
		if(m.kind==K.cplx) return format("slqNoOrder(%s,%s,%s,%s)",x,y,dString(text("`",op,"` for types ",ty(a)," ",ty(b)," is not yet supported")),site(at.loc));
		return format("(cast(long)((%s)%s(%s)))",x,op,y);
	}

	// ---- Values that are handed over ----
	// A value with arrays in it has one holder: a variable, or whatever goes
	// on with it. So `n:=dup(w)` copies `w`, and a function that is handed
	// `w` for a `const` parameter leaves it alone. Where `w` is not used any
	// more after that (see `LastUses`), both are for nothing: `n` can have the
	// arrays of `w`, and the function can have `w` for good. Such a call goes
	// to a second version of the function, in which that parameter is a
	// variable of its own like any other, whose last uses hand it on again.
	// The arrays that `w=f(w)` changes are changed where they are then.
	// Only in functions that work on one state: a statement per row runs more
	// than once with the same classical values.
	// The other way round, a parameter that is not `const` can be lent, in a
	// version of the function that copies what it uses up of it: where the
	// caller goes on using what it gives, that is never more than a copy of all
	// of it, and nothing for a function that only looks at it.
	static final class Handed{ // another version of a function
		Inst inst;
		ulong own;  // the `const` parameters that it has for good
		ulong lent; // the other parameters that are only lent to it
		string name, code;
		bool changes;   // it has something without a copy that the function itself copies
		string[] calls; // the versions that it hands the parameters in `own` on to
		this(Inst inst,ulong own,ulong lent){ this.inst=inst; this.own=own; this.lent=lent; name=nameOf(inst,own,lent); }
		static string nameOf(Inst inst,ulong own,ulong lent){ return inst.name~(own?format("_own%x",own):"")~(lent?format("_lent%x",lent):""); }
		string without(){ return nameOf(inst,0,lent); } // the version that copies the parameters in `own`
	}
	Handed[string] handedOver;
	Handed[] pendingHanded;
	Handed handing;              // the one that is being translated, if it is one
	bool mayHandOver;            // whether the function being translated can hand over what it holds
	bool[string] lentNames;      // its variables that belong to a caller, or to the function that holds them
	bool[string] handedNames;    // its `const` parameters that were handed over
	size_t handedUses;           // how often one of these was the reason that something could be handed on
	LastUses[void*] lastUsesMemo;
	LastUses lastUses(FunctionDef fd){
		if(auto p=cast(void*)fd in lastUsesMemo) return *p;
		return lastUsesMemo[cast(void*)fd]=new LastUses(fd);
	}
	static FunctionDef bodyOf(Inst inst){ return inst.merged?templateBody(inst.fd):inst.fd; }
	// ---- Copies that are only read ----
	// `(pl,th) := (w[0],w[1]);` copies two arrays, for nothing if the function
	// only looks at `pl` and `th`, and `w` is what it was lent, which does not
	// change while the function runs. So a variable that nothing is written
	// into, and that is only ever given copies of (components of) what does
	// not change, is these components themselves. It belongs to the function
	// as little as they do: what uses it up gets a copy.
	// Such a component can also be one of a variable of the function itself,
	// if that does not change either: nothing is written into it, and nowhere
	// does it go on as something else, which would be free to change it (see
	// `takenFrom`). And a function that is made here can hold a variable of
	// any of these kinds as it is. Where such a function is used up, it is
	// copied with what it holds.
	bool[string] readOnly; // such variables
	bool[void*] readThere; // where they are given what they are
	bool[string] unchanging; // all variables that keep what they have as long as the function runs, or until they are given something else
	bool[string] holdsThese; // the functions that hold some of them as they are
	void findReadOnly(){
		readOnly=null; readThere=null; unchanging=null; holdsThese=null;
		auto defs=mayHandOver?definitions():null;
		if(!defs) return;
		try{
			bool holds(Identifier id){ return stored(cty(ty(id),id)); }
			bool same(Expression a,Expression b){ return cty(ty(a),a).key()==cty(ty(b),b).key(); }
			// What a value is a copy of, and the expressions that make it one.
			Identifier source(Expression v,ref Expression[] nodes){
				for(;;){
					nodes~=v;
					if(auto ta=cast(TypeAnnotationExp)v){ if(!same(ta,ta.e)) return null; v=ta.e; continue; }
					if(auto ce=cast(CallExp)v) if(!isBuiltInCall(ce)&&!dispatch(ce)){
						auto t=target(ce);
						if(t.fd&&preludeBuiltin(t.fd)=="dup"&&same(ce,ce.arg)){ v=ce.arg; continue; }
					}
					break;
				}
				long[] path;
				auto id=LastUses.root(v,path);
				if(!id||!id.meaning||cast(FunctionDef)id.meaning||id.lazyCapture) return null;
				for(auto x=v;x !is id;){
					if(auto ta=cast(TypeAnnotationExp)x){ if(!same(ta,ta.e)) return null; x=ta.e; }
					else if(auto ie=cast(IndexExp)x) x=ie.e;
					else if(auto se=cast(SliceExp)x) x=se.e;
					else return null;
				}
				return id;
			}
			// (What the function was lent, and the values of the top level.)
			bool lentFor(string n){
				if(n !in lentNames||n in defs.written) return false;
				auto of=n in defs.of;
				return !of||(*of).length==1&&(*of)[0].parameter>=0;
			}
			foreach(n;lentNames.byKey) if(lentFor(n)) unchanging[n]=true;
			// (Its own variables that do not change.)
			auto gone=takenFrom(cur);
			bool[string] still;
			foreach(n;defs.of.byKey) if(n !in lentNames&&n !in defs.written&&n !in defs.captured&&n !in defs.unclear&&n !in gone){ still[n]=true; unchanging[n]=true; }
			bool fixed(Identifier id){ return id.meaning.scope_&&cast(TopScope)id.meaning.scope_||(id.meaning.getName in unchanging)!is null; }
			static struct Copy{ string[] targets; Identifier from; Expression[] nodes; }
			Copy[] copies;
			bool[string] can;
			foreach(ref g;defs.givens){
				Copy c;
				foreach(t;g.targets) if(holds(t)) c.targets~=t.meaning.getName;
				// (What nothing is kept of, like the empty rest of an array that a loop went through, need not be copied either.)
				if(!c.targets.length&&!(g.value&&g.value.type&&stored(cty(ty(g.value),g.value)))) continue;
				if(g.value) c.from=source(g.value,c.nodes);
				if(c.from&&g.whole&&!same(g.targets[0],c.nodes[0])) c.from=null;
				if(!c.targets.length&&!c.from) continue;
				foreach(n;c.targets) can[n]=true;
				copies~=c;
			}
			bool unchanged(Identifier from){ return fixed(from)||(from.meaning.getName in can)!is null; }
			foreach(n;can.keys) if(n in defs.written||n in defs.captured||n in lentNames||n in handedNames) can.remove(n);
			// (One that is given something of the function's own for good is another holder of nothing: that is no copy to be saved.)
			for(bool again=true;again;){
				again=false;
				foreach(ref c;copies){
					bool all=c.from&&unchanged(c.from);
					foreach(n;c.targets) if(n !in can) all=false;
					if(all) continue;
					foreach(n;c.targets) if(n in can){ can.remove(n); again=true; }
				}
			}
			foreach(ref c;copies) if(c.targets.length?c.targets.all!(n=>(n in can)!is null):unchanged(c.from)) foreach(x;c.nodes) readThere[cast(void*)x]=true;
			readOnly=can;
			foreach(n;still.byKey) readOnly[n]=true;
			foreach(n;readOnly.byKey) lentNames[n]=unchanging[n]=true;
		}catch(Unsupported){ readOnly=null; readThere=null; unchanging=null; }
	}
	// The variables of a function that somewhere go on as something else, whole
	// or in part, without a copy being made for that: where they are used for
	// the last time and used up, or handed to a function that keeps what it is
	// given.
	bool[string][Inst] takenMemo;
	bool[string] takenFrom(Inst inst){
		if(auto p=inst in takenMemo) return *p;
		bool[string] r;
		auto body_=bodyOf(inst);
		auto uses=lastUses(body_);
		void take(Expression e){
			long[] path;
			auto id=LastUses.root(e,path);
			if(!id||!id.meaning||cast(FunctionDef)id.meaning) return;
			try if(e.type&&!stored(cty(ty(e),e))) return; catch(Unsupported){}
			r[id.meaning.getName]=true;
		}
		bool isLast(Expression e){ return (cast(void*)e in uses.last)||(cast(void*)e in uses.needed); }
		void look(Expression e){
			if(!e||cast(Type)e||cast(FunctionDef)e||cast(LambdaExp)e) return;
			if(auto fe=cast(ForgetExp)e){ look(fe.val); return; }
			if(auto le=cast(LetExp)e){ foreach(x;le.s.s) look(x); look(le.e); return; }
			long[] path;
			if(auto id=LastUses.root(e,path)){
				if(e.implicitDup?isLast(e):!e.constLookup) take(e);
				for(Expression x=e;x !is id;){
					if(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
					else if(auto ie=cast(IndexExp)x){ look(ie.a); x=ie.e; }
					else if(auto se=cast(SliceExp)x){ look(se.l); look(se.r); x=se.e; }
					else break;
				}
				return;
			}
			if(auto de=cast(DefineExp)e){ look(de.e2); return; }
			if(auto ae=cast(AssignExp)e){ look(ae.e2); return; }
			if(auto ce=cast(CallExp)e){
				void given(Expression a){
					auto x=a;
					while(auto ta=cast(TypeAnnotationExp)x) x=ta.e;
					if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) given(y); return; }
					if(auto ve=cast(VectorExp)x){ foreach(y;ve.e) given(y); return; }
					if(x.constLookup&&isLast(x)) take(x);
				}
				given(ce.arg);
			}
			if(auto we=cast(WithExp)e) look(we.itrans);
			foreach(x;e.components) look(x);
		}
		look(body_.body_);
		return takenMemo[inst]=r;
	}
	// Whether the use of a variable, or of a component of one, is the last one of what belongs to the function.
	bool ends(Expression e){
		if(!mayHandOver||branch||kernel!is null||!cur) return false;
		auto fd=bodyOf(cur);
		if(!fd||!fd.body_||cast(void*)e !in lastUses(fd).last) return false;
		return belongs(e);
	}
	// Whether a variable, or one with this component, belongs to the function.
	private bool belongs(Expression e){
		long[] path;
		auto id=LastUses.root(e,path);
		if(!id||!id.meaning||id.lazyCapture||id.meaning.scope_&&cast(TopScope)id.meaning.scope_) return false;
		auto name=id.meaning.getName;
		if(name in lentNames) return false;
		if(name in handedNames) handedUses++;
		return true;
	}
	// A copy of a value for a use after which the value goes on: of a tuple,
	// only the components that are used again are copied.
	string copied(Expression e,string code){
		auto whole="slqDup("~code~")";
		if(!mayHandOver||branch||kernel!is null||!cur||cast(void*)e in lifted) return whole;
		auto fd=bodyOf(cur);
		if(!fd||!fd.body_) return whole;
		auto needed=cast(void*)e in lastUses(fd).needed;
		if(!needed||!cast(Identifier)e) return whole;
		auto t=cty(ty(e),e);
		if(t.kind!=K.tuple||!code.startsWith("v_")||!code.all!(c=>c=='_'||c>='0'&&c<='9'||c>='a'&&c<='z'||c>='A'&&c<='Z')) return whole;
		// (A component that ends here, with something in it to be copied, or it is not worth it.)
		if(!iota(t.elems.length).any!(i=>!(*needed>>i&1)&&stored(t.elems[i]))) return whole;
		handedSeen=handedUses;
		if(!handedOn(belongs(e))) return whole;
		string[] parts;
		foreach(i,et;t.elems){
			auto part=format("%s.f%s",code,i);
			parts~=stored(et)&&(*needed>>i&1)?"slqDup("~part~")":part;
		}
		return t.cname()~"("~parts.join(",")~")";
	}
	// (`yes`: whether something is had without a copy. Notes whether a parameter that was handed over is the reason.)
	size_t handedSeen;
	bool handedOn(bool yes){
		immutable via=handedUses!=handedSeen;
		handedSeen=handedUses;
		if(yes&&via&&handing) handing.changes=true;
		return yes;
	}
	// Whether the value of a call is one that nobody else has.
	bool givesOwn(CallExp ce){
		if(isBuiltInCall(ce)||dispatch(ce)) return false;
		auto g=target(ce);
		if(!g.fd) return false;
		auto prim=preludeBuiltin(g.fd);
		if(prim=="dup") return true;
		return !prim&&g.inst&&!gateName(g.fd)&&!preludeTemplate(ce,g);
	}
	// Whether an expression is a component of what a call gives, the rest of which nobody gets.
	bool ofCall(Expression e){
		if(kernel!is null||!cast(IndexExp)e&&!cast(SliceExp)e) return false;
		for(;;){
			if(cast(void*)e in lifted) return false;
			if(auto ie=cast(IndexExp)e){ e=ie.e; continue; }
			if(auto se=cast(SliceExp)e){ e=se.e; continue; }
			break;
		}
		auto ce=cast(CallExp)e;
		return ce&&givesOwn(ce);
	}
	// Whether nobody else has, or goes on using, what the expression gives:
	// it was made for this use, or the variables that it is made of end here.
	bool handsOver(Expression e){
		if(!mayHandOver||branch||kernel!is null||!e.type||cast(void*)e in lifted) return false;
		CTy t;
		try t=cty(ty(e),e); catch(Unsupported){ return false; }
		if(!stored(t)) return true;
		if(auto ta=cast(TypeAnnotationExp)e) return handsOver(ta.e);
		if(auto tpl=cast(TupleExp)e) return tpl.e.all!(x=>handsOver(x));
		if(auto ve=cast(VectorExp)e) return ve.e.all!(x=>handsOver(x));
		if(auto ce=cast(CallExp)e) return givesOwn(ce);
		long[] path;
		return LastUses.root(e,path)&&(e.implicitDup||ends(e));
	}
	// Which parameter it is, of all those of the function; -1 if it is none that can be handed something.
	static ptrdiff_t parameterIndex(Inst inst,Parameter p){
		ptrdiff_t i=0;
		auto inner=inst.merged?templateBody(inst.fd):null;
		foreach(fd;inner?[inst.fd,inner]:[inst.fd]) foreach(q;fd.params){ if(q is p) return i<64?i:-1; i++; }
		return -1;
	}
	enum handedMark='\x05'; // before the name of a second version, until it is known which of them there are
	string requestHanded(Inst inst,ulong own,ulong lent){
		auto h=new Handed(inst,own,lent);
		if(h.name !in handedOver) pendingHanded~=handedOver[h.name]=h;
		return handedMark~h.name;
	}
	// Whether a parameter that is not `const` can be lent: nothing is written
	// into it, and no function goes on with it.
	bool lendable(Inst inst,Parameter p){
		if(needsBranch(inst)||effect(inst)&8) return false;
		auto body_=bodyOf(inst);
		if(!body_||!body_.body_) return false;
		auto defs=definitions(inst);
		auto n=p.getName;
		if(n in defs.written||n in defs.captured||n in defs.unclear) return false;
		auto of=n in defs.of;
		return of&&(*of).length==1&&(*of)[0].parameter>=0;
	}
	// Whether an argument is had for good without a copy: it was made for the call, or the variables in it end there.
	bool free(Expression e){
		if(auto ta=cast(TypeAnnotationExp)e) return free(ta.e);
		if(auto tpl=cast(TupleExp)e) return tpl.e.all!(x=>free(x));
		if(auto ve=cast(VectorExp)e) return ve.e.all!(x=>free(x));
		long[] path;
		auto le=cast(LambdaExp)e;
		if(!le&&!LastUses.root(e,path)||!e.type) return true;
		try if(!stored(cty(ty(e),e))) return true; catch(Unsupported) return true;
		if(le) return kernel!is null||branch; // (it would hold copies of what it uses)
		return e.implicitDup?ends(e):e.constLookup||!sharedUse(e)&&!isBeside(e);
	}
	// Lends the value of an argument to a call: nothing in it is copied for that.
	bool[void*] lentUses;
	string lentTo(Expression e,CTy t){
		void mark(Expression e,bool yes){
			if(auto ta=cast(TypeAnnotationExp)e) return mark(ta.e,yes);
			if(auto tpl=cast(TupleExp)e){ foreach(x;tpl.e) mark(x,yes); return; }
			if(auto ve=cast(VectorExp)e){ foreach(x;ve.e) mark(x,yes); return; }
			long[] path;
			if(!cast(LambdaExp)e&&!LastUses.root(e,path)) return;
			if(yes) lentUses[cast(void*)e]=true; else lentUses.remove(cast(void*)e);
		}
		mark(e,true);
		scope(exit) mark(e,false);
		return exprAs(e,t);
	}
	// Whether an argument can be lent while the others are computed, and
	// given to the same call: they change no variable, and none of them hands
	// over the same one.
	static bool leftAlone(Expression e,Expression[] others){
		bool[string] mine;
		void names(Expression x){
			if(auto id=cast(Identifier)x) if(id.meaning) mine[id.meaning.getName]=true;
			foreach(y;x.components) if(y) names(y);
		}
		names(e);
		bool ok=true;
		void look(Expression x){
			if(!x||!ok) return;
			if(cast(LetExp)x||cast(DefineExp)x||cast(AAssignExp)x||cast(FunctionDef)x){ ok=false; return; }
			if(auto id=cast(Identifier)x) if(id.meaning&&!id.constLookup&&!id.implicitDup&&id.meaning.getName in mine){ ok=false; return; }
			foreach(y;x.components) look(y);
		}
		foreach(x;others) look(x);
		return ok;
	}
	// A second version that never has anything without a copy is the function
	// itself after all. Asks for those functions; whether there are any that
	// are not translated yet.
	bool[string] handedUseful;
	bool settleHanded(){
		handedUseful=null;
		foreach(name,h;handedOver) if(h.changes||!h.own) handedUseful[name]=true;
		for(bool again=true;again;){
			again=false;
			foreach(name,h;handedOver) if(name !in handedUseful&&h.calls.any!(c=>(c in handedUseful)!is null)){ handedUseful[name]=true; again=true; }
		}
		foreach(name;handedOver.keys.sort) if(name !in handedUseful){
			auto h=handedOver[name];
			if(h.lent) requestHanded(h.inst,0,h.lent);
			else request(h.inst);
		}
		return pending.length!=0||pendingHanded.length!=0;
	}
	// The functions as they are in the end.
	string settledBodies(){
		string[] codes, names;
		void put(string code,string of){
			auto r=appender!string;
			for(;;){
				immutable k=code.indexOf(handedMark);
				if(k<0) break;
				r.put(code[0..k]);
				code=code[k+1..$];
				immutable e=code.indexOf('(');
				auto name=code[0..e];
				r.put(name in handedUseful?name:handedOver[name].without());
				code=code[e..$];
			}
			r.put(code);
			codes~=said(r.data); names~=of;
		}
		auto ofBody=new string[](bodies.length);
		bool[string] mayGo;
		foreach(inst,at;bodyAt){
			ofBody[at]=inst.name;
			if(!needsBranch(inst)&&inst !in entered) mayGo[inst.name]=true;
		}
		foreach(k,b;bodies) put(b,ofBody[k]);
		foreach(name;handedOver.keys.sort) if(name in handedUseful){
			put(handedOver[name].code,name);
			if(!needsBranch(handedOver[name].inst)) mayGo[name]=true;
		}
		putInPlace(codes,names,mayGo);
		foreach(k;toldNumber.keys.sort) if(toldNumber[k]) codes~="int "~toldName(k)~";\n";
		return codes.join("");
	}
	// A function that is called from one place only, which is in a loop, goes
	// there: a call can cost more than what the function does for a pixel. The
	// D compiler does not see that there is no other call, since functions
	// can be called from outside of their module. (Not a long one: it is
	// compiled where it stands as well.)
	enum longestInPlace=200; // lines
	static void putInPlace(string[] codes,string[] names,bool[string] mayGo){
		static struct Calls{ int times; size_t from; bool looped; }
		Calls[string] calls;
		size_t[string] at;
		foreach(k,name;names) at[name]=k;
		foreach(k,code;codes){
			size_t[] loops; // how far those around are indented
			foreach(l;code.splitter('\n')){
				size_t depth=0;
				while(depth<l.length&&l[depth]=='\t') depth++;
				while(loops.length&&depth<=loops[$-1]) loops.length-=1;
				if(l.canFind(callMark)){
					auto parts=l.split(callMark);
					for(size_t i=2;i<parts.length;i+=2){
						auto e=parts[i].indexOf('(');
						if(e<0) continue;
						auto c=&calls.require(parts[i][0..e],Calls());
						c.times++; c.from=k; c.looped=loops.length!=0;
					}
				}
				if(l[depth..$].startsWith("for (")) loops~=depth;
			}
		}
		bool goes(string name){
			auto c=name in calls;
			return c&&c.times==1&&c.looped&&name in mayGo&&codes[at[name]].count('\n')<=longestInPlace;
		}
		foreach(k,name;names){
			if(!goes(name)) continue;
			// (Not into itself, by way of others that go into one another.)
			size_t to=k;
			bool round=false;
			foreach(_;0..names.length){
				to=calls[names[to]].from;
				if(to==k){ round=true; break; }
				if(!goes(names[to])) break;
			}
			if(!round) codes[k]="pragma(inline,true) "~codes[k];
		}
	}

	// ---- The order of operands ----
	// An operand is part of an expression in D. Some need statements ahead of
	// that, as a `let`, a comprehension or a conditional value does. What the
	// operands before such a one give is kept in variables then, ahead of
	// these statements: they come first in the simulator, and the statements
	// can define again what they read.
	void settle(string[] before,size_t mark){
		if(lines.length<=mark) return;
		foreach(ref code;before){
			if(steady(code)) continue;
			auto tmp=format("t%s",tmpCounter++);
			lines.insertInPlace(mark++,"\t".replicate(indent)~"auto "~tmp~" = "~code~";");
			code=tmp;
		}
	}
	// A number, or a variable that is written once: it is the same anywhere, and nothing happens where it stands.
	static bool steady(string code){
		foreach(head;["Z.tiny(","Z("]) if(code.startsWith(head)&&code.endsWith(")")){ code=code[head.length..$-1]; break; }
		if(code.endsWith("L")) code=code[0..$-1];
		if(code.startsWith("-")||code.startsWith("t")) code=code[1..$];
		return code.length&&code.all!(c=>c>='0'&&c<='9');
	}
	void both(out string x,out string y,lazy string a,lazy string b){
		string[2] r;
		r[0]=a;
		immutable mark=lines.length;
		r[1]=b;
		settle(r[0..1],mark);
		x=r[0]; y=r[1];
	}
	void each(out string x,out string y,out string z,lazy string a,lazy string b,lazy string c){
		string[3] r;
		both(r[0],r[1],a,b);
		immutable mark=lines.length;
		r[2]=c;
		settle(r[0..2],mark);
		x=r[0]; y=r[1]; z=r[2];
	}
	string expr(Expression e){
		translating~=e;
		scope(exit){ translating.length-=1; translating.assumeSafeAppend(); }
		auto r=placed(expr1(e));
		if(readThere.length&&cast(void*)e in readThere||lentUses.length&&cast(void*)e in lentUses){
			auto t=cty(ty(e),e);
			return t.kind==K.array&&!r.startsWith("cast(")?format("cast(%s)(%s)",t.cname(),r):r;
		}
		// D slices alias: copy exactly where Silq duplicates. That is where
		// a value is used and lives on, whatever holds the array: a tuple
		// with an array inside, or a function that captured one.
		if(e.implicitDup){
			if(e.type&&stored(cty(ty(e),e))&&!handedOn(ends(e))&&!ofCall(e)) r=copied(e,r);
		}else if(!e.constLookup&&e.type&&(sharedUse(e)||isBeside(e))&&stored(cty(ty(e),e))) r="slqDup("~r~")";
		return r;
	}
	// (See `LastUses.besides`.)
	bool isBeside(Expression e){
		if(!cur) return false;
		auto fd=bodyOf(cur);
		return fd&&fd.body_&&cast(void*)e in lastUses(fd).besides;
	}
	// Whether a value of the type has storage that a second holder of the
	// value would share with the first.
	bool stored(CTy t){
		bool[int] seen;
		bool rec(CTy t){
			if(t.kind==K.array) return true;
			if(t.kind==K.tuple||t.kind==K.sum) return t.elems.any!(x=>rec(x));
			if(t.kind==K.fn&&t.fn>=0&&t.fn<shapeList.length){
				if(t.fn in seen) return false;
				seen[t.fn]=true;
				auto sh=shapeList[t.fn];
				if(sh.isSet) return sh.alts.any!(a=>rec(fnTy(a)));
				return fieldsOf(sh).any!(f=>rec(f.t));
			}
			return false;
		}
		return rec(t);
	}
	// A value that is used up where more than one use gets the same value:
	// a classical variable of the function, or what was computed for the
	// statement beforehand, in a statement that runs once per row (each row
	// uses up its own, and the first row is run twice, see `qProbe`); and a
	// value of the top level, which every use computes anew in the simulator.
	bool sharedUse(Expression e){
		if(auto id=cast(Identifier)e){
			if(id.meaning&&cast(FunctionDef)id.meaning&&kernel is null) return (id.meaning.getName in holdsThese)!is null;
			if(!id.meaning) return false;
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) return true;
			if(id.meaning.getName in readOnly) return true;
			// (What the frontend makes of a function that is turned around can use up a `const` parameter as it is.)
			for(auto d=id.meaning;d;d=d.splitFrom) if(auto p=cast(Parameter)d){ if(p.isConst) return true; break; }
			return kernel!is null&&!(branch&&isQuantum(ty(e)));
		}
		if(readOnly.length){
			long[] path;
			auto id=LastUses.root(e,path);
			if(id&&id.meaning&&id.meaning.getName in readOnly) return true;
		}
		if(kernel is null) return false;
		if(auto l=cast(void*)e in lifted) return !l.column&&!l.tree;
		if(auto ie=cast(IndexExp)e) return !(branch&&isQuantum(ty(ie.e)));
		if(auto se=cast(SliceExp)e) return !(branch&&isQuantum(ty(se.e)));
		return false;
	}
	// The type that says how a value is laid out and printed.
	static Expression shape(Expression type){
		for(;;){
			if(auto ct=cast(ClassicalTy)type) type=ct.inner;
			else if(auto ut=cast(UnionTy)type) type=ut.cod;
			else return type;
		}
	}
	static Expression elementOf(Expression type){
		type=shape(type);
		if(auto at=cast(ArrayTy)type) return at.next;
		if(auto vt=cast(VectorTy)type) return vt.next;
		return null;
	}
	// Whether an expression has the type ⊥, or a type without values of its
	// own accord (a tuple with a component of the type ⊥).
	bool never(Expression e){
		if(!e||!e.type||cast(Type)e) return false;
		// (Asked first: ⊥ is a subtype of everything, of the type of types too.)
		if(cast(BottomTy)unclassical(ty(e))) return true;
		if(isTypeTy(ty(e))||isFunTy(ty(e))) return false;
		try return empty(cty(ty(e),e)); catch(Exception) return false;
	}
	static bool empty(CTy t){ return t.kind==K.tuple&&(t.never||t.elems.any!(x=>empty(x)))||t.kind==K.sum&&t.elems.all!(x=>empty(x)); }
	// The same of a type: nothing is ever printed by it.
	static bool valueless(Expression t){
		t=unclassical(t);
		if(!t) return false;
		if(cast(BottomTy)t) return true;
		if(cast(ArrayTy)t||cast(ProductTy)t) return false;
		if(auto vt=cast(VectorTy)t) return false;
		if(auto tt=t.isTupleTy()) return iota(tt.length).any!(i=>valueless(tt[i]));
		return false;
	}
	// An operator, an index or the like with an operand of such a type: the
	// operand fails, or does not end, before there is anything to compute.
	bool neverOperand(Expression e){
		// (Not `&&` and `||`: their right operand is computed only if it is asked for.)
		if(cast(DefineExp)e||cast(AAssignExp)e||cast(AndThenExp)e||cast(OrElseExp)e) return false;
		if(!(cast(ABinaryExp)e||cast(AUnaryExp)e||cast(IndexExp)e||cast(SliceExp)e||cast(FieldExp)e)) return false;
		foreach(x;e.components) if(never(x)) return true;
		return false;
	}
	// An expression of the type ⊥ that is an operator, an index or the like:
	// its operands in order, one of which fails or does not end; an index
	// that the types know to be out of range fails as such.
	string neverExpr(Expression e){
		if(cast(CallExp)e||cast(Identifier)e||cast(TypeAnnotationExp)e||cast(LetExp)e||cast(IteExp)e||cast(AssertExp)e||cast(CompoundExp)e||cast(LiteralExp)e||cast(LambdaExp)e) return null;
		string[] parts;
		foreach(x;e.components) if(x.type&&!cast(Type)x&&(never(x)||!isTypeTy(ty(x)))){
			// (A quantum operand has no value outside a statement per row, and what it is does not matter.)
			if(branch&&kernel is null&&mentionsQuantum(x)){ lift(x); continue; }
			parts~=expr(x);
		}
		immutable index=cast(IndexExp)e||cast(SliceExp)e;
		return format("slqNeverOf(%s,%s%s)",index?"true":"false",siteCode(e.loc,failsClassically(e,"slqNeverOf")),parts.map!(x=>","~x).join);
	}
	// (So a real number that is exact, as 1^(1/2) is, stays that: `x:!ℝ` for a variable `x` of this type is `x`.)
	static bool hasTypeAlready(TypeAnnotationExp ta){
		if(!ta.e.type||!ta.type||ta.e.type!=ta.type) return false;
		auto t=unclassical(ta.type);
		return t==ℝ(false)||t==ℝ(true)||t==ℂ(false)||t==ℂ(true)||computesSizes(ta.type);
	}
	// Whether a length or a width in a type is computed by a function of the program.
	static bool computesSizes(Expression t){
		bool found=false;
		void size(Expression n){
			if(!n) return;
			if(cast(CallExp)n) found=true;
			foreach(x;n.components) size(x);
		}
		void look(Expression x){
			if(!x||found) return;
			if(auto ct=cast(ClassicalTy)x) return look(ct.inner);
			if(auto vt=cast(VectorTy)x){ size(vt.num); return look(vt.next); }
			if(auto at=cast(ArrayTy)x) return look(at.next);
			if(auto tt=cast(TupleTy)x){ foreach(y;tt.types) look(y); return; }
			if(auto it=isFixedIntTy(x)) size(it.bits);
		}
		look(t);
		return found;
	}
	// A type as a value. Nothing of it is kept, but what it is made of is
	// computed where the simulator computes it: a call in it runs (a
	// function that gives a type, a measurement in a width).
	void typeRuns(Expression x,bool statements=false){
		bool calls(Expression x){
			bool found=false;
			walk(x,(y){ if(cast(CallExp)y) found=true; });
			return found;
		}
		void effects(Expression x){
			if(!x||cast(Identifier)x||cast(LiteralExp)x) return;
			if(auto ta=cast(TypeAnnotationExp)x) if(x.type&&isTypeTy(x.type)){ effects(ta.e); return; }
			if(x.type&&isTypeTy(x.type)){
				if(auto ce=cast(CallExp)x){
					// (`uint[n]`: what it is made of. Any other call that gives a type is a call.)
					auto cid=cast(Identifier)unwrap(ce.e);
					if(cid&&cast(DatDecl)cid.meaning){
						effects(ce.arg);
						// (The units modulo 0: the simulator refuses the type where it is made.)
						if(cid.name=="ℤstar"||cid.name=="Zstar"){
							immutable message="argument of `ℤstar` cannot be `0`";
							line(format("if((%s)==Z(0L)) slqFail\x02(%s,%s);",exprAs(ce.arg,CTy(K.big,0,true)),dString(message),siteCode(x.loc,true)));
						}
						return;
					}
					auto fd=dispatch(ce)?null:target(ce).fd;
					if(fd&&preludeBuiltin(fd)=="dup"){ effects(ce.arg); return; }
					line("cast(void)("~call(ce)~");");
					return;
				}
				if(auto le=cast(LetExp)x) if(statements){
					stmt(le.s);
					if(!failed) effects(le.e);
					return;
				}
				if(cast(LetExp)x||cast(IteExp)x||cast(LambdaExp)x||cast(FunctionDef)x) unsupported(x,"type that is computed by statements, as a value");
				foreach(c;x.components) effects(c);
				return;
			}
			// (A value inside a type, a width or a length: computed if that does something.)
			if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) effects(y); return; }
			if(calls(x)||cast(AssertExp)x) line("cast(void)("~expr(x)~");");
		}
		effects(x);
	}
	// A type that is given to a function is known from the program, and
	// computed only if that does something else: `f[assert(0)]()`.
	void typeArgument(Expression a){
		bool does=false;
		walk(a,(x){
			if(cast(AssertExp)x) does=true;
			if(auto ce=cast(CallExp)x) if(!dispatch(ce)){ auto tg=target(ce); if(tg.inst?effect(tg.inst)!=0:tg.fd&&(says(tg.fd)||dumps(tg.fd))) does=true; }
		});
		if(does) typeRuns(a,true);
	}
	// The same of the types that a function is given before it is called.
	void typeArguments(Expression f){
		for(;;){
			auto ce=cast(CallExp)bare(f);
			if(!ce||!ce.isSquare) return;
			auto tpl=cast(TupleExp)ce.arg;
			foreach(a;tpl?tpl.e:[ce.arg]) if(a.type&&typeLike(ty(a))&&cast(void*)a !in lifted){
				typeArgument(a);
				// (Done, for what looks for something that has to be done before the call.)
				if(branch&&kernel is null){ auto none=CTy(K.tuple); lifted[cast(void*)a]=Lifted(none.cname()~"()",false,none); }
			}
			f=ce.e;
		}
	}
	string typeValue(Expression e){
		// A variable: the type that it was given as a value here; what a
		// parameter that is a type was given; what its definition says.
		if(auto id=cast(Identifier)e) if(id.meaning){
			auto it=CTy(K.tuple);
			it.typeVal=true;
			auto key=slotKey(id.meaning.getName,it);
			if(key in locals||key in enclosing) return readLocal(id.meaning.getName,it,false);
			for(auto d=id.meaning;d;d=d.splitFrom) for(auto x=env;x;x=x.parent) if(auto p=d in x.types) return "SlqType("~typeText(*p,e)~")";
			// (A name of the top level for a type: what it is defined as.)
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) if(auto init=id.getInitializer()) if(init !is e) return typeValue(init);
			auto u=unfoldTypeVariable(id);
			if(!u||u is id) unsupported(e,"type as a value that is not known here");
			return typeValueOf(rt(u),e);
		}
		if(cast(IteExp)e) return typeValueOf(e,e);
		// (A call that gives a type gives its text.)
		if(auto ce=cast(CallExp)e){
			auto cid=cast(Identifier)unwrap(ce.e);
			if(!(cid&&cast(DatDecl)cid.meaning)){
				if(auto d=dispatch(ce)) return expr(d);
				auto fd=target(ce).fd;
				if(fd&&preludeBuiltin(fd)=="dup") return typeValue(ce.arg);
				return call(ce);
			}
		}
		typeRuns(e);
		return typeValueOf(rt(e),e);
	}
	// A type that a function defines or is given, not a name of the library or of the top level.
	static bool givenType(Identifier id){
		auto d=id.meaning;
		return d&&!cast(DatDecl)d&&!cast(FunctionDef)d&&id.type&&typeLike(id.type)&&d.scope_&&d.scope_.getFunction();
	}
	// The value of a type that is what it is only in the running program:
	// one of a list of types, one of two.
	bool anyNumber; // for what an error says, any number will do
	string typeValueOf(Expression t,Expression at){
		while(auto ta=cast(TypeAnnotationExp)t) t=ta.e;
		if(auto ie=cast(IndexExp)t){
			auto bt=cty(ty(ie.e),ie.e);
			auto tv=CTy(K.tuple);
			tv.typeVal=true;
			if(bt.kind==K.array&&bt.elems[0].typeVal){ string a,i; both(a,i,expr(ie.e),expr(ie.a)); return format("slqAt(%s,%s)",a,i); }
			if(bt.kind==K.tuple&&bt.elems.length&&bt.elems.all!(x=>x.typeVal)){
				auto tmp=freshLocal(bt);
				line(tmp~" = "~expr(ie.e)~";");
				return format("slqAt([%s],%s)",iota(bt.elems.length).map!(k=>format("%s.f%s",tmp,k)).join(","),expr(ie.a));
			}
		}
		if(auto ie=cast(IteExp)t) if(ie.then.s.length==1&&ie.othw&&ie.othw.s.length==1&&!isQuantum(ty(ie.cond))){
			auto tv=CTy(K.tuple);
			tv.typeVal=true;
			auto tmp=freshLocal(tv);
			line("if ("~truth(expr(ie.cond),ie.cond)~") {"); indent++;
			line(tmp~" = "~typeValue(ie.then.s[0])~";"); indent--;
			line("} else {"); indent++;
			line(tmp~" = "~typeValue(ie.othw.s[0])~";"); indent--;
			line("}");
			return tmp;
		}
		foreach(id;t.freeIdentifiers) if(givenType(id)) unsupported(at,"type that is put together of types that only the running program knows");
		return "SlqType("~typeText(t,at)~")";
	}
	// The text of a type, as the simulator prints the type as a value: the
	// type with the numbers that the variables in it hold. The simulator puts
	// the numbers into the type and prints the result with the frontend,
	// which decides how it is written (`(𝔹^n)→!𝔹` is printed `𝔹^1 → !𝔹` for
	// an `n` of 1, and `(𝔹^3) → !𝔹` for one of 3). The frontend is asked here
	// too, with numbers that stand for the values: three times, with other
	// numbers each time, which shows where the text has a number that the
	// values give, and how (`𝔹^(m+1)`); and with 0 and 1, for which the
	// frontend may write the type differently. The program then writes
	// the values where they go.
	// (`valueOf`: the code of what a variable holds, where that is not the variable.)
	string typeText(Expression t,Expression at,string delegate(Identifier) valueOf=null){
		if(t.brackets){ auto b=t.brackets; t.brackets=0; scope(exit) t.brackets=b; return typeText(t,at,valueOf); }
		Identifier[] ids;
		foreach(id;t.freeIdentifiers){
			if(ids.canFind!(x=>x.id==id.id)) continue;
			if(!id.meaning||cast(DatDecl)id.meaning||cast(FunctionDef)id.meaning) continue;
			if(!id.type||!id.type.isClassical()||isTypeTy(id.type)||isFunTy(id.type)) continue;
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) continue;
			CTy it;
			try it=cty(ty(id),id); catch(Unsupported){ continue; }
			if(!it.integral()) continue;
			ids~=id;
		}
		if(!ids.length) return dString(t.toString());
		enum most=6;
		if(ids.length>most) unsupported(at,"type as a value with more than six numbers in it");
		// The numbers that stand for the values: some, then each of them another one, the rest as before, then other ones twice.
		static immutable ulong[most][4] numbers=[[900000007UL,700000001UL,500000003UL,314159269UL,271828189UL,161803399UL],
			[812345693UL,623456797UL,434567903UL,335577991UL,246813581UL,192837473UL],
			[987654337UL,765432121UL,543210019UL,378912347UL,298765433UL,123456791UL],
			[934127651UL,741852963UL,598237641UL,355113559UL,213243547UL,187654321UL]];
		// The values, once.
		string[] vals;
		foreach(id;ids){
			if(valueOf){ vals~=valueOf(id); continue; }
			auto tmp=freshLocal(CTy(K.big,0,true));
			line(tmp~" = "~exprAs(id,CTy(K.big,0,true))~";");
			vals~=tmp;
		}
		// (`cls`: for each value the number that it is taken to be, or -1 for any other number.)
		string textWith(BigInt[] values){
			MapSX!(Id,Expression) sub;
			foreach(k,id;ids) sub[id.id]=LiteralExp.makeInteger(values[k]);
			try return t.substitute(sub).toString();
			catch(Exception){ unsupported(at,"type as a value that the frontend cannot write with its numbers"); assert(0); }
		}
		static BigInt number(size_t row,size_t k){ return BigInt(to!string(numbers[row][k])); }
		static string[] tokens(string x){
			import std.ascii: isDigit;
			string[] r;
			size_t i=0;
			while(i<x.length){
				size_t j=i;
				immutable dig=isDigit(x[i]);
				while(j<x.length&&isDigit(x[j])==dig) j++;
				r~=x[i..j];
				i=j;
			}
			return r;
		}
		// A number in the text that the values give: `d` plus `m[k]` times value `k`.
		static struct Hole{ BigInt d; BigInt[] m; }
		Hole[] holesOfAll; // of the text for values none of which is taken to be a number
		// The text for the values `cls`: D code that gives it.
		string templ(long[] cls){
			size_t[] free;
			foreach(k;0..ids.length) if(cls[k]<0) free~=k;
			BigInt[] valuesOf(size_t row,size_t other=size_t.max){
				BigInt[] r;
				foreach(k;0..ids.length) r~=cls[k]>=0?BigInt(cls[k]):number(k==other?1:row,k);
				return r;
			}
			BigInt[][] probes=[valuesOf(0)];
			foreach(k;free) probes~=valuesOf(0,k);
			probes~=[valuesOf(2),valuesOf(3)];
			string[][] tk;
			foreach(values;probes) tk~=tokens(textWith(values));
			foreach(x;tk[1..$]) if(x.length!=tk[0].length) unsupported(at,"type as a value whose text depends on the numbers in it");
			// The text in pieces: what is written as it is, and the numbers that the values give.
			static struct Piece{ string lit; bool number; Hole h; bool checked; }
			Piece[] pieces;
			string lit;
			void flush(){ if(lit.length){ pieces~=Piece(lit); lit=null; } }
			foreach(i;0..tk[0].length){
				if(tk[1..$].all!(x=>x[i]==tk[0][i])){ lit~=tk[0][i]; continue; }
				import std.ascii: isDigit;
				if(!tk.all!(x=>isDigit(x[i][0]))) unsupported(at,"type as a value whose text depends on the numbers in it");
				BigInt[] n;
				foreach(x;tk) n~=BigInt(x[i]);
				// The number is `d` and a multiple of each value: what changes with a value says which, the last texts have to agree.
				bool whole=true;
				Hole h;
				h.d=n[0];
				h.m=new BigInt[ids.length];
				foreach(j,k;free){
					auto by=probes[j+1][k]-probes[0][k], diff=n[j+1]-n[0];
					if(diff%by!=0){ whole=false; break; }
					h.m[k]=diff/by;
					h.d-=h.m[k]*probes[0][k];
				}
				if(whole) foreach(pr,values;probes){
					auto v=h.d;
					foreach(k;free) v+=h.m[k]*values[k];
					if(v!=n[pr]){ whole=false; break; }
				}
				if(!whole||h.m.all!(x=>x==0)) unsupported(at,"type as a value whose text depends on the numbers in it");
				flush();
				if(free.length==ids.length) holesOfAll~=h;
				// The frontend can write a type another way where a number in it is 0 or 1. A value
				// itself is not (see `build`), nor is a sum of values and of what is not negative.
				immutable single=h.m.count!(x=>x!=0)==1;
				immutable plain=single&&h.d==0&&h.m.any!(x=>x==1);
				BigInt least=h.d;
				bool rising=true;
				foreach(k;free){ if(h.m[k]<0) rising=false; least+=2*h.m[k]; }
				pieces~=Piece(null,true,h,!plain&&!(rising&&least>=2));
			}
			flush();
			// The text that the pieces give for values.
			string written(BigInt[] values){
				string r;
				foreach(pc;pieces){
					if(!pc.number){ r~=pc.lit; continue; }
					auto v=pc.h.d;
					foreach(k;free) v+=pc.h.m[k]*values[k];
					r~=text(v);
				}
				return r;
			}
			// Any other number is asked about: the frontend writes the type with values that make
			// it 0 and 1, the others as before. If that is the text with 0 and 1 written in, the
			// number is written like any other; if not, it is checked when the program runs.
			foreach(ref pc;pieces) if(pc.number&&pc.checked){
				bool regular=true;
				foreach(want;[BigInt(0),BigInt(1)]) foreach(row;[size_t(0),size_t(2)]){
					bool made=false;
					foreach(j;free){
						if(pc.h.m[j]==0) continue;
						auto values=valuesOf(row);
						auto rest=want-pc.h.d;
						foreach(k;free) if(k!=j) rest-=pc.h.m[k]*values[k];
						if(rest%pc.h.m[j]!=0) continue;
						auto vj=rest/pc.h.m[j];
						if(vj<2) continue;
						values[j]=vj;
						string got;
						try got=textWith(values); catch(Unsupported){ continue; }
						if(got!=written(values)){ regular=false; }
						made=true;
						break;
					}
					if(!made) regular=false;
				}
				if(regular) pc.checked=false;
			}
			string code;
			foreach(pc;pieces){
				if(!pc.number){ code~=(code.length?"~":"")~dString(pc.lit); continue; }
				string v;
				foreach(k;free){
					if(pc.h.m[k]==0) continue;
					auto term=pc.h.m[k]==1?vals[k]:format("slqMul(%s,%s)",bigLiteral(pc.h.m[k]),vals[k]);
					v=v.length?format("slqAdd(%s,%s)",v,term):term;
				}
				if(pc.h.d!=0) v=format("slqAdd(%s,%s)",v,bigLiteral(pc.h.d));
				if(pc.checked&&!anyNumber) v=format("slqTypeNumber(%s)",v);
				code~=(code.length?"~":"")~"("~v~").toString()";
			}
			return code.length?code:"\"\"";
		}
		// The numbers that a value can be for which the frontend may write the type another way:
		// 0 and 1, and what makes a number in the text that the value alone gives 0 or 1.
		long[][] special;
		foreach(k;0..ids.length) special~=[0L,1L];
		{
			auto all=new long[ids.length];
			all[]=-1;
			try templ(all); catch(Unsupported){}
			foreach(h;holesOfAll){
				if(h.m.count!(x=>x!=0)!=1) continue;
				foreach(k;0..ids.length) if(h.m[k]!=0) foreach(want;[BigInt(0),BigInt(1)]){
					if((want-h.d)%h.m[k]!=0) continue;
					auto v=(want-h.d)/h.m[k];
					if(v>=2&&v<1000&&!special[k].canFind(v.toLong())) special[k]~=v.toLong();
				}
			}
		}
		string build(size_t k,long[] cls){
			if(k==ids.length) return templ(cls);
			auto g=build(k+1,cls~-1L);
			string r=g;
			static string squash(string x){ return x.replace("\"~\"",""); }
			foreach_reverse(sv;special[k]){
				string z;
				try z=build(k+1,cls~sv); catch(Unsupported){ continue; }
				// (The same text as for any other number, with this one written in: nothing to tell apart.)
				// (A text with a number that is checked is told apart: the check is not made for this value.)
				auto gz=g.replace("("~vals[k]~").toString()",dString(text(sv)));
				if(squash(gz)==squash(z)&&!g.canFind("slqTypeNumber(")) continue;
				r=format("(%s==Z(%sL)?%s:%s)",vals[k],sv,z,r);
			}
			return r;
		}
		return build(0,null);
	}
	string expr1(Expression e){
		heldAccess(e);
		if(auto l=cast(void*)e in lifted){
			if(l.tree){
				if(kernel is null) unsupported(e,"quantum value outside a per-branch statement");
				// (What a call gave: of the function's result type, see `resultOf`.)
				auto was=corresponding;
				scope(exit) corresponding=was;
				if(cast(CallExp)e) corresponding=true;
				return coerce(treeLocal(l.code,"v"~l.code,l.t,false),l.t,cty(ty(e),e),e);
			}
			if(!l.column) return l.code;
			if(kernel is null) unsupported(e,"quantum value outside a per-branch statement");
			auto t=e.type?cty(ty(e),e):l.t;
			return t.kind==K.sum?coerce(colRead(l.code,l.t),l.t,t,e):colRead(l.code,l.t);
		}
		if(onceable(e)) return onceValue(e);
		if(e.type&&isTypeTy(e.type)&&!cast(Identifier)e) return typeValue(e);
		if(e.type&&cast(BottomTy)unclassical(ty(e))) if(auto r=neverExpr(e)) return r;
		if(neverOperand(e)) return format("slqNever!(%s)(%s)",cty(ty(e),e).cname(),neverExpr(e));
		// A call that is handed what cannot be is never made.
		if(auto ce=cast(CallExp)e) if(!ce.isSquare&&ce.arg&&ce.arg.type&&cast(BottomTy)unclassical(ty(ce.arg))&&e.type&&(never(e)||!isTypeTy(ty(e))&&!isFunTy(ty(e)))){
			auto rt_=cty(ty(e),e);
			auto arg=expr(ce.arg);
			return rt_.never?arg:format("slqNever!(%s)(%s)",rt_.cname(),arg);
		}
		if(auto le=cast(LiteralExp)e){
			auto lt=cty(ty(e),e);
			if(auto v=le.asIntegerConstant()) return literal(BigInt(text(v.get())),lt,e);
			if(auto v=le.asRationalConstant()){
				auto q=v.get();
				auto num=BigInt(text(q[0])),den=BigInt(text(q[1]));
				if(q[3]<0) den*=BigInt(q[2])^^(-q[3]); else num*=BigInt(q[2])^^q[3];
				if(lt.kind==K.rat) return format("Q(%s,%s)",bigLiteral(num),bigLiteral(den));
				if(lt.kind==K.real_) return format("slqFloat(Q(%s,%s))",bigLiteral(num),bigLiteral(den));
				if(lt.kind==K.cplx) return format("slqComplex(X(R(Q(%s,%s))))",bigLiteral(num),bigLiteral(den));
				if(num%den==0) return literal(num/den,lt,e);
			}
			if(auto v=le.asImaginaryRationalConstant()){
				auto q=v.get();
				if(lt.kind==K.cplx) return format("slqImaginary(%s,%s,%s,%s)",bigLiteral(BigInt(text(q[0]))),bigLiteral(BigInt(text(q[1]))),q[2],q[3]);
			}
			unsupported(e,"literal");
		}
		if(auto id=cast(Identifier)e){
			if(!id.meaning&&(id.name=="π"||id.name=="pi")) return "slqPi()";
			// A parameter of a function that is being called, in the type of
			// another of its parameters: what was given for it (see `callArgs`).
			if(given.length&&id.meaning) if(auto b=cast(void*)id.meaning in given) return coerce(b.code,b.t,cty(ty(e),e),e);
			if(!id.meaning){
				// A name that the frontend left as a name, as in a type that it
				// computed (`𝔹^(m+1)`): the variable of that name here.
				if(id.type&&!isTypeTy(id.type)&&!isFunTy(id.type)){
					auto nt=cty(ty(e),e);
					auto key=slotKey(id.name,nt);
					if(key in locals||key in enclosing) return readLocal(id.name,nt,false);
				}
				unsupported(e,"unresolved identifier");
			}
			if(auto fd=cast(FunctionDef)id.meaning){
				// A function as a value: what it captured.
				auto s=shapeOf(e);
				if(!s) unsupported(e,"function that is used outside the function it is defined in");
				return fnValue(fd,s,id.lazyCapture,e);
			}
			if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_){
				auto name=id.meaning.getName;
				if(name !in globalInit) if(auto vd=cast(VarDecl)id.meaning) if(vd.initializer) globalInit[name]=vd.initializer;
				return global(name,cty(ty(e),e),e);
			}
			// A type with one value: nothing was stored for it.
			auto it=cty(ty(e),e);
			if(it.kind==K.tuple&&!it.elems.length&&!it.typeVal) return it.cname()~"()";
			if(it.kind==K.fn&&!carries(shapeList[it.fn])) return it.cname()~"()";
			// (A type as a value: what the variable was given, if it was given a value here; else what the type is.)
			if(it.typeVal&&slotKey(id.meaning.getName,it) !in locals&&slotKey(id.meaning.getName,it) !in enclosing) return typeValue(e);
			// (Types as one parameter, `τ:*[]`: the types that it was given.)
			if(typeLike(ty(e))&&!it.typeVal) for(auto d=id.meaning;d;d=d.splitFrom) for(auto x=env;x;x=x.parent) if(auto p=d in x.types){
				Expression given=*p;
				while(auto ta=cast(TypeAnnotationExp)given) given=ta.e;
				Expression[] parts;
				if(auto ve=cast(VectorExp)given) parts=ve.e;
				else if(auto te=cast(TupleExp)given) parts=te.e;
				else unsupported(e,"types as a value that are not written out");
				string[] codes;
				foreach(part;parts) codes~="SlqType("~typeText(part,e)~")";
				if(it.kind==K.array) return "cast("~it.cname()~")["~codes.join(",")~"]";
				if(it.kind==K.tuple&&it.elems.length==codes.length) return it.cname()~"("~codes.join(",")~")";
				unsupported(e,"types as a value of this layout");
			}
			if(it.kind==K.big||it.kind==K.scalar&&!isQuantum(ty(e))){
				auto s=span(e);
				if(s.known&&s.lo==s.hi) return it.kind==K.big?"Z("~text(s.lo)~"L)":text(s.lo)~"L";
			}
			if(it.kind==K.big&&!branch&&kernel is null) if(auto i=id.meaning.getName in counters) return tiny(*i);
			return readLocal(id.meaning.getName,it,isQuantum(ty(e)));
		}
		if(auto le=cast(LambdaExp)e){
			auto s=shapeOf(e);
			if(!s) unsupported(e,"function without a definition");
			return closureValue(s,e,lentUses.length&&(cast(void*)e in lentUses)!is null);
		}
		if(auto re=cast(ReversedExp)e){
			// The function that undoes a function holds what that one holds,
			// and that one itself if it calls it.
			auto s=shapeOf(re.f);
			if(!s) unsupported(e,"function value whose function is not known where it is used");
			auto rs=reversedShape(s);
			auto rfields=fieldsOf(rs);
			if(!rfields.length) return format("C%s()",rs.id);
			auto n=fieldsOf(s).length;
			auto fwd=freshLocal(fnTy(s));
			auto held=expr(re.f);
			// (What it holds as it is, this one may be used up with: see `findReadOnly`.)
			if(auto id=cast(Identifier)bare(re.f)) if(id.meaning&&id.meaning.getName in holdsThese&&!held.startsWith("slqDup(")) held="slqDup("~held~")";
			line(fwd~" = "~held~";");
			string[] vals;
			foreach(i;0..n) vals~=format("%s.f%s",fwd,i);
			if(rfields.length>n) vals~=fwd;
			return format("C%s(%s)",rs.id,vals.join(","));
		}
		if(auto oe=cast(OpenExp)e){
			// A value of a union type that is used as a value of its member,
			// or an array as a vector of its length: the same value here (see
			// `openWitnesses`). Its witnesses are defined unless they are
			// known by name already.
			auto vt=cty(ty(oe.e),oe.e), to_=cty(ty(e),e);
			if(!oe.witnesses.length||!oe.declares&&!opensArray(oe)) return coerce(expr(oe.e),vt,to_,e);
			if(oe.scalar){
				// (Its witness is the value.)
				auto tmp=freshLocal(vt);
				line(tmp~" = "~expr(oe.e)~";");
				auto w=oe.witnesses[0];
				auto wt=cty(w.vtype,e);
				line(local(w.getName,wt,true)~" = "~coerce(tmp,vt,wt,e)~";");
				return coerce(tmp,vt,to_,e);
			}
			auto value=expr(oe.e);
			// (An array whose length is known by name is still converted as a vector is.)
			if(!oe.declares){
				if(kinded(vt)&&opensArray(oe)){
					auto tmp=freshLocal(vt);
					line(tmp~" = "~value~";");
					asVector(tmp,oe.e,elementType(ty(oe.e)));
					value=tmp;
				}else if(kinded(vt)) value="slqOwnKinds("~value~")";
				return coerce(value,vt,to_,e);
			}
			auto member=openWitnesses(e,oe.witnesses,oe.opened,value,vt,oe.e);
			return coerce(member,vt,to_,e);
		}
		if(auto ta=cast(TypeAnnotationExp)e){
			if(isFunTy(ty(e))) return expr(ta.e); // a function is the same function under another type
			// (A value that has the type already. The simulator does not compute the lengths and widths
			// in it again, which shows if one is a call of a function that prints something: `!𝔹^g()`.)
			if(hasTypeAlready(ta)) return expr(ta.e);
			auto to_=cty(ty(e),e),from=cty(ty(ta.e),ta.e);
			BigInt cv;
			if(to_.kind==K.scalar&&to_.truth&&!(from.kind==K.scalar&&from.bits==1)) return coerce(expr(ta.e),from,to_,e,true);
			if(to_.kind==K.scalar&&from.kind==K.scalar&&constValue(ta.e,cv)) return wrap(to_,intLiteral(low64(cv),to_));
			if(to_.word()&&from.word()){
				if((to_.kind==K.bits||from.kind==K.bits)&&to_.bits!=from.bits) return coerce(expr(ta.e),from,to_,e,true);
				return wrap(to_,expr(ta.e));
			}
			// A qubit that becomes an integer of a width that is computed: the
			// width cannot be negative, nor zero where the qubit is consumed.
			if(to_.kind==K.wide&&isBoolTy(ty(ta.e))&&isQuantum(ty(ta.e))&&isFixedIntTy(shape(ty(e))))
				line(format("slqBitWidth(%s,%s,%s);",widthCode(to_,e),!ta.constLookup,siteCode(e.loc,true)));
			auto given=expr(ta.e);
			if(canBeNegative(ty(ta.e),ty(e))){
				auto range=integerSpan(ta.e);
				if(from.kind!=K.tuple&&from.kind!=K.array){ if(!range.known||range.lo<0) given="slqNat("~given~")"; }
				else{
					auto tmp=format("t%s",tmpCounter++); // (which can be only lent)
					line("auto "~tmp~" = "~given~";");
					naturals(tmp,ty(ta.e),ty(e));
					given=tmp;
				}
			}
			auto code=converted(ta.e,given,ty(e),to_,e);
			// A vector whose length is computed is an array here: the length is checked.
			// (Not for a member of a union, whose length is what the union binds.)
			if(to_.kind==K.array) if(auto vt=cast(VectorTy)unclassical(ty(e))){
				auto saved=wholeSize;
				scope(exit) wholeSize=saved;
				// (The type as it was written has the call, where the frontend has found out what it gives.)
				if(auto wt=cast(VectorTy)unclassical(ta.t)) if(any(wt.num,x=>cast(CallExp)x!is null)) wholeSize=wt.num;
				auto n=sizeCode(vt.num);
				wholeSize=saved;
				code=format("slqCheckVector(%s,%s)",code,n);
			}
			return code;
		}
		if(auto x=cast(AddExp)e) return binop(e,"slqAdd",x.e1,x.e2);
		if(auto x=cast(SubExp)e) return binop(e,"slqSub",x.e1,x.e2);
		if(auto x=cast(MulExp)e) return binop(e,"slqMul",x.e1,x.e2);
		if(auto x=cast(DivExp)e) return binop(e,"slqDiv",x.e1,x.e2);
		if(auto x=cast(IDivExp)e) return divmod(e,"slqFdiv",x.e1,x.e2);
		if(auto x=cast(ModExp)e) return divmod(e,"slqFmod",x.e1,x.e2);
		if(auto x=cast(PowExp)e) return power(e,x.e1,x.e2);
		if(auto x=cast(BitAndExp)e) return binop(e,"slqAnd",x.e1,x.e2);
		if(auto x=cast(BitOrExp)e) return binop(e,"slqOr",x.e1,x.e2);
		if(auto x=cast(BitXorExp)e) return binop(e,"slqXor",x.e1,x.e2);
		if(auto x=cast(UMinusExp)e){
			auto t=cty(ty(e),e);
			if(t.kind==K.scalar) return wrap(t,"slqSub(0L,"~exprAs(x.e,t)~")");
			if(t.kind==K.wide) return norm(t,"slqNeg("~exprAs(x.e,CTy(K.big,0,true))~")",e);
			return "slqNeg("~exprAs(x.e,t)~")";
		}
		if(auto x=cast(UNotExp)e) return "(cast(long)!("~expr(x.e)~"))";
		if(auto x=cast(XorExp)e) return binop(e,"slqXor",x.e1,x.e2);
		if(auto x=cast(UPlusExp)e) return exprAs(x.e,cty(ty(e),e));
		if(auto x=cast(UBitNotExp)e){
			// Every bit the other way: of a word in its width, of an integer `-x-1`.
			auto t=cty(ty(e),e);
			// (Of a `!𝔹` it is an integer to the frontend, and the other bit to the simulator.)
			if(isBoolTy(unclassical(ty(x.e)))) return coerce("(cast(long)!("~expr(x.e)~"))",CTy.bit(),t,e);
			if(t.kind==K.scalar) return wrap(t,"(~("~exprAs(x.e,t)~"))");
			if(t.kind==K.wide) return norm(t,"slqBitNot("~exprAs(x.e,CTy(K.big,0,true))~")",e);
			if(t.kind==K.big) return "slqBitNot("~exprAs(x.e,t)~")";
			if(t.kind==K.rat||t.kind==K.real_||t.kind==K.cplx){
				// (The simulator refuses it when it gets there.)
				line("cast(void)("~expr(x.e)~");");
				line(format("slqFail\x02(%s,%s);",dString(text("`~` for type ",ty(x.e)," is not yet supported")),site(e.loc)));
				return freshLocal(t);
			}
			unsupported(e,"bitwise not on this type");
		}
		if(auto fe=cast(ForgetExp)e){
			// `forget` where a value is asked for: it is done, and gives `()`.
			stmt(fe);
			return cty(ty(e),e).cname()~"()";
		}
		if(auto x=cast(LtExp)e) return cmp("<",x.e1,x.e2,e);
		if(auto x=cast(LeExp)e) return cmp("<=",x.e1,x.e2,e);
		if(auto x=cast(GtExp)e) return cmp(">",x.e1,x.e2,e);
		if(auto x=cast(GeExp)e) return cmp(">=",x.e1,x.e2,e);
		if(auto x=cast(EqExp)e) return equality("==",x.e1,x.e2);
		if(auto x=cast(NeqExp)e) return "(cast(long)!"~equality("==",x.e1,x.e2)~")";
		if(auto x=cast(NSubExp)e){
			// Whether the result is negative is a question about the values, not their low bits.
			// (And about all 64 bits of a `uint[64]`, the top one included.)
			auto ta=cty(ty(x.e1),x.e1), tb=cty(ty(x.e2),x.e2);
			if(ta.word()&&tb.word()) return binop(e,u64(ta)||u64(tb)?"slqNSubU":"slqNSub",x.e1,x.e2);
			auto z=CTy(K.big,0,true);
			if(span(e).known&&integerSpan(x.e1).known&&integerSpan(x.e2).known){
				string a,b; both(a,b,wordOfOperand(x.e1),wordOfOperand(x.e2));
				return coerce(tiny(format("slqNSub(%s,%s)",a,b)),z,cty(ty(e),e),e);
			}
			string a,b; both(a,b,exprAs(x.e1,z),exprAs(x.e2,z));
			return coerce(format("slqNSub(%s,%s)",a,b),z,cty(ty(e),e),e);
		}
		if(auto ve=cast(VectorExp)e){
			// The simulator converts the elements that have another type than the array's.
			auto et=elementOf(ty(e));
			bool differs=false;
			if(et) foreach(x;ve.e) if(ty(x)&&ty(x)!=et) differs=true;
			return aggregate(e,ve.e,differs);
		}
		// Both operands are evaluated, as in the interpreter: no short circuit.
		if(auto x=cast(AndExp)e){ string a,b; both(a,b,expr(x.e1),expr(x.e2)); return format("(cast(long)((%s)&(%s)))",a,b); }
		if(auto x=cast(OrExp)e){ string a,b; both(a,b,expr(x.e1),expr(x.e2)); return format("(cast(long)((%s)|(%s)))",a,b); }
		// `&&` and `||` stop at a classical left operand that decides the
		// result, as in the interpreter; after a quantum one both are evaluated.
		if(cast(AndThenExp)e||cast(OrElseExp)e){
			auto x=cast(ABinaryExp)e;
			bool and=cast(AndThenExp)e!is null;
			if(isQuantum(ty(x.e1))){ string a,b; both(a,b,truth(expr(x.e1),x.e1),truth(expr(x.e2),x.e2)); return format("(cast(long)((%s)!=0)%scast(long)((%s)!=0))",a,and?"&":"|",b); }
			auto tmp=freshLocal(CTy.bit());
			line(tmp~" = ("~truth(expr(x.e1),x.e1)~")!=0;");
			line("if ("~(and?"":"!")~tmp~") {"); indent++;
			// (The right operand is not always computed: that it cannot end does not say that what follows is not reached.)
			immutable before=failed;
			line(tmp~" = ("~truth(expr(x.e2),x.e2)~")!=0;"); indent--;
			failed=before;
			line("}");
			return tmp;
		}
		if(auto x=cast(CatExp)e){
			auto t=cty(ty(e),e),ta=cty(ty(x.e1),x.e1),tb=cty(ty(x.e2),x.e2);
			if(t.kind==K.array){ string a,b; both(a,b,exprAs(x.e1,t),exprAs(x.e2,t)); return "("~a~"~"~b~")"; }
			string a,b; both(a,b,expr(x.e1),expr(x.e2));
			return concat(a,ta,b,tb,t,e);
		}
		if(auto se=cast(SliceExp)e){
			auto t=cty(ty(e),e),tb=cty(ty(se.e),se.e);
			if(branch&&kernel!is null&&isQuantum(ty(se.e))&&!(se.constLookup||se.implicitDup)){
				// Components that are used up are taken out of the value,
				// as one component is (see below): zeros stay behind.
				auto z=CTy(K.big,0,true);
				// Out of what is at a place, laid out as `bt`.
				string from(string base,CTy bt){
					immutable uniform=bt.kind==K.tuple&&bt.elems.length&&bt.elems.all!(x=>x.key()==bt.elems[0].key());
					if(bt.kind==K.array||uniform){
						auto arr=CTy(K.array);
						arr.elems=[bt.elems[0]];
						auto v=format("t%sv",tmpCounter++), tmp=freshLocal(arr);
						string l,r; both(l,r,exprAs(se.l,z),exprAs(se.r,z));
						line(format("auto %s = slqSlice(%s,%s,%s);",v,bt.kind==K.array?base:format("(&%s.f0)[0..%s]",base,bt.elems.length),l,r));
						line(format("%s = slqDup(%s); slqZeroOut(%s);",tmp,v,v));
						return coerce(tmp,arr,t,e);
					}
					BigInt lc, rc;
					if(bt.kind==K.tuple&&constValue(se.l,lc)&&constValue(se.r,rc)&&lc>=0&&lc<=rc&&rc<=bt.elems.length){
						// Components side by side, each laid out in its own way.
						auto pt=CTy(K.tuple);
						pt.elems=bt.elems[cast(size_t)lc.toLong()..cast(size_t)rc.toLong()].dup;
						declareStruct(pt);
						auto tmp=freshLocal(pt);
						foreach(j;0..pt.elems.length){ immutable k=cast(size_t)lc.toLong()+j; line(format("%s.f%s = slqDup(%s.f%s); slqZeroOut(%s.f%s);",tmp,j,base,k,base,k)); }
						return coerce(tmp,pt,t,e);
					}
					if(!bt.word()) unsupported(e,"slice of a quantum value that is taken out");
					string l,r; both(l,r,exprAs(se.l,z),exprAs(se.r,z));
					auto arr=CTy(K.array);
					arr.elems=[CTy.bit()];
					immutable known=t.kind==K.bits;
					auto tmp=freshLocal(known?t:arr);
					line(format("%s = %s(%s,%s,%s,%s);",tmp,known?"slqBitsOf":"slqBitsSlice",base,l,r,bt.bits));
					line(format("%s = %s;",base,wrap(bt,format("slqSetBits(%s,%s,%s,0L,%s)",base,l,r,bt.bits))));
					return known?tmp:coerce(tmp,arr,t,e);
				}
				string at(string pl){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					return "(*"~p~")";
				}
				// (Bits in one word, which is a variable: that is no place.)
				auto bid=cast(Identifier)se.e;
				if(bid&&bid.meaning&&isColumn(se.e)&&tb.word()){ auto base=local(bid.meaning.getName,tb,false,true); writes(se.e); return from(base,tb); }
				if(tb.kind==K.array||tb.kind==K.tuple||tb.word()) if(auto pl=place(se.e)) return from(at(pl),tb);
				// (One of several places, laid out differently: as the type that the expression has.)
				auto taken=freshLocal(t);
				eachPlace(se.e,(string pl,CTy bt){ auto v=from(at(pl),bt); line(format("%s = %s;",taken,v)); });
				return taken;
			}
			if(tb.kind==K.array){
				string a,l,r; each(a,l,r,expr(se.e),exprAs(se.l,CTy(K.big,0,true)),exprAs(se.r,CTy(K.big,0,true)));
				return coerce(format("slqSlice(%s,%s,%s)",a,l,r),tb,t,e);
			}
			BigInt lc, rc;
			immutable lk=constValue(se.l,lc), rk=constValue(se.r,rc);
			if(t.kind==K.bits&&tb.kind==K.bits&&lk&&lc>=0&&lc+t.bits<=tb.bits&&(!rk||rc==lc+t.bits)&&lc<64)
				return wrap(t,format("cast(long)(cast(ulong)(%s)>>%s)",expr(se.e),lc));
			if(tb.kind==K.tuple&&lk&&rk&&lc>=0&&lc<=rc&&rc<=tb.elems.length){
				// Components that are side by side, as they are.
				auto src=freshLocal(tb);
				line(src~" = "~expr(se.e)~";");
				auto pt=CTy(K.tuple);
				pt.elems=tb.elems[cast(size_t)lc.toLong()..cast(size_t)rc.toLong()].dup;
				declareStruct(pt);
				string[] fields;
				foreach(k;cast(size_t)lc.toLong()..cast(size_t)rc.toLong()) fields~=format("%s.f%s",src,k);
				return coerce(pt.cname()~"("~fields.join(",")~")",pt,t,e);
			}
			// Otherwise as an array: bits, or components of one type.
			auto arr=CTy(K.array);
			if(tb.kind==K.bits){
				// (Which is a word again in most uses: see `coerce`.)
				arr.elems=[CTy.bit()];
				auto base=expr(se.e);
				string l,r; both(l,r,exprAs(se.l,CTy(K.big,0,true)),exprAs(se.r,CTy(K.big,0,true)));
				return coerce(format("slqBitsSlice(%s,%s,%s,%s)",base,l,r,tb.bits),arr,t,e);
			}
			if(tb.kind==K.tuple&&tb.elems.length&&tb.elems.all!(x=>x.key()==tb.elems[0].key())) arr.elems=[tb.elems[0]];
			// (Components of several types: each as the type of the components of the result.)
			else if(tb.kind==K.tuple&&t.kind==K.array) arr.elems=[t.elems[0]];
			else if(tb.kind==K.tuple&&t.kind==K.tuple&&t.elems.length&&t.elems.all!(x=>x.key()==t.elems[0].key())) arr.elems=[t.elems[0]];
			else if(tb.kind==K.tuple&&t.kind==K.bits) arr.elems=[CTy.bit()];
			else if(tb.kind==K.tuple&&t.kind==K.tuple&&!t.elems.length) arr.elems=[tb.elems.length?tb.elems[0]:CTy(K.big,0,true)];
			else unsupported(e,"slice");
			auto whole=coerce(expr(se.e),tb,arr,e);
			string l,r; both(l,r,exprAs(se.l,CTy(K.big,0,true)),exprAs(se.r,CTy(K.big,0,true)));
			return coerce(format("slqSlice(%s,%s,%s)",whole,l,r),arr,t,e);
		}
		if(auto ie=cast(IndexExp)e){
			auto tb=cty(ty(ie.e),ie.e);
			if(branch&&kernel!is null&&!keptReads&&isQuantum(ty(ie.e))&&!(ie.constLookup||ie.implicitDup)&&(tb.kind==K.array||tb.kind==K.tuple)){
				// A component that is used up is taken out of the value, not
				// copied: what stays behind must not tell rows apart while a
				// gate acts on what was taken.
				if(auto pl=place(ie)){
					BigInt k;
					auto et=tb.kind==K.array||!constValue(ie.a,k)?tb.elems[0]:tb.elems[cast(size_t)k.toLong()];
					auto p=format("t%sp",tmpCounter++), tmp=freshLocal(et);
					line(format("auto %s = &%s;",p,pl));
					line(format("%s = slqDup(*%s); slqZeroOut(*%s);",tmp,p,p));
					return tmp;
				}
				// (One of several components that are laid out differently: as the type that the expression has.)
				auto rt_=cty(ty(e),e);
				auto tmp=freshLocal(rt_);
				eachPlace(ie,(string pl,CTy et){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					line(format("%s = %s; slqZeroOut(*%s);",tmp,coerce(format("slqDup(*%s)",p),et,rt_,e),p));
				},(string word,CTy wt,Expression index){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,word));
					auto i=indexCode(index);
					line(format("%s = %s;",tmp,coerce(format("slqBit(*%s,%s,%s)",p,i,wt.bits),CTy.bit(),rt_,e)));
					line(format("*%s = %s;",p,withBit("*"~p,wt,index,i,"0L")));
				});
				return tmp;
			}
			if(tb.kind==K.array){ string a,i; both(a,i,expr(ie.e),indexCode(ie.a)); return format("slqAt%s(%s,%s)",isQuantum(ty(ie.a))?"Any":"",a,i); }
			if(tb.kind==K.tuple){
				BigInt k;
				if(constValue(ie.a,k)&&k>=0&&k<tb.elems.length) return "("~expr(ie.e)~").f"~text(k);
				// A vector that is a struct has its components side by side.
				if(tb.elems.length&&tb.elems.all!(x=>x.key()==tb.elems[0].key())){
					auto tmp=freshLocal(tb);
					line(tmp~" = "~expr(ie.e)~";");
					return format("slqAt((&%s.f0)[0..%s],%s)",tmp,tb.elems.length,expr(ie.a));
				}
				if(!tb.elems.length&&!tb.never&&!tb.typeVal){
					// No component: whatever the index is, it is out of bounds. (The simulator
					// has a message of its own for a quantum index that only looks a component up.)
					immutable looked=isQuantum(ty(ie.a))&&(ie.constLookup||ie.implicitDup);
					line("cast(void)("~expr(ie.a)~");");
					line(format("slqFail(\"%sindex out of bounds\");",looked?"array ":""));
					return freshLocal(cty(ty(e),e));
				}
				if(tb.elems.length&&(!branch||kernel !is null||!isQuantum(ty(e)))){
					// Components of several types: each as the type that the expression has.
					auto rt_=cty(ty(e),e);
					auto tmp=freshLocal(tb),res=freshLocal(rt_),i=format("t%s",tmpCounter++);
					locals[i]="long "~i~";";
					line(tmp~" = "~expr(ie.e)~";");
					line(format("%s = (%s).toLong();",i,exprAs(ie.a,CTy(K.big,0,true))));
					line(format("switch (%s) {",i)); indent++;
					// (What a conversion needs before it gives its value belongs to its case.)
					foreach(j,et;tb.elems){
						line(format("case %s: {",j)); indent++;
						auto cv=coerce(format("%s.f%s",tmp,j),et,rt_,e);
						line(format("%s = %s; break;",res,cv));
						indent--; line("}");
					}
					line("default: slqFail(\"index out of bounds\");");
					indent--; line("}");
					return res;
				}
				unsupported(e,"tuple index that is not a constant in range");
			}
			if(tb.kind==K.wide){
				if(branch&&kernel!is null&&!keptReads&&isQuantum(ty(ie.e))&&!(ie.constLookup||ie.implicitDup)){
					// (Moved out, as from a vector of bits below.)
					auto bid=cast(Identifier)ie.e;
					auto index=freshLocal(CTy(K.big,0,true)), tmp=freshLocal(CTy.bit());
					if(!bid||!bid.meaning||!isColumn(ie.e)){
						// The integer is a component itself: the bit is taken out where it lies.
						auto pl=cast(IndexExp)ie.e?place(ie.e):null;
						if(!pl) unsupported(e,"component of a quantum integer that is not a variable");
						auto p=format("t%sp",tmpCounter++);
						line(format("auto %s = &%s;",p,pl));
						line(format("%s = %s;",index,exprAs(ie.a,CTy(K.big,0,true))));
						line(format("%s = slqBitZ(*%s,%s,%s);",tmp,p,index,widthCode(tb,e)));
						line(format("*%s = slqSetBitZ(*%s,%s,0,%s,%s);",p,p,index,widthCode(tb,e),tb.signed));
						return tmp;
					}
					auto name=bid.meaning.getName;
					line(format("%s = %s;",index,exprAs(ie.a,CTy(K.big,0,true))));
					line(format("%s = slqBitZ(%s,%s,%s);",tmp,readLocal(name,tb,true),index,widthCode(tb,e)));
					writeLocal(name,tb,true,format("slqSetBitZ(%s,%s,0,%s,%s)",readLocal(name,tb,true),index,widthCode(tb,e),tb.signed));
					return tmp;
				}
				string a,i; both(a,i,expr(ie.e),expr(ie.a));
				return format("slqBitZ(%s,%s,%s)",a,i,widthCode(tb,e));
			}
			if(!tb.word()) unsupported(e,"index into this type");
			if(branch&&kernel!is null&&!keptReads&&isQuantum(ty(ie.e))&&!(ie.constLookup||ie.implicitDup)){
				// The bit is moved out of the vector, not copied: rows must not
				// stay distinguishable by a stale copy while a gate acts on it.
				string base;
				if(cast(IndexExp)ie.e){
					// (A vector that is a component itself: where it lies.)
					auto pl=place(ie.e);
					if(!pl) unsupported(e,"bit that is taken out of a component at an index that is computed");
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					base="(*"~p~")";
				}else{ base=expr(ie.e); writes(ie.e); }
				auto index=indexCode(ie.a);
				auto tmp=freshLocal(CTy.bit());
				line(format("%s = %s;",tmp,bitCode(base,ie.a,index,tb.bits)));
				line(format("%s = %s;",base,withBit(base,tb,ie.a,index,"0")));
				return tmp;
			}
			string a,i; both(a,i,expr(ie.e),indexCode(ie.a));
			return bitCode(a,ie.a,i,tb.bits);
		}
		if(auto te=cast(TupleExp)e) return aggregate(e,te.e);
		if(auto ie=cast(IteExp)e){
			auto t=cty(ty(e),e);
			auto tmp=freshLocal(t);
			line("if ("~truth(expr(ie.cond),ie.cond)~") {"); indent++;
			// (A block that cannot end, as one with `t[5]` for a `t` of two
			// components, does not make what follows the value unreachable,
			// unless neither block can end.)
			immutable before=failed;
			auto held=turns();
			line(tmp~" = "~blockValue(ie.then,t)~";"); closeScope(ie.then.blscope_); indent--;
			immutable thenFailed=failed;
			nextTurn(held);
			failed=before;
			line("} else {"); indent++;
			line(tmp~" = "~blockValue(ie.othw,t)~";"); closeScope(ie.othw.blscope_); indent--;
			line("}");
			endTurns(held);
			failed=before||(thenFailed&&failed);
			return tmp;
		}
		if(auto le=cast(LetExp)e){
			// `let x := v in x` is `v`: the variable is never there. (The
			// frontend does not show it either: the components of such an
			// expression are `v` and what else the block does, which is to
			// forget.)
			if(auto fwd=le.isForward(true)){
				if(le.s.s.length==1) return expr(fwd);
				auto ft=cty(ty(fwd),fwd);
				auto tmp=freshLocal(ft);
				line(tmp~" = "~expr(fwd)~";");
				foreach(s;le.s.s[1..$]) stmt(s);
				return tmp;
			}
			letDepth++;
			scope(exit) letDepth--;
			foreach(s;le.s.s) stmt(s);
			auto lt=cty(ty(e),e);
			hoistOnce(le.e); // (what is classical of a variable with qubits is not there before the block)
			auto r=pairs(lt)?exprAs(le.e,lt):expr(le.e); // (its witness can be a variable of the block)
			if(le.s.blscope_) closeScope(le.s.blscope_);
			return r;
		}
		if(auto ae=cast(AssertExp)e){
			// An assertion as a value: `()` if it holds; one that the types
			// know to fail has the type ⊥. (Where the value is asked for, not
			// before: `true || assert(false)` is true.)
			if(cast(void*)ae in performed) return cty(ty(e),e).cname()~"()";
			return format("slqAssertAs!(%s)(%s,%s)",cty(ty(e),e).cname(),truth(expr(ae.e),ae.e),siteCode(ae.loc,ty(ae.e)&&ty(ae.e).isClassical()));
		}
		if(auto fe=cast(FieldExp)e){
			if(fe.f.name!="length") unsupported(e,"field access");
			// How many types a parameter was given (`τ.length` for a `τ:*[]`).
			if(fe.e.type&&typeLike(fe.e.type)){
				auto given=rt(fe.e);
				while(auto ta=cast(TypeAnnotationExp)given) given=ta.e;
				if(auto ve=cast(VectorExp)given) return format("Z(%sL)",ve.e.length);
				if(auto te=cast(TupleExp)given) return format("Z(%sL)",te.e.length);
				unsupported(e,"number of types that is not known here");
			}
			auto ft=cty(ty(fe.e),fe.e);
			// The length of an array that is opened as a vector is the
			// witness: nothing of the array is converted to read it.
			if(auto oe=cast(OpenExp)fe.e) if(opensArray(oe)&&cty(ty(oe.e),oe.e).kind==K.array){
				auto len=tiny("cast(long)("~expr(oe.e)~").length");
				if(!oe.declares) return len;
				auto z=CTy(K.big,0,true);
				auto tmp=freshLocal(z);
				line(tmp~" = "~len~";");
				line(local(oe.witnesses[0].getName,z,true)~" = "~tmp~";");
				return tmp;
			}
			if(ft.kind==K.array) return tiny("cast(long)("~expr(fe.e)~").length");
			// A tuple or a vector of bits has as many components as its
			// type says, once the value is there (which can fail).
			if(ft.kind!=K.tuple&&ft.kind!=K.bits) unsupported(e,"field access");
			return format("slqCount(%s,%sL)",expr(fe.e),ft.kind==K.tuple?ft.elems.length:ft.bits);
		}
		if(auto vfe=cast(VectorForExp)e) return comprehension(vfe);
		if(auto ce=cast(CallExp)e){
			if(auto d=dispatch(ce)) return expr(d);
			return call(ce);
		}
		if(auto nc=cast(NoCallExp)e){
			if(branch&&isQuantum(ty(e))) unsupported(e,"call of a function that is not there, for a quantum value");
			line("cast(void)("~expr(nc.f)~");");
			return format("slqNoFunction!(%s)()",cty(ty(e),e).cname());
		}
		// What is computed once for what follows it (see `dispatch`).
		if(auto ho=cast(HoldExp)e){
			auto ht=cty(ty(ho.held),ho.held);
			auto tmp=freshLocal(ht);
			line(tmp~" = "~expr(ho.held)~";");
			heldCode[cast(void*)ho]=tmp;
			return expr(ho.body);
		}
		if(auto he=cast(HeldExp)e){
			if(heldFunction(e)) return expr(he.owner.held);
			auto code=cast(void*)he.owner in heldCode;
			if(!code) unsupported(e,"value that was not computed where it is used");
			return *code;
		}
		// One of several functions, as one of them: what that one holds.
		if(auto ae=cast(AltExp)e){
			auto st=cty(ty(ae.f),ae.f);
			auto sh=st.kind==K.fn?shapeList[st.fn]:null;
			if(!sh||ae.k>=sh.alts.length) unsupported(e,"function that is not one of several here");
			if(carriesNothing(sh.alts[ae.k])) return format("C%s()",sh.alts[ae.k].id);
			return altOf(sh,expr(ae.f),ae.k);
		}
		if(auto te=cast(TagExp)e) return format("(cast(long)((%s).tag==%s))",kernel is null&&heldFunction(te.f)?treeOf(te.f):expr(te.f),te.k);
		unsupported(e,"expression");
		assert(0);
	}
	// Value of a branch of a conditional expression: statements, then a result
	// that the simulator converts to the type of the conditional.
	string blockValue(CompoundExp c,CTy to){
		enforce(c&&c.s.length,"empty branch in conditional expression");
		foreach(s;c.s[0..$-1]) stmt(s);
		return lentPart(exprAs(c.s[$-1],to,true),to,c.s[$-1]);
	}
	// The loop of a comprehension over a range, with or without a step, as
	// the loop of `for`: its counter; the loop is open after it.
	// The head of a loop over a range, up to its `{`: for a statement and for
	// comprehensions. The counter in D is a word. Where the first number is
	// not small, it counts from there; with a step it does the same if any of
	// the three is not small, and then it counts the rounds.
	static struct Rounds{
		string counter; // in D
		string number;  // the code for the number that the program sees
		string after;   // what comes behind the loop, or null
		string goesOn, next; // the condition of the loop and what is done after a round
	}
	Rounds rangeLoop(ForExp fe,scope string delegate(Expression) code,scope void delegate() entry=null){
		auto r=fe.aggr.isRange();
		string fresh(){ auto v=format("t%s",tmpCounter++); locals[v]="long "~v~";"; return v; }
		// (The span of a bound that is known to be small says so where the code does not.)
		string known(Expression bound,string code){ auto w=wordIn(code); return w?w:integerSpan(bound).known?"("~code~").tinyVal":null; }
		auto z=CTy(K.big,0,true);
		immutable off=r.rightExclusive?1:0;
		auto lo=code(r.left);
		auto i=fresh(), n=fresh();
		auto c=Rounds(i);
		if(r.step){
			auto from=freshLocal(z), scale=freshLocal(z), by=fresh();
			line(format("%s = %s;",from,lo));
			auto step=code(r.step);
			line(format("%s = %s;",scale,step));
			auto hi=code(r.right);
			line(format("slqRange(%s,%s,%s,%s,%s,%s,%s,%s);",i,n,by,from,scale,hi,r.leftExclusive,r.rightExclusive));
			if(entry) entry();
			c.goesOn=format("(%s>=0 ? %s+%s<=%s : %s-%s>=%s)",by,i,off,n,i,off,n);
			c.next=format("%s+=%s",i,by);
			line(format("for (; %s; %s) {",c.goesOn[1..$-1],c.next));
			c.number=format("slqNumber(%s,%s,%s)",i,from,scale);
		}else{
			auto first=known(r.left,lo);
			string from=null;
			if(first) line(format("%s = %s%s;",i,first,r.leftExclusive?"+1":""));
			else{
				from=freshLocal(z);
				line(format("%s = %s; %s = slqStart(%s)%s;",from,lo,i,from,r.leftExclusive?"+1":""));
			}
			auto hi=code(r.right);
			auto last=from?null:known(r.right,hi);
			if(last) line(format("%s = %s;",n,last));
			else{
				// (Never more rounds than `spanOfCounter` says.)
				auto end=fresh();
				line(format("%s = slqEnd(%s%s); %s = slqRounds(%s,%s);",end,hi,from?","~from:"",n,i,end));
				c.after=format("slqRoundsEnd(%s,%s);",end,n);
			}
			if(entry) entry();
			c.goesOn=format("%s %s %s",i,r.rightExclusive?"<":"<=",n);
			c.next=i~"++";
			line(format("for (; %s; %s) {",c.goesOn,c.next));
			c.number=from?format("slqFrom(%s,%s)",from,i):spanOfCounter(fe).known?tiny(i):"Z("~i~")";
		}
		indent++;
		return c;
	}
	// The rounds of a comprehension: the element is a function of the number.
	Rounds rounds(VectorForExp vfe,Inst inst){
		auto z=CTy(K.big,0,true);
		auto c=rangeLoop(vfe.fe,(Expression x)=>exprAs(x,z));
		statedOf=inst; statedArguments=null;
		statedCounters=[cast(int)parameterIndex(inst,vfe.fd.params[0]): vfe.fe];
		return c;
	}
	// A comprehension whose element applies gates and gives quantum values
	// (`[H(0) for i in 0..n]`, `[H(x) for x in xs]`): the element is called
	// once per component, and what holds each result is a component of what
	// holds the array. Components of a quantum value that the comprehension
	// runs over are handed to the element as what holds them.
	string elementContext(Inst inst,VectorForExp vfe){
		auto ft=fnTy(inst.shape);
		if(branch&&kernel is null&&holdsQuantum(inst.shape)){
			auto held=tempTree(ft);
			kernelBlock((){
				auto v=treeLocal(held,"v"~held,ft,true);
				line(v~" = "~closureValue(inst.shape,vfe)~";");
			});
			return held;
		}
		auto ctx=freshLocal(ft);
		line(ctx~" = "~closureValue(inst.shape,vfe,true)~";");
		return ctx;
	}
	void bcomprehension(VectorForExp vfe,void* key){
		auto fd=vfe.fd;
		if(!fd||!fd.ftype||fd.params.length!=1) unsupported(vfe,"comprehension");
		auto r=vfe.fe.aggr.isRange();
		auto cnt=vfe.fe.aggr.isContainer();
		if(r) cnt.e=null;
		if(!cnt&&(!r||!r.left||!r.right)) unsupported(vfe,"comprehension that is not over a range or a value");
		if(kernel!is null) unsupported(vfe,"comprehension that works on a superposition inside a per-row statement");
		if(mask!="null") unsupported(vfe,"comprehension of quantum values under a quantum condition whose blocks run in place");
		auto inst=instanceOf(fd);
		request(inst);
		auto el=retCTy(inst,vfe);
		auto arrT=CTy(K.array,0,false,[el]);
		auto z=CTy(K.big,0,true);
		bool skip;
		auto pt=paramCTy(inst,fd.params[0],vfe,skip);
		immutable pq=!skip&&isQuantum(rtIn(inst.env,fd.params[0].vtype))&&(pt.kind!=K.fn||fnQ(pt));
		// What the comprehension runs over, before anything is made.
		string src=null, srcTree=null;
		CTy ct;
		bool copies=false;
		if(cnt){
			ct=cty(ty(cnt.e),cnt.e);
			lift(cnt.e);
			if(pq){
				// A quantum value: an array, as what holds it.
				auto want=CTy(K.array,0,false,[passed(pt)]);
				auto ce2=cast(void*)cnt.e in lifted?cnt.e:bare(cnt.e);
				auto l=cast(void*)ce2 in lifted;
				auto cid=cast(Identifier)ce2;
				if(l&&l.tree&&qrep(l.t)==qrep(want)) srcTree=l.code;
				else if(!l&&isTree(ce2)&&qrep(cty(ty(ce2),ce2))==qrep(want)){
					srcTree=treeOf(ce2);
					copies=cid.constLookup||cid.implicitDup;
				}else{
					materialiseAs(cnt.e,want);
					srcTree=lifted[cast(void*)cnt.e].code;
				}
			}else{
				if(ct.kind!=K.array&&ct.kind!=K.tuple&&ct.kind!=K.bits) unsupported(vfe,"comprehension over this value");
				hoistOnce(cnt.e);
				if(mentionsQuantum(cnt.e)&&cast(void*)cnt.e !in lifted) fromOneRow(cnt.e,ct);
				src=freshLocal(ct);
				line(src~" = "~expr(cnt.e)~";");
			}
		}
		// What the element uses from around it is taken once, and lent to every call.
		string[] cargs;
		string held=null;
		if(hasCtx(inst)){
			cargs~=elementContext(inst,vfe);
			if(holdsQuantum(inst.shape)) held=cargs[0];
		}
		immutable gives=isQuantum(codOf(inst))&&(!isFunTy(codOf(inst))||fnQ(el));
		auto tmp=gives?tempTree(arrT):freshLocal(arrT);
		auto rep=gives?qrep(el):null;
		if(gives) line(format("qDrop(%s); %s = qArray!(%s)(0);",tmp,tmp,rep));
		else line(tmp~" = null;");
		// (A column that the element was handed and gives back is the result's from there on.)
		void one(string[] args,string handed,string copy){
			auto call=framed(inst,called(inst,args,vfe.loc),vfe);
			if(!gives){ line(format("%s ~= %s;%s",tmp,call,copy.length?format(" qRelease(%s);",copy):"")); return; }
			// (A column that the element was handed and gives back is the
			// result's from there on; a copy that it does not give back goes.)
			string after;
			if(handed.length) after=format(" if(r is %s) %s = null;",handed,handed);
			if(copy.length) after=format(" if(r !is %s) qRelease(%s);",copy,copy);
			if(columnar(el)) line(format("{ auto r = %s;%s %s ~= %s; }",call,after,tmp,el.kind==K.wide?rep~"(r)":"r"));
			else{
				if(handed.length) after=format(" if(qHolds(r,%s)) %s = null;",handed,handed);
				if(copy.length) after=format(" if(!qHolds(r,%s)) qRelease(%s);",copy,copy);
				line(after.length?format("{ auto r = %s;%s %s ~= r; }",call,after,tmp):format("%s ~= %s;",tmp,call));
			}
		}
		if(cnt&&pq){
			auto k=format("t%s",tmpCounter++);
			line(format("foreach (%s; 0..%s.length) {",k,srcTree)); indent++;
			auto item=format("%s[%s]",srcTree,k);
			if(copies&&columnar(pt)){
				auto c=format("t%sc",tmpCounter++);
				line(format("auto %s = %s;",c,colOf(format("qDupAll(%s)",item),pt)));
				one(cargs~[c],null,c);
			}else if(copies) one(cargs~[format("qDupAll(%s)",item)],null,null);
			else if(columnar(pt)) one(cargs~[colOf(item,pt)],colOf(item,pt),null);
			else one(cargs~["qTake("~item~")"],null,null);
			indent--; line("}");
		}else if(cnt){
			auto elemTy=(cast(FunTy)fd.ftype).dom;
			auto itemTypes=ty(cnt.e).isTupleTy();
			void item(string code,CTy it,Expression xt){ one(skip?cargs:cargs~[coerce(code,it,pt,vfe,xt&&xt!=elemTy)],null,null); }
			if(ct.kind==K.array){
				auto k=format("t%s",tmpCounter++);
				line(format("foreach (%s; 0..%s.length) {",k,src)); indent++;
				item(format("%s[%s]",src,k),ct.elems[0],elementType(ty(cnt.e)));
				indent--; line("}");
			}else if(ct.kind==K.bits) foreach(k;0..ct.bits) item(format("slqBit(%s,%s,%s)",src,k,ct.bits),CTy.bit(),itemTypes?itemTypes[k]:elementType(ty(cnt.e)));
			else foreach(k,et;ct.elems) item(format("%s.f%s",src,k),et,itemTypes?itemTypes[k]:elementType(ty(cnt.e)));
		}else{
			auto c=rounds(vfe,inst);
			one(skip?cargs:cargs~[coerce(c.number,z,pt,vfe,true)],null,null);
			indent--; line("}");
			if(c.after) line(c.after);
		}
		if(held){ line("qDrop("~held~");"); rebound(held); }
		if(gives) rebound(tmp);
		if(cnt) flags(cnt.e);
		if(gives) lifted[key]=Lifted(tmp,false,arrT,true);
		else{ auto t=cty(ty(vfe),vfe); lifted[key]=Lifted(coerce(tmp,arrT,t,vfe),false,t); }
	}
	// `[f(i) for i in a..b]`: the element is a function that the frontend made.
	// Functions among the values that a comprehension goes through (`[f(1)
	// for f in fs]`): its element is a function whose parameter holds each of
	// them in turn, so one of those that the value holds.
	void bindElement(VectorForExp vfe,Inst inst){
		if(!vfe.fe||!vfe.fd||vfe.fd.params.length!=1) return;
		auto cnt=vfe.fe.aggr.isContainer();
		if(!cnt||!cnt.e) return;
		auto p=vfe.fd.params[0];
		auto pt=rtIn(inst.env,p.vtype);
		if(!pt||!holdsFunctions(pt)) return;
		long[][] places;
		fnPlaces(pt,null,places);
		foreach(pl;places){
			auto sh=shapeAt(cnt.e,-1L~pl);
			if(!sh) continue;
			Shape old=null;
			if(!pl.length){ if(auto h=p in inst.env.fns) old=*h; }
			else if(auto h=p in inst.env.parts) if(auto q=placeKey(pl) in *h) old=*q;
			auto j=join(old,sh);
			if(j is old) continue;
			if(frozen) unsupported(vfe,"function that a comprehension turns out to go through after its uses were translated");
			if(!pl.length) inst.env.fns[p]=j; else inst.env.parts[p][placeKey(pl)]=j;
			changed=true;
		}
	}
	string comprehension(VectorForExp vfe){
		auto fd=vfe.fd;
		if(!fd||!fd.ftype||fd.params.length!=1) unsupported(vfe,"comprehension");
		auto r=vfe.fe.aggr.isRange();
		auto cnt=vfe.fe.aggr.isContainer();
		if(r) cnt.e=null;
		if(!cnt&&(!r||!r.left||!r.right)) unsupported(vfe,"comprehension that is not over a range or a value");
		auto inst=instanceOf(fd);
		auto inBranch=needsBranch(inst);
		auto cod=codOf(inst);
		if(inBranch&&kernel!is null) unsupported(vfe,"comprehension that works on a superposition inside a per-row statement");
		if(inBranch&&isQuantum(cod)) unsupported(vfe,"comprehension of quantum values in a function that works on a superposition");
		auto t=cty(ty(vfe),vfe);
		auto el=retCTy(inst,vfe);
		auto arrT=CTy(K.array,0,false,[el]);
		if(!cnt) request(inst);
		auto z=CTy(K.big,0,true);
		if(cnt){
			// Over the components of a value: each is handed to the element as
			// it is, or converted if the element asks for another type.
			auto ct=cty(ty(cnt.e),cnt.e);
			if(ct.kind!=K.array&&ct.kind!=K.tuple&&ct.kind!=K.bits) unsupported(vfe,"comprehension over this value");
			if(branch&&kernel is null&&mentionsQuantum(cnt.e)&&cast(void*)cnt.e !in lifted) fromOneRow(cnt.e,ct);
			auto src=freshLocal(ct);
			// (A value that is used after this is lent to the elements, if they only look at its components.)
			string version_=null;
			immutable before=handedUses;
			bool lends=!free(cnt.e)&&!isQuantum(ty(cnt.e))&&cast(void*)cnt.e !in lifted;
			handedUses=before;
			if(lends&&ct.kind!=K.bits&&ct.elems.any!(x=>stored(x))){
				auto pi=parameterIndex(inst,fd.params[0]);
				if(pi>=0&&lendable(inst,fd.params[0])) version_=requestHanded(inst,0,1UL<<pi);
				else lends=false;
			}
			if(!version_) request(inst);
			line(src~" = "~(lends?lentTo(cnt.e,ct):expr(cnt.e))~";");
			auto arr=freshLocal(arrT);
			string[] cargs;
			if(hasCtx(inst)) cargs~=elementContext(inst,vfe);
			line(arr~" = null;");
			bool skip;
			auto pt=paramCTy(inst,fd.params[0],vfe,skip);
			auto elemTy=(cast(FunTy)fd.ftype).dom;
			auto itemTypes=ty(cnt.e).isTupleTy();
			void one(string item,CTy it,Expression xt){
				auto args=cargs.dup;
				if(!skip){
					args~=coerce(item,it,pt,vfe,xt&&xt!=elemTy);
					if(kinded(pt)) tell(inst,[Said(parameterIndex(inst,fd.params[0]),text(typeNumber(elemTy)))],args);
				}
				line(arr~" ~= "~framed(inst,called(inst,args,vfe.loc,version_),vfe)~";");
			}
			if(ct.kind==K.array){
				auto k=format("t%s",tmpCounter++);
				line(format("foreach (%s; 0..%s.length) {",k,src)); indent++;
				one(format("%s[%s]",src,k),ct.elems[0],elementType(ty(cnt.e)));
				indent--; line("}");
			}else if(ct.kind==K.bits) foreach(k;0..ct.bits) one(format("slqBit(%s,%s,%s)",src,k,ct.bits),CTy.bit(),itemTypes?itemTypes[k]:elementType(ty(cnt.e)));
			else foreach(k,et;ct.elems) one(format("%s.f%s",src,k),et,itemTypes?itemTypes[k]:elementType(ty(cnt.e)));
			return coerce(arr,arrT,t,vfe);
		}
		auto arr=freshLocal(arrT);
		string[] cargs;
		// (What the element uses from around it is taken once, before the loop.)
		if(hasCtx(inst)) cargs~=elementContext(inst,vfe);
		line(arr~" = null;");
		auto c=rounds(vfe,inst);
		bool skip;
		auto pt=paramCTy(inst,fd.params[0],vfe,skip);
		if(!skip) cargs~=coerce(c.number,z,pt,vfe,true);
		line(arr~" ~= "~framed(inst,called(inst,cargs,vfe.loc),vfe)~";");
		indent--; line("}");
		if(c.after) line(c.after);
		return coerce(arr,arrT,t,vfe);
	}

	// `__dummy(τ)`: the value of τ that is all zeros, as the simulator makes
	// it: of bits, integers of a width, residues, and vectors and tuples of
	// those.
	string dummyOf(Expression type,Expression at){
		type=unclassical(type);
		auto t=cty(type,at);
		if(t.never) unsupported(at,"`__dummy` of the type ⊥");
		if(t.word()) return "0L";
		if(t.kind==K.wide) return "Z(0)";
		if(t.kind==K.mod) return format("slqDummyMod(%s,%s)",modCode(t,at),t.star);
		if(t.kind==K.array) if(auto vt=cast(VectorTy)type) return format("slqFill(%s,%s)",sizeCode(vt.num),dummyOf(vt.next,at));
		if(t.kind==K.tuple) if(auto tt=type.isTupleTy()) if(tt.length==t.elems.length){
			string[] fields;
			foreach(i;0..tt.length) fields~=dummyOf(tt[i],at);
			return t.cname()~"("~fields.join(",")~")";
		}
		unsupported(at,"`__dummy` of this type");
		assert(0);
	}
	// What a call gives, as a value of the type that the call has: the type
	// that the function gives back, with the arguments where that mentions
	// parameters. So the two have the same unions in the same places,
	// however they are written.
	bool corresponding;
	string resultOf(CallExp ce,string code,CTy rc){
		auto saved=corresponding;
		corresponding=true;
		scope(exit) corresponding=saved;
		return coerce(code,rc,cty(ty(ce),ce),ce);
	}
	string call(CallExp ce){
		// What the frontend knows by name and no declaration.
		switch(isBuiltInCall(ce)){
			case BuiltIn.dummy: return dummyOf(ty(ce),ce);
			// `__qabort(τ)`: a value for where no basis state gets. One that gets there fails, as in the simulator.
			case BuiltIn.qabort:
				line(format("slqFail\x02(\"bad forget\",%s);",site(ce.loc)));
				return dummyOf(ty(ce),ce);
			case BuiltIn.show,BuiltIn.query: return cty(ty(ce),ce).cname()~"()";
			default: break;
		}
		auto t=target(ce);
		if(!t.fd){
			auto f=unwrap(ce.e);
			if(auto sq=cast(CallExp)f) if(sq.isSquare) unsupported(ce,"square-bracket call");
			auto id=cast(Identifier)f;
			unsupported(ce,id&&id.meaning&&!cast(FunctionDef)id.meaning?"call of a non-function":"call target");
		}
		if(preludeTemplate(ce,t)) t=resolveTarget(ce,true);
		else if(auto prim=preludeBuiltin(t.fd)) return primitive(ce,prim,ce.arg);
		if(gateName(t.fd)) unsupported(ce,"gate inside a larger expression");
		auto inst=t.inst;
		if(!inst) unsupported(ce,"call of a function without a body");
		auto rc=retCTy(inst,ce);
		if(needsBranch(inst)){
			if(kernel!is null) unsupported(ce,"call of a function that works on a superposition from a statement that runs once per branch");
			if(isQuantum(codOf(inst))) unsupported(ce,"quantum result of a function that works on a superposition inside a larger expression");
			return resultOf(ce,bcall(ce,t),rc);
		}
		auto cargs=callArgs(ce,t,false);
		string handedTo=null;
		if(ownArgs||lentArgs){
			handedTo=requestHanded(inst,ownArgs,lentArgs);
			if(ownVia&&handing) handing.calls~=handedTo[1..$];
		}else request(inst);
		auto code=resultOf(ce,called(inst,cargs,ce.loc,handedTo),rc);
		if(branch&&kernel!is null&&hasCtx(inst)&&ce.newFunctionVar&&holdsQuantum(inst.shape)){
			// A function that could be called once goes on as what it still
			// holds: what its body consumed is no longer there.
			auto fe=bare(t.fun);
			auto fid=cast(Identifier)fe;
			if(fid&&fid.meaning&&isTree(fe)){
				auto ft=fnTy(inst.shape), rt2=cty(ty(ce),ce);
				auto res=freshLocal(rt2);
				line(res~" = "~code~";");
				auto was=local(fid.meaning.getName,ft,false);
				auto now=ce.newFunctionVar.getName==fid.meaning.getName?was:local(ce.newFunctionVar.getName,ft,true);
				if(now!=was) line(now~" = "~was~";");
				treeWrite(now);
				foreach(i,f;fieldsOf(inst.shape)) if(consumedCapture(inst.shape,f.d)) line(format("slqZeroOut(%s.f%s);",now,i));
				return res;
			}
		}
		return code;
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
	// The prelude's `dup`, `vector`, `array`, `measure` and `print` are thin
	// wrappers around a nested extern `impl`; recognise the wrappers themselves.
	static string preludeBuiltin(FunctionDef fd){
		if(auto prim=isPrimitive(fd)) return prim;
		if(!inPrelude(fd)) return null;
		// (Also the function inside, for types that the template was given.)
		if(auto outer=fd.scope_.getFunction()) return outer.isSquare&&templateBody(outer) is fd?preludeBuiltin(outer):null;
		if(!fd.name) return null;
		switch(fd.name.name){
			case "dup","vector","array","measure","print": return fd.name.name;
			default: return null;
		}
	}
	// The arguments of a primitive that takes several, each as code and the
	// type that it has: written out, or the components of one value.
	static struct Coded{ string code; CTy t; }
	Coded[] primArgs(CallExp ce,Expression arg,size_t n){
		Coded[] r;
		if(auto tpl=cast(TupleExp)arg){
			if(tpl.e.length!=n) unsupported(ce,"arguments of a primitive");
			string[] codes;
			foreach(x;tpl.e){ immutable mark=lines.length; auto code=expr(x); settle(codes,mark); codes~=code; }
			foreach(i,x;tpl.e) r~=Coded(codes[i],cty(ty(x),x));
			return r;
		}
		auto at=cty(ty(arg),arg);
		auto tmp=freshLocal(at);
		line(tmp~" = "~expr(arg)~";");
		if(at.kind==K.tuple&&at.elems.length==n) foreach(i,t;at.elems) r~=Coded(format("%s.f%s",tmp,i),t);
		else if(at.kind==K.array){
			line(format("slqCheckLength(%s,%s,false);",tmp,n));
			foreach(i;0..n) r~=Coded(format("%s[%s]",tmp,i),at.elems[0]);
		}else unsupported(ce,"arguments of a primitive");
		return r;
	}
	// The arguments of a primitive that takes several, each as code of the
	// type asked for: written out, or the components of one value.
	string[] primValues(CallExp ce,Expression arg,CTy[] want){
		string[] r;
		if(auto tpl=cast(TupleExp)arg){
			if(tpl.e.length!=want.length) unsupported(ce,"arguments of a primitive");
			foreach(i,x;tpl.e){ immutable mark=lines.length; auto code=exprAs(x,want[i]); settle(r,mark); r~=code; }
			return r;
		}
		auto at=cty(ty(arg),arg);
		auto tmp=freshLocal(at);
		line(tmp~" = "~expr(arg)~";");
		if(at.kind==K.tuple&&at.elems.length==want.length) foreach(i,w;want) r~=coerce(format("%s.f%s",tmp,i),at.elems[i],w,ce);
		else if(at.kind==K.array){
			line(format("slqCheckLength(%s,%s,false);",tmp,want.length));
			foreach(i,w;want) r~=coerce(format("%s[%s]",tmp,i),at.elems[0],w,ce);
		}else unsupported(ce,"arguments of a primitive");
		return r;
	}
	string primitive(CallExp ce,string prim,Expression arg){
		auto t=cty(ty(ce),ce);
		auto z=CTy(K.big,0,true),real_=CTy(K.real_);
		switch(prim){
			case "dup":
				if(cast(void*)ce in readThere) return expr(arg);
				if(stored(t)){
					handedSeen=handedUses;
					if(handedOn(handsOver(arg))) return expr(arg);
					return copied(arg,expr(arg));
				}
				return expr(arg); // numbers and packed bits are D values
			case "array","vector":{
				auto a=primArgs(ce,arg,2);
				if(t.kind==K.array){ auto n=coerce(a[0].code,a[0].t,z,ce),x=coerce(a[1].code,a[1].t,t.elems[0],ce); return format("slqFill(%s,%s)",n,x); }
				if(t.kind==K.bits) return wrap(t,format("slqSub(0,(%s)&1)",a[1].code));
				if(t.kind==K.tuple){
					auto tmp=freshLocal(t);
					// (It can be an array that is only lent: see `lentPart`.)
					auto x=format("t%s",tmpCounter++);
					line("auto "~x~" = "~a[1].code~";");
					foreach(i,et;t.elems) line(format("%s.f%s = slqDup(%s);",tmp,i,coerce(x,a[1].t,et,ce)));
					return tmp;
				}
				break;
			}
			// In a function that never sees a superposition every value is a single
			// basis value, so measuring it changes nothing.
			case "measure","M":
				if(branch) unsupported(ce,"measurement inside a per-row statement");
				return expr(arg);
			case "X":
				if(t.kind!=K.scalar||t.bits!=1) unsupported(ce,"X on a value that is not a single bit");
				return "(("~expr(arg)~")^1)"; // a bit flip maps basis values to basis values
			case "int.gcd":{
				auto a=primValues(ce,arg,[z,z]);
				return format("slqGcd(%s,%s)",a[0],a[1]);
			}
			case "qfixed.sin","qfixed.asin","qfixed.cos","qfixed.acos","qfixed.inv":{
				// `impl(n,x)` and `impl(n,x,c)`: the number of bits of the result, the number, and what is divided.
				immutable inv=prim=="qfixed.inv";
				CTy xt;
				auto at=cty(ty(arg),arg);
				if(auto tpl=cast(TupleExp)arg){ if(tpl.e.length==(inv?3:2)) xt=cty(ty(tpl.e[1]),tpl.e[1]); }
				else if(at.kind==K.tuple&&at.elems.length==(inv?3:2)) xt=at.elems[1];
				if(!((xt.kind==K.scalar&&!xt.truth)||(xt.kind==K.wide&&xt.param !is null))||!(t.kind==K.scalar||t.kind==K.wide))
					unsupported(ce,"fixed-point function of a value that is not an integer of a width");
				auto a=primValues(ce,arg,inv?[z,xt,real_]:[z,xt]);
				auto code=format("slqFixed!\"%s\"(%s,%s,%s,%s,%s%s)",prim["qfixed.".length..$],coerce(a[1],xt,z,ce),
					xt.kind==K.scalar?text(xt.bits):widthCode(xt,ce),xt.signed,a[0],t.signed,inv?","~a[2]:",R.init");
				return coerce(code,z,t,ce);
			}
			case "real.floor": return "slqFloor("~exprAs(arg,real_)~")";
			case "real.ceil": return "slqCeil("~exprAs(arg,real_)~")";
			case "real.atan2","real.hypot2":{
				auto a=primValues(ce,arg,[real_,real_]);
				return format("slqReal2!\"%s\"(%s,%s)",prim=="real.atan2"?"atan2":"hypot",a[0],a[1]);
			}
			case "real.hypot3":{
				auto a=primValues(ce,arg,[real_,real_,real_]);
				return format("slqHypot3(%s,%s,%s)",a[0],a[1],a[2]);
			}
			case "complex.ctori":{
				auto tmp=freshLocal(CTy(K.cplx));
				line(tmp~" = slqComplex("~exprAs(arg,CTy(K.cplx))~");");
				auto pair=CTy(K.tuple,0,false,[real_,real_]);
				declareStruct(pair);
				return coerce(format("%s(R.of(%s.re),R.of(%s.im))",pair.cname(),tmp,tmp),pair,t,ce);
			}
			case "complex.cfromri":{
				auto a=primValues(ce,arg,[real_,real_]);
				return coerce(format("X.of((%s).toDouble(),(%s).toDouble())",a[0],a[1]),CTy(K.cplx),t,ce);
			}
			case "rational.qtond":{
				auto tmp=freshLocal(CTy(K.rat));
				line(tmp~" = "~exprAs(arg,CTy(K.rat))~";");
				auto pair=CTy(K.tuple,0,false,[z,z]);
				declareStruct(pair);
				return coerce(format("%s(%s.num,%s.den)",pair.cname(),tmp,tmp),pair,t,ce);
			}
			case "rational.qfromnd":{
				auto a=primValues(ce,arg,[z,z]);
				return coerce(format("Q(%s,%s)",a[0],a[1]),CTy(K.rat),t,ce);
			}
			case "print":{
				auto v=freshLocal(cty(ty(arg),arg));
				line(v~" = "~expr(arg)~";");
				// (The functions inside what is printed are those of the expression.)
				auto savedSource=shapeSource;
				shapeSource=(long[] place)=>shapeAt(arg,place);
				scope(exit) shapeSource=savedSource;
				numbersHere=true;
				scope(exit) numbersHere=false;
				if(json) line("slqPut(`{\"event\":\"print\",\"value\":`); "~jsonPrinter(ty(arg),v)~" slqPut(\"}\\n\"); slqFlush();");
				else line(printer(ty(arg),v,false,true)~" putchar('\\n'); slqFlush();");
				return unitValue(t);
			}
			case "exit": line(format("slqFail\x02(\"terminated by exit call\",%s);",site(ce.loc))); return unitValue(t);
			default:
				if(prim.startsWith("real.")&&["sqrt","cbrt","exp","exp2","expm1","log","log1p","log10","log2","sin","asin","cos","acos","tan","atan","sinh","asinh","cosh","acosh","tanh","atanh","erf","erfc","tgamma","lgamma"].canFind(prim[5..$]))
					return format("slqReal1!\"%s\"(%s)",prim[5..$],exprAs(arg,real_));
		}
		unsupported(ce,"primitive `"~prim~"`");
		assert(0);
	}
	string unitValue(CTy t){
		if(t.kind==K.tuple&&!t.elems.length&&!t.typeVal) return t.cname()~"()";
		return freshLocal(t);
	}

	// Whether a function reads or writes variables of the function around it.
	static bool captures(FunctionDef fd){
		foreach(d;fd.capturedDecls) if(cast(VarDecl)d&&!(d.scope_&&cast(TopScope)d.scope_)) return true;
		return false;
	}
	// The type a variable has after the statement being emitted: where an
	// assignment changes the type, the frontend records the new declaration.
	Declaration[Declaration] replaced;
	// The number of leading components that a part of a split pattern takes, if its type says.
	string partLength(Expression pat){
		Expression type=ty(pat);
		while(auto ct=cast(ClassicalTy)type) type=ct.inner;
		if(auto vt=cast(VectorTy)type) return "("~sizeCode(vt.num)~").toLong()";
		if(auto tt=type.isTupleTy()) return text(tt.length)~"L";
		return null;
	}
	// (`given`: the expression that gives the value, if there is one and it is given as it is.)
	void assign(Expression lhs,string value,CTy vt,bool define,Expression given=null){
		if(vt.never&&(cast(TupleExp)lhs||cast(CatExp)lhs)){
			// A pattern that is given what cannot be: nothing is taken apart.
			// (What follows does not run; its variables are there for it.)
			auto tmp=freshLocal(vt);
			line(tmp~" = "~value~";");
			void rest(Expression x){
				if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) rest(y); return; }
				if(auto ce=cast(CatExp)x){ rest(ce.e1); rest(ce.e2); return; }
				if(auto ta=cast(TypeAnnotationExp)x){ rest(ta.e); return; }
				if(cast(WildcardExp)x) return;
				auto t=cty(ty(x),x);
				assign(x,coerce(tmp,vt,t,lhs),t,define);
			}
			rest(lhs);
			return;
		}
		if(auto ta=cast(TypeAnnotationExp)lhs){
			// The value is converted to the type of the pattern.
			auto it=cty(ty(ta.e),ta.e);
			assign(ta.e,coerce(value,vt,it,lhs,true),it,define);
			return;
		}
		if(kernel !is null&&(cast(IndexExp)lhs||cast(SliceExp)lhs)&&lhs.type&&!isQuantum(ty(lhs))&&oneValue(ty(lhs))){
			// A component of a classical variable whose type has one value (`⊥[]`), in a statement
			// that the rows run: there is nothing to write.
			line("cast(void)("~value~");");
			return;
		}
		if(auto ce=cast(CatExp)lhs){
			// `h ~ t := v` splits an array where the types of the parts say.
			// A vector of bits is split as the array of its bits, and so is a
			// tuple whose components have one type; any other tuple where
			// the types of the parts say how many components each takes.
			if(vt.kind==K.bits||(vt.kind==K.tuple&&vt.elems.length&&vt.elems.all!(x=>x.key()==vt.elems[0].key()))){
				auto at=CTy(K.array,0,false,[vt.kind==K.bits?CTy.bit():vt.elems[0]]);
				assign(lhs,coerce(value,vt,at,lhs),at,define);
				return;
			}
			if(vt.kind==K.tuple){
				auto p1=cty(ty(ce.e1),ce.e1), p2=cty(ty(ce.e2),ce.e2);
				static long count(CTy t){ return t.kind==K.bits?t.bits:t.kind==K.tuple?cast(long)t.elems.length:-1; }
				long n=vt.elems.length, n1=count(p1), n2=count(p2);
				if(n1<0&&n2<0) unsupported(lhs,"split of a tuple without known lengths");
				if((n1>=0&&n2>=0&&n1+n2!=n)||n1>n||n2>n){
					// What cannot be split like this fails when it runs, as in the simulator.
					// (What follows does not run; its variables are there for it.)
					line("cast(void)("~value~");");
					if(n1>=0&&n2>=0) line(format("slqFail(\"incompatible lengths for split: %s + %s ≠ %s\");",n1,n2,n));
					else line(format("slqFail(\"need at least %s elements to split, only got %s\");",n1>=0?n1:n2,n));
					void rest(Expression x){
						if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) rest(y); return; }
						if(auto c2=cast(CatExp)x){ rest(c2.e1); rest(c2.e2); return; }
						if(auto ta=cast(TypeAnnotationExp)x){ rest(ta.e); return; }
						if(cast(WildcardExp)x) return;
						auto t=cty(ty(x),x);
						if(t.kind==K.tuple&&!t.elems.length&&!t.never&&!t.typeVal) return;
						assign(x,freshLocal(t),t,define);
					}
					rest(lhs);
					return;
				}
				if(n1<0) n1=n-n2;
				auto src=freshLocal(vt);
				line(src~" = "~value~";");
				string part(size_t lo,size_t hi,out CTy pt){
					pt=CTy(K.tuple);
					pt.elems=vt.elems[lo..hi].dup;
					declareStruct(pt);
					string[] fields;
					foreach(i;lo..hi) fields~=format("%s.f%s",src,i);
					return pt.cname()~"("~fields.join(",")~")";
				}
				CTy t1,t2;
				auto v1=part(0,cast(size_t)n1,t1), v2=part(cast(size_t)n1,cast(size_t)n,t2);
				assign(unwrap(ce.e1),coerce(v1,t1,p1,lhs,true),p1,define);
				assign(unwrap(ce.e2),coerce(v2,t2,p2,lhs,true),p2,define);
				return;
			}
			if(vt.kind!=K.array) unsupported(lhs,"split of a value that is not an array");
			auto src=freshLocal(vt);
			line(src~" = "~value~";");
			auto l1=partLength(ce.e1),l2=partLength(ce.e2);
			if(!l1&&!l2) unsupported(lhs,"split without a known length");
			auto mid=format("t%s",tmpCounter++);
			locals[mid]="size_t "~mid~";";
			line(format("%s = slqSplit(%s.length,%s,%s);",mid,src,l1?l1:"-1L",l2?l2:"-1L"));
			auto t1=cty(ty(ce.e1),ce.e1),t2=cty(ty(ce.e2),ce.e2);
			assign(unwrap(ce.e1),coerce(src~"[0.."~mid~"]",vt,t1,lhs,true),t1,define);
			assign(unwrap(ce.e2),coerce(src~"["~mid~"..$]",vt,t2,lhs,true),t2,define);
			return;
		}
		if(auto se=cast(SliceExp)lhs){
			relaid(lhs);
			// Components side by side get the components of the value.
			auto tb=cty(ty(se.e),se.e);
			auto z=CTy(K.big,0,true);
			auto bid=cast(Identifier)se.e;
			immutable qbase=branch&&isQuantum(ty(se.e));
			// Components side by side of what a pointer points to, laid out as `bt`.
			void sliceAt(string p,CTy bt,string value){
				if(bt.kind==K.array||bt.kind==K.tuple){
					immutable uniform=bt.kind==K.tuple&&bt.elems.length&&bt.elems.all!(x=>x.key()==bt.elems[0].key());
					if(bt.kind==K.array||uniform){
						auto arr=CTy(K.array);
						arr.elems=[bt.elems[0]];
						string l,r; both(l,r,exprAs(se.l,z),exprAs(se.r,z));
						auto view=bt.kind==K.array?"*"~p:format("(&(*%s).f0)[0..%s]",p,bt.elems.length);
						line(format("slqSetSlice(%s,%s,%s,%s);",view,l,r,coerce(value,vt,arr,lhs)));
						return;
					}
					BigInt lc, rc;
					if(!constValue(se.l,lc)||!constValue(se.r,rc)||lc<0||lc>rc||rc>bt.elems.length) unsupported(lhs,"assignment target");
					immutable lo=cast(size_t)lc.toLong(), hi=cast(size_t)rc.toLong();
					auto pt=CTy(K.tuple);
					pt.elems=bt.elems[lo..hi].dup;
					declareStruct(pt);
					auto src=freshLocal(pt);
					line(src~" = "~coerce(value,vt,pt,lhs)~";");
					foreach(k;lo..hi) line(format("(*%s).f%s = %s.f%s;",p,k,src,k-lo));
					return;
				}
				if(!bt.word()) unsupported(lhs,"assignment target");
				string l,r; both(l,r,exprAs(se.l,z),exprAs(se.r,z));
				string bits;
				if(vt.word()) bits=value;
				else if(vt.kind==K.array&&vt.elems[0].word()) bits=format("slqArrToBits(%s,cast(int)slqWidth(%s,%s))",value,l,r);
				else if(vt.kind==K.tuple&&vt.elems.length<=64) bits=coerce(value,vt,CTy(K.bits,cast(int)vt.elems.length,false),lhs);
				else unsupported(lhs,"assignment target");
				line(format("*%s = %s;",p,wrap(bt,format("slqSetBits(*%s,%s,%s,%s,%s)",p,l,r,bits,bt.bits))));
			}
			if(tb.kind==K.array||tb.kind==K.tuple){
				if(auto pl=place(se.e)){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					sliceAt(p,tb,value);
					return;
				}
				// (One of several places, laid out differently: the value is computed once.)
				auto v=freshLocal(vt);
				line(v~" = "~value~";");
				eachPlace(se.e,(string pl,CTy bt){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					sliceAt(p,bt,v);
				});
				return;
			}
			if(!tb.word()) unsupported(lhs,"assignment target");
			// Bits of a word.
			string l,r; both(l,r,exprAs(se.l,z),exprAs(se.r,z));
			string bits;
			if(vt.word()) bits=value;
			else if(vt.kind==K.array&&vt.elems[0].word()) bits=format("slqArrToBits(%s,cast(int)slqWidth(%s,%s))",value,l,r);
			else if(vt.kind==K.tuple&&vt.elems.length<=64) bits=coerce(value,vt,CTy(K.bits,cast(int)vt.elems.length,false),lhs);
			else unsupported(lhs,"assignment target");
			if(!bid||!bid.meaning){
				auto pl=place(se.e);
				if(!pl) unsupported(lhs,"assignment target");
				auto p=format("t%sp",tmpCounter++);
				line(format("auto %s = &%s;",p,pl));
				line(format("*%s = %s;",p,wrap(tb,format("slqSetBits(*%s,%s,%s,%s,%s)",p,l,r,bits,tb.bits))));
				return;
			}
			auto name=bid.meaning.getName;
			if(qbase){
				if(!turnsQuantum(name,tb)) unsupported(lhs,"classical vector that a component write turns quantum");
			}
			auto base=local(name,tb,false,isQuantum(ty(se.e)));
			if(outer(base)&&!ownWrite(name,tb)) unsupported(lhs,"classical value written by a statement that runs once per branch");
			writes(se.e);
			line(format("%s = %s;",base,wrap(tb,format("slqSetBits(%s,%s,%s,%s,%s)",base,l,r,bits,tb.bits))));
			return;
		}
		if(auto ie=cast(IndexExp)lhs){
			relaid(lhs);
			// Write-back of one component: the base keeps its name across versions.
			auto bid=cast(Identifier)ie.e;
			auto tb=cty(ty(ie.e),ie.e);
			immutable qbase=branch&&isQuantum(ty(ie.e));
			if(!bid||!bid.meaning||(qbase&&tb.kind==K.tuple)){
				// A component of a component, or of a quantum tuple: written where it lies.
				if(auto pl=place(ie.e)){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					writeAt(p,tb,ie.a,value,vt,lhs);
					return;
				}
				// (One of several places, laid out differently: the value is computed once.)
				auto v=freshLocal(vt);
				line(v~" = "~value~";");
				eachPlace(ie.e,(string pl,CTy bt){
					auto p=format("t%sp",tmpCounter++);
					line(format("auto %s = &%s;",p,pl));
					writeAt(p,bt,ie.a,v,vt,lhs);
				});
				return;
			}
			if(tb.kind==K.array){
				auto arr=local(bid.meaning.getName,tb,false,isQuantum(ty(ie.e)));
				if(arr in kernelTrees) treeWrite(arr);
				else if(!ownWrite(bid.meaning.getName,tb,true)) unsupported(lhs,"classical array written by a statement that runs once per branch");
				auto i=indexCode(ie.a);
				line(format("slqSet(%s,%s,%s);",arr,i,coerce(value,vt,tb.elems[0],lhs)));
				return;
			}
			if(tb.kind==K.tuple&&!(branch&&isQuantum(ty(ie.e)))){
				BigInt k;
				// The component may get a type of its own: then the variable continues as another tuple.
				CTy oldT=tb;
				if(auto o=bid.meaning.getName in holds) if(o.kind==K.tuple&&o.elems.length==tb.elems.length) oldT=*o;
				if(slotClass(oldT)!=slotClass(tb)){
					auto src=local(bid.meaning.getName,oldT,false,false);
					string[] fields;
					if(constValue(ie.a,k)&&k>=0&&k<tb.elems.length){
						foreach(j,et;tb.elems) fields~=j==k?coerce(value,vt,et,lhs):coerce(format("%s.f%s",src,j),oldT.elems[j],et,lhs);
						auto built=tb.cname()~"("~fields.join(",")~")";
						line(local(bid.meaning.getName,tb,true,false)~" = "~built~";");
						return;
					}
					// At an index that is computed every component gets the new type first.
					foreach(j,et;tb.elems) fields~=coerce(format("%s.f%s",src,j),oldT.elems[j],et,lhs);
					auto all=tb.cname()~"("~fields.join(",")~")";
					line(local(bid.meaning.getName,tb,true,false)~" = "~all~";");
				}
				auto base=local(bid.meaning.getName,tb,false,false);
				if(!ownWrite(bid.meaning.getName,tb,true)) unsupported(lhs,"classical value written by a statement that runs once per branch");
				if(constValue(ie.a,k)&&k>=0&&k<tb.elems.length){
					line(format("%s.f%s = %s;",base,k,coerce(value,vt,tb.elems[cast(size_t)k.toLong()],lhs)));
					return;
				}
				auto v=freshLocal(vt),i=format("t%s",tmpCounter++);
				locals[i]="long "~i~";";
				line(v~" = "~value~";");
				line(format("%s = (%s).toLong();",i,exprAs(ie.a,CTy(K.big,0,true))));
				line(format("switch (%s) {",i)); indent++;
				foreach(j,et;tb.elems){
					line(format("case %s: {",j)); indent++;
					auto cv=coerce(v,vt,et,lhs);
					line(format("%s.f%s = %s; break;",base,j,cv));
					indent--; line("}");
				}
				line("default: slqFail(\"index out of bounds\");");
				indent--; line("}");
				return;
			}
			if(tb.kind==K.wide){
				// One bit of an integer of a width that is computed.
				auto name=bid.meaning.getName;
				immutable q=isQuantum(ty(ie.e));
				if(!(q&&branch)&&!ownWrite(name,tb)) unsupported(lhs,"classical value written by a statement that runs once per branch");
				// (An integer that was classical until now: its other bits are in every row what they were.)
				if(q&&branch&&!turnsQuantum(name,tb)) unsupported(lhs,"classical integer that a write of a bit turns quantum");
				auto bit=vt.word()?value:coerce(value,vt,CTy.bit(),lhs);
				writeLocal(name,tb,q,format("slqSetBitZ(%s,%s,%s,%s,%s)",readLocal(name,tb,q),expr(ie.a),bit,widthCode(tb,lhs),tb.signed));
				return;
			}
			if(!tb.word()) unsupported(lhs,"component write into this type");
			// `x[i]:=H(x[i])` on a classical vector makes the vector quantum:
			// its other components would have to move into a column here.
			if(branch&&isQuantum(ty(ie.e))){
				if(!turnsQuantum(bid.meaning.getName,tb)) unsupported(lhs,"classical vector that a component write turns quantum");
			}
			auto base=local(bid.meaning.getName,tb,false,isQuantum(ty(ie.e)));
			if(outer(base)&&!ownWrite(bid.meaning.getName,tb)) unsupported(lhs,"classical value written by a statement that runs once per branch");
			writes(ie.e);
			auto i=indexCode(ie.a);
			line(format("%s = %s;",base,withBit(base,tb,ie.a,i,vt.word()?value:coerce(value,vt,CTy.bit(),lhs))));
			return;
		}
		if(auto id=cast(Identifier)lhs){
			Expression type=ty(lhs);
			if(id.meaning) if(auto nd=id.meaning in replaced) if(auto vd=cast(VarDecl)*nd) if(vd.vtype) type=vty(vd);
			// (What holds functions is laid out by the functions that the variable holds from here on:
			// the new variable of the name, where a variable is assigned.)
			Declaration holder=id.meaning;
			if(id.meaning) if(auto nd=id.meaning in replaced) holder=*nd;
			CTy t;
			if(holder&&holdsFunctions(type)){ if(!declCTy(holder,type,t)) unsupported(lhs,"type "~type.toString()); }
			else t=cty(type,lhs);
			auto name=id.meaning?id.meaning.getName:id.name;
			bool q=isQuantum(type);
			if(q&&branch&&(t.kind==K.mod||t.kind==K.wide)){ writeLocal(name,t,q,coerce(value,vt,t,lhs),define); return; }
			// As in the interpreter, the value is stored as computed: within one
			// representation it is not wrapped to the type on this node.
			immutable same=slotClass(vt)==slotClass(t);
			if(same) line(local(name,vt,true,q)~" = "~value~";");
			else line(local(name,t,true,q)~" = "~coerce(value,vt,t,lhs)~";");
			if(!(q&&branch)&&(t.kind==K.array||t.kind==K.tuple||t.kind==K.sum||t.kind==K.bits)&&!holdsFunctions(type)&&!typeLike(type)){
				string from=null;
				auto number=given?valueNumber(given,from):same?text(typeNumber(type)):"0";
				valueHas(name,number,from);
			}
			return;
		}
		if(auto tpl=cast(TupleExp)lhs){
			auto tmp=freshLocal(vt);
			line(tmp~" = "~value~";");
			if(vt.kind==K.bits){
				enforce(vt.bits==tpl.e.length,"bit pattern mismatch");
				foreach(i,x;tpl.e) assign(x,format("cast(long)((cast(ulong)%s>>%s)&1)",tmp,i),CTy.bit(),define);
				return;
			}
			if(vt.kind==K.array){
				line(format("slqCheckPattern(%s.length,%s);",tmp,tpl.e.length));
				foreach(i,x;tpl.e) assign(x,format("%s[%s]",tmp,i),vt.elems[0],define);
				return;
			}
			enforce(vt.kind==K.tuple&&vt.elems.length==tpl.e.length,"tuple pattern mismatch");
			foreach(i,x;tpl.e) assign(x,format("%s.f%s",tmp,i),vt.elems[i],define);
			return;
		}
		unsupported(lhs,"assignment target");
	}

	// An array as a vector: its components are converted, unless its value has been one already.
	void asVector(string tmp,Expression from,Expression of){
		immutable n=arrayNumber(of,true);
		string variable;
		auto number=from?valueNumber(from,variable):"0";
		if(number==text(n)) return;
		if(variable.length&&kernel is null){ askNumber(variable); line(format("if (%s != %s) %s = slqOwnKinds(%s);",number,n,tmp,tmp)); }
		else line(tmp~" = slqOwnKinds("~tmp~");");
	}

	// What becomes a natural number is asked before that whether it is
	// negative, each component of an aggregate as well. (`canBeNegative`:
	// whether anything of the one type is to be asked where it becomes the other.)
	static Expression[] partTypes(Expression t){
		t=unclassical(t);
		if(auto tt=cast(TupleTy)t) return tt.types;
		auto el=cast(VectorTy)t?(cast(VectorTy)t).next:cast(ArrayTy)t?(cast(ArrayTy)t).next:null;
		return el?[el]:null;
	}
	static bool canBeNegative(Expression from,Expression to){
		if(!from||!to) return false;
		auto n=isNumericTy(unclassical(to));
		if(n==NumericType.ℕt){
			auto m=isNumericTy(unclassical(from));
			if(auto it=isFixedIntTy(unclassical(from))) return it.isSigned;
			return m==NumericType.ℤt||m==NumericType.ℚt||m==NumericType.ℝ||m==NumericType.ℂ;
		}
		auto f=partTypes(from), t=partTypes(to);
		if(!f.length||!t.length||f.length>1&&t.length>1&&f.length!=t.length) return false;
		foreach(i;0..max(f.length,t.length)) if(canBeNegative(f[$==1?0:i],t[$==1?0:i])) return true;
		return false;
	}
	void naturals(string v,Expression from,Expression to){
		if(!canBeNegative(from,to)) return;
		auto f=partTypes(from), t=partTypes(to);
		if(!t.length){ line("slqNat("~v~");"); return; }
		auto c=cty(from,null);
		if(c.kind==K.tuple){ foreach(i;0..c.elems.length) naturals(format("%s.f%s",v,i),f[$==1?0:i],t[$==1?0:min(i,$-1)]); return; }
		if(c.kind!=K.array) return;
		// (Where the lengths differ, that is the error.)
		string fits=null;
		if(auto tt=cast(TupleTy)unclassical(to)){
			line(format("if (%s.length == %s) {",v,tt.types.length)); indent++;
			foreach(i,x;tt.types) naturals(format("%s[%s]",v,i),f[0],x);
			indent--; line("}");
			return;
		}
		if(auto vt=cast(VectorTy)unclassical(to)) fits=format("if (Z(cast(long)%s.length) == %s) ",v,sizeCode(vt.num));
		auto x=format("t%s",tmpCounter++);
		line(format("%sforeach (%s; %s) {",fits,x,v)); indent++;
		naturals(x,f[0],t[0]);
		indent--; line("}");
	}

	// Defining a variable from an array binds a hidden classical witness to its
	// length (`a := array(4,x)` has type `τ^n` with `n` the witness). Other
	// kinds of union witness are not supported.
	// A definition can open the union type of its value: `x := v` for a
	// `v` of type `⋃[n:!ℕ]. 𝔹^n` defines `n` beside an `x` of type `𝔹^n`.
	// The simulator keeps a value of a union type as a pair of the witness
	// and the member; here it is the member alone, so the witness has to
	// come from elsewhere. Where the value is made a value of the union in
	// the very definition (`f := f: ⋃[n:!ℕ]. 𝟙 !→ 𝔹^n`, as the frontend
	// writes where a variable that a type mentions ends), it is what the
	// frontend finds for the type that the value had before, computed
	// here. Otherwise it is read off the value, where the lengths of the
	// value determine it. An array counts as the union of the vectors of
	// every length.
	string openWitnesses(Expression at,VarDecl[] witnesses,Expression[] opened,string value,ref CTy vt,Expression rhs=null){
		if(!witnesses.length) return value;
		auto tmp=freshLocal(vt);
		line(tmp~" = "~value~";");
		// The type that the value had before it was a value of the union,
		// and the type that the program states for it, which the frontend
		// tries first; `member`: the member that the witnesses so far say
		// the value is of, another union where there are more to come.
		Expression from=null, stated=null, member=null;
		if(rhs){
			auto r=rhs;
			while(auto ta=cast(TypeAnnotationExp)r){
				r=ta.e;
				if(r.type&&!cast(UnionTy)unclassical(ty(r))){ from=ty(r); stated=statedType(r); member=unclassical(ty(ta)); break; }
			}
		}
		foreach(i,w;witnesses){
			// (A type: known from the program, see `typeShape`.)
			if(w.vtype&&typeLike(w.vtype)) continue;
			// (A function: see `carries`.)
			if(w.vtype&&isFunTy(w.vtype)){
				if(auto u=i<opened.length?cast(UnionTy)unclassical(opened[i]):null) if(!vt.pair) vt=withType(vt,u.cod);
				from=stated=member=null;
				continue;
			}
			Expression o=i<opened.length?opened[i]:null;
			while(o) if(auto ct=cast(ClassicalTy)o) o=ct.inner; else break;
			if(vt.kind==K.array&&cast(ArrayTy)o){
				line(local(w.getName,CTy(K.big,0,true),true)~" = Z(cast(long)"~tmp~".length);");
				// An array becomes a vector of its length, which is another
				// type: its components are converted. (The member of a union
				// is the value as it is.)
				if(kinded(vt)) asVector(tmp,rhs,(cast(ArrayTy)o).next);
				continue;
			}
			auto wt=cty(w.vtype,at);
			if(vt.pair) if(auto u=cast(UnionTy)o) if(!carries(u)&&!bindsType(u)){
				// (What the lengths in the value say: it is not beside the value, what is there belongs to a union inside.)
				auto code=witnessOf(u,u.cod,tmp,vt,wt,at);
				if(!code) unsupported(at,"union witnesses ("~o.toString()~")");
				line(local(w.getName,wt,true)~" = "~code~";");
				Expression inside=u.cod;
				if(u.name){
					auto id=new Identifier(w.name.id);
					id.loc=at.loc; id.meaning=w; id.type=w.vtype; id.setSemCompleted();
					inside=inside.substitute(u.name,id);
				}
				vt=withType(vt,inside);
				from=stated=member=null;
				continue;
			}
			if(vt.pair){
				// (Its witness is beside it.)
				line(local(w.getName,wt,true)~" = "~coerce(tmp~".f1",vt.elems[1],wt,at)~";");
				tmp~=".f0"; vt=vt.elems[0];
				from=stated=member=null;
				continue;
			}
			if(auto u=cast(UnionTy)o){
				string code=null;
				auto su=member?cast(UnionTy)unclassical(member):null;
				member=null;
				if(from&&su){
					UnionTy relabeled;
					if(auto found=unionWitness(from,su,relabeled,null,i?null:stated)) if(found.type&&found.freeIdentifiers.all!(id=>id.meaning!is null)){
						try code=exprAs(found,wt);
						catch(Exception){ code=null; } // (it mentions what is no longer there: see below)
						if(code&&relabeled.name) member=relabeled.cod.substitute(relabeled.name,found);
						else if(code) member=relabeled.cod;
					}
				}
				if(!code) code=witnessOf(u,u.cod,tmp,vt,wt,at);
				if(code){ line(local(w.getName,wt,true)~" = "~code~";"); continue; }
			}
			unsupported(at,"union witnesses ("~(o?o.toString():"?")~")");
		}
		return tmp;
	}
	static bool opensArray(OpenExp oe){
		if(oe.scalar||oe.witnesses.length!=1||!oe.opened.length) return false;
		return cast(ArrayTy)unclassical(oe.opened[0]) !is null;
	}
	// The witness of a union as the lengths of a value of a member say it:
	// `n` for a `𝔹^n`, a `!ℕ^(n+1)`, a `(!ℕ^n)^2` or a `!ℕ × !𝔹^n`.
	string witnessOf(UnionTy u,Expression type,string code,CTy ct,CTy wt,Expression at){
		type=unclassical(type);
		// (What a union inside binds is not known here.)
		while(auto inner=cast(UnionTy)type){
			if(inner.name==u.name) return null;
			if(ct.pair){ code~=".f0"; ct=ct.elems[0]; }
			type=unclassical(inner.cod);
		}
		auto z=CTy(K.big,0,true);
		bool named(Expression e){ auto id=cast(Identifier)e; return id&&id.id==u.name; }
		bool mentions(Expression e){ return e.freeIdentifiers.any!(id=>id.id==u.name); }
		if(auto vt=cast(VectorTy)type){
			string len;
			if(ct.kind==K.array) len=tiny(format("cast(long)(%s).length",code));
			else if(ct.kind==K.bits) len=format("Z(%sL)",ct.bits);
			else if(ct.kind==K.tuple) len=format("Z(%sL)",ct.elems.length);
			if(len){
				// The length says what the variable is where it is the
				// variable with numbers added and taken away that are known
				// here: `n`, `n + c`, `c + n`, `n sub c`.
				string solve(Expression e,string value){
					if(named(e)) return value;
					string known(Expression c){
						if(mentions(c)||!c.type) return null;
						// (Only variables of the program: a name that another union binds is not one, even if a variable is called the same.)
						if(!c.freeIdentifiers.all!(id=>id.meaning!is null)) return null;
						try return exprAs(c,z); catch(Exception){ return null; }
					}
					if(auto add=cast(AddExp)e){
						foreach(pair;[[add.e1,add.e2],[add.e2,add.e1]]) if(mentions(pair[0])) if(auto c=known(pair[1])) return solve(pair[0],format("slqNSub(%s,%s)",value,c));
					}else if(auto sub=cast(NSubExp)e){
						if(mentions(sub.e1)) if(auto c=known(sub.e2)) return solve(sub.e1,format("(%s+%s)",value,c));
					}
					return null;
				}
				if(auto n=solve(vt.num,len)) return coerce(n,z,wt,at);
			}
			// A component can say it too, if there is one.
			if(ct.kind==K.array&&mentions(vt.next)){
				auto inner=witnessOf(u,vt.next,format("slqAt(%s,0L)",code),ct.elems[0],wt,at);
				if(inner) return inner;
			}
			if(ct.kind==K.tuple&&ct.elems.length&&mentions(vt.next)){
				auto inner=witnessOf(u,vt.next,code~".f0",ct.elems[0],wt,at);
				if(inner) return inner;
			}
			return null;
		}
		if(auto tt=type.isTupleTy()){
			if(ct.kind!=K.tuple||ct.elems.length!=tt.length) return null;
			foreach(k;0..tt.length) if(mentions(tt[k])) if(auto inner=witnessOf(u,tt[k],format("%s.f%s",code,k),ct.elems[k],wt,at)) return inner;
			return null;
		}
		return null;
	}

	void stmt(Expression e){
		translating~=e;
		scope(exit){ translating.length-=1; translating.assumeSafeAppend(); }
		if(typeDefinition(e)) return;
		try{ if(branch&&kernel is null) bstmt(e); else sstmt(e); }
		catch(Exception x){
			// (What is told of a variable is told with the statement that it is in.)
			enum said="slq2d: unsupported: ";
			if(!x.msg.startsWith(said)||cast(Unsupported)x) throw x;
			{ import std.process: environment; if(environment.get("SLQ2D_SHOW","")=="throws") stderr.writeln(x); }
			unsupported(e,x.msg[said.length..$]~" in");
		}
	}
	// A definition of a variable that holds a type: nothing happens when the
	// program runs, as the type is what the definition says wherever the
	// variable is used (see `rtIn`). That takes a type whose parts can be
	// computed again and again: variables, numbers and arithmetic.
	bool typeDefinition(Expression e){
		Expression lhs,rhs;
		if(auto de=cast(DefineExp)e){ lhs=de.e1; rhs=de.e2; }
		else if(auto ae=cast(AssignExp)e){ lhs=ae.e1; rhs=ae.e2; }
		else if(auto fe=cast(ForgetExp)e){
			if(fe.val||!fe.var||!fe.var.type||!isTypeTy(fe.var.type)) return false;
			return cast(Identifier)fe.var !is null;
		}else return false;
		auto id=cast(Identifier)lhs;
		if(!id||!id.meaning||!rhs||!rhs.type||!isTypeTy(rhs.type)) return false;
		if(id.meaning.scope_&&cast(TopScope)id.meaning.scope_) return false;
		bool plain(Expression x){
			if(!x) return true;
			if(cast(Identifier)x||cast(LiteralExp)x) return true;
			if(auto ce=cast(CallExp)x){
				// (`uint[n]` and the like: a type that is made of a number.)
				auto cid=cast(Identifier)ce.e;
				if(!isType(ce)||!cid||!cast(DatDecl)cid.meaning) return false;
				return plain(ce.arg);
			}
			if(cast(LambdaExp)x||cast(FunctionDef)x||cast(LetExp)x||cast(IteExp)x) return false;
			foreach(c;x.components) if(!plain(c)) return false;
			return true;
		}
		// (A type that is made by a call, or with one in it, is computed
		// here for what computing it does. Where such a variable is then
		// used as a type, the type is not one that slq2d can lay out: that
		// is refused there.)
		// (The variable holds the type as a value, for where it is printed or given back.)
		auto tvt=CTy(K.tuple);
		tvt.typeVal=true;
		line(local(id.meaning.getName,tvt,true)~" = "~expr(rhs)~";");
		return true;
	}
	// A statement that stands for others, or that only fails: true if it was one.
	bool standsFor(Expression e){
		if(auto ls=loweredReverse(e)){
			untraced++;
			scope(exit) untraced--;
			foreach(x;ls) stmt(x);
			return true;
		}
		if(auto fe=cast(FailExp)e){
			line(format("slqFailAfter(%s,%s,%s);",dString(fe.said),dString(fe.message),siteCode(fe.loc,true)));
			failed=true;
			return true;
		}
		if(auto se=cast(SameExp)e){ sameInAll(se); return true; }
		return false;
	}
	// The value of the first row that gets here, against that of each.
	void sameInAll(SameExp se){
		if(!branch||kernel !is null) return; // (One basis state is all there is.)
		auto t=cty(ty(se.e),se.e);
		auto same=sameParts(se.as,t,"now","first");
		if(!same) return;
		auto tmp=freshLocal(t);
		kernelBlock((){
			kernelProbes=true;
			line("{ auto now = "~expr(se.e)~";");
			line(format("if(qProbing) %s = slqDup(now); else{ auto first = %s; if(%s!(%s)) slqFail\x02(%s,%s); } }",tmp,tmp,effect(cur)&8?"!qPhantom&&":"",same,
				dString("cannot convert quantum value to classical value when reversing a function call: the value differs between basis states"),siteCode(se.loc,false)));
		});
	}
	// Whether two values that are laid out as `t` are the same in what the type `as` has classical, as code: null if that is nothing.
	string sameParts(Expression as,CTy t,string a,string b){
		if(t.kind==K.fn||t.kind==K.sum) return null;
		if(!isQuantum(as)) return format("%s==%s",a,b);
		if(t.kind==K.bits){
			ulong bits=0;
			int at=0;
			bool rec(Expression x){
				if(auto tt=cast(TupleTy)x){ foreach(y;tt.types) if(!rec(y)) return false; return true; }
				if(auto vt=cast(VectorTy)x){
					auto n=vt.num.asIntegerConstant();
					if(!n) return false;
					foreach(i;0..to!size_t(n.get())) if(!rec(vt.next)) return false;
					return true;
				}
				if(at>=64) return false;
				if(!isQuantum(x)) bits|=1UL<<at;
				at++;
				return true;
			}
			if(!rec(as)||at!=t.bits) unsupported(null,"what is classical in "~as.toString()~", of a value of "~at.to!string~" qubits");
			return bits?format("((%s^%s)&0x%xL)==0",a,b,bits):null;
		}
		auto tt=cast(TupleTy)as;
		auto vt=cast(VectorTy)as;
		auto at=cast(ArrayTy)as;
		auto next=vt?vt.next:at?at.next:null;
		if(!tt&&!next||t.kind!=K.tuple&&t.kind!=K.array) return null;
		if(t.kind==K.array&&next){
			auto c=sameParts(next,t.elems[0],"x","y");
			return c?format("slqAllSame!((x,y)=>%s)(%s,%s)",c,a,b):null;
		}
		string[] all;
		foreach(i;0..tt?tt.length:t.elems.length){
			auto x=tt?tt.types[i]:next;
			auto c=t.kind==K.array?sameParts(x,t.elems[0],format("%s[%s]",a,i),format("%s[%s]",b,i)):
				i<t.elems.length?sameParts(x,t.elems[i],format("%s.f%s",a,i),format("%s.f%s",b,i)):null;
			if(c) all~="("~c~")";
		}
		return all.length?all.join("&&"):null;
	}
	// The statement just translated always fails: what follows it never runs,
	// and is not translated (it may use what was never defined). That holds
	// until the end of a block that need not run at all.
	bool failed;
	void statements(Expression[] ss){
		failed=false;
		if(!branch||kernel!is null){
			foreach(s;ss){ one(s); if(failed) break; }
			return;
		}
		// (In a function that works on a superposition: with what follows
		// each statement, for a `return` under a quantum condition.)
		auto outer=contRest;
		scope(exit) contRest=outer;
		void delegate()[] items;
		foreach(s;ss) items~=item(s);
		foreach(i,s;ss){
			contRest=new Cont(items[i+1..$],outer);
			one(s);
			if(failed) break;
		}
	}
	void one(Expression s){
		traced(s);
		scope(success) if(stillOut.length||takingOut) if(auto de=cast(DefineExp)s){ if(takingOut) stillOut~=takenBy(s); else putBack(de.e1); }
		if(branch&&kernel is null){
			if(auto ie=cast(IteExp)s) if(mask=="null"&&isQuantum(ty(ie.cond))&&returnsInside(ie)&&(contOK||retBlocks.length)){
				// (What followed is translated in its blocks, if there is anything that follows and it is known.)
				if(contOK&&!saidTwice(ie)||alwaysReturns(ie)){ returningIte(ie,contOK?contRest:null); failed=true; return; }
				auto ok=contOK;
				contOK=false;
				scope(exit) contOK=ok;
				waitingReturn(ie);
				return;
			}
			// (What follows a statement inside a loop is not a list of statements.)
			if(cast(ForExp)s||cast(WhileExp)s||cast(DoWhileExp)s||cast(RepeatExp)s||cast(WithExp)s){
				auto ok=contOK;
				contOK=false;
				scope(exit) contOK=ok;
				stmt(s);
				return;
			}
		}
		stmt(s);
		// A definition, an update or a call of the type ⊥ does not end:
		// the types of what follows are those of code that never runs.
		// Nor does a `return` go on to what follows it.
		if(!failed&&s.type&&cast(BottomTy)unclassical(s.type)&&(cast(DefineExp)s||cast(AAssignExp)s||cast(CallExp)s||cast(AssertExp)s||cast(ReturnExp)s)) failed=true;
	}
	// ---- A return under a quantum condition ----
	// In the simulator a `return` takes the basis states that got to it out
	// of the state, and the function goes on with the others (with none, if
	// there are none: what is classical in what follows runs all the same).
	// Here, in a function that works on a superposition, the blocks of such a
	// condition run on states of their own anyway, so what follows the
	// condition, up to the end of the function, is translated inside each
	// block that does not return: the rows of that block go on with it. A
	// `return` in such a block puts its value into what holds the result for
	// both blocks, ends what the function still has, and leaves the block;
	// after both blocks the function gives back what holds the result. This
	// needs what follows to be a list of statements, see `waitingReturn`
	// for the others.
	static class Cont{
		void delegate()[] items;
		Cont next;
		this(void delegate()[] items,Cont next){ this.items=items; this.next=next; }
	}
	Cont contRest;         // what follows the statement being translated, up to the end of the function
	bool contOK=true;      // (that is known)
	// A block that a `return` leaves.
	static class RetBlock{
		string label;
		int apart;      // how many states apart there were inside it
		string flag;    // what says afterwards that a `return` was reached in it (see `waitingReturn`)
		string first;   // the second block of such a condition: what says that the first one returned;
		RetBlock outer; // then a `return` here is one of the block around
		this(string label,int apart,string flag=null,string first=null,RetBlock outer=null){ this.label=label; this.apart=apart; this.flag=flag; this.first=first; this.outer=outer; }
	}
	RetBlock[] retBlocks;  // those being translated, innermost last
	string retHolder;      // what holds the result for them
	int retCounter;
	void delegate() item(Expression s){ return (){ one(s); }; }
	void runCont(Cont k){
		auto saved=contRest;
		scope(exit) contRest=saved;
		for(auto node=k;node;node=node.next) foreach(i,d;node.items){
			contRest=new Cont(node.items[i+1..$],node.next);
			d();
			if(failed) return;
		}
	}
	bool returnsInside(Expression e){
		bool found=false;
		walk(e,(x){ if(cast(ReturnExp)x) found=true; });
		return found;
	}
	void makeHolder(){
		if(retQuantum&&givesColumn(curRet)){ retHolder=format("qret%s",retCounter++); columns[retHolder]="local"; }
		else if(retQuantum){ retHolder=format("qrt%s",retCounter++); trees[retHolder]=qrep(curRet); treeDefined[retHolder]=true; }
		else if(curRet.kind==K.tuple&&!curRet.elems.length&&!curRet.typeVal) retHolder="";
		else retHolder=freshLocal(curRet);
	}
	void returnHeld(){
		auto h=retHolder;
		retHolder=null;
		if(retQuantum&&givesColumn(curRet)) line(format("{ auto r = %s; %s = qNew(); return r; }",h,h));
		else if(retQuantum) line(format("return qTake(%s);",h));
		else if(h.length) line("return "~h~";");
		else line("return "~curRet.cname()~"();");
	}
	void returningIte(IteExp ie,Cont rest){
		immutable outermost=retBlocks.length==0;
		if(outermost) makeHolder();
		immutable id=retCounter++;
		// (What follows is translated once per block: what was lifted for the one is not there for the other.)
		auto wasLifted=lifted.dup, wasPerformed=performed.dup;
		auto wasMoved=moved.dup;
		void block(CompoundExp c,string label){
			lifted=wasLifted.dup; performed=wasPerformed.dup; moved=wasMoved.dup;
			line(label~": do {"); indent++;
			retBlocks~=new RetBlock(label,apart);
			failed=false;
			if(c){
				auto saved=contRest;
				contRest=new Cont([(){ closeScope(c.blscope_); }],rest);
				bcompound(c);
				contRest=saved;
				if(!failed) closeScope(c.blscope_);
			}
			if(!failed) runCont(rest);
			if(!failed) line("break "~label~";");
			retBlocks=retBlocks[0..$-1];
			indent--; line("} while(false);");
			failed=false;
		}
		apartBlocks(ie.cond,(){ block(ie.then,format("R%st",id)); },(){ block(ie.othw,format("R%se",id)); },ie.then);
		lifted=wasLifted; performed=wasPerformed;
		if(!outermost){ leave(retBlocks[$-1]); return; }
		returnHeld();
	}
	// Such a condition inside a loop: what follows it is not a list of
	// statements. The rows that returned wait, as a state of their own, with
	// what they returned, while the function goes on with the others, round
	// after round; when it returns for those, all of them are one state again
	// (see `qSetAside` and `qRejoin` in the runtime). Which of the blocks
	// returned can depend on what is classical in them.
	void waitingReturn(IteExp ie){
		string where;
		auto c=condColumn(ie.cond,where);
		immutable id=apartCounter++;
		immutable mayT=returnsInside(ie.then), mayE=ie.othw&&returnsInside(ie.othw);
		auto rt=mayT?format("rt%s",id):"false", re=mayE?format("re%s",id):"false";
		if(mayT){ locals[rt]="bool "~rt~";"; line(rt~" = false;"); }
		if(mayE){ locals[re]="bool "~re~";"; line(re~" = false;"); }
		// What is classical starts in the second block as in the first, and goes on as the block that goes on left it.
		string save, restore, after, back;
		bool[string] seen;
		foreach(k,b;[ie.then,ie.othw]) if(b) foreach(i,kt;assignedIn(b)){
			if(kt[0] in seen) continue;
			seen[kt[0]]=true;
			auto was=format("c%s_%s_%s",id,k,i), left=format("d%s_%s_%s",id,k,i);
			locals[was]=kt[1]~" "~was~";"; locals[left]=kt[1]~" "~left~";";
			if(k==0){ save~=format("%s = slqDup(%s); ",was,kt[0]); restore~=format("%s = %s; ",kt[0],was); }
			after~=format("%s = slqDup(%s); ",left,kt[0]); back~=format("%s = %s; ",kt[0],left);
		}
		if(save.length) line(save.stripRight);
		immutable atFork=lines.length;
		line("qFork("~c~","~where~");");
		apart++;
		rebinds~=(bool[string]).init;
		void block(CompoundExp b,RetBlock rb){
			line(rb.label~": do {"); indent++;
			retBlocks~=rb;
			failed=false;
			if(b){ bcompound(b); if(!failed) closeScope(b.blscope_); }
			retBlocks=retBlocks[0..$-1];
			indent--; line("} while(false);");
		}
		auto held=turns();
		block(ie.then,new RetBlock(format("W%st",id),apart,mayT?rt:null));
		nextTurn(held);
		failed=false;
		scope(exit){ endTurns(held); failed=false; }
		if(after.length&&mayE) line(after.stripRight);
		if(restore.length) line(restore.stripRight);
		immutable atElse=lines.length;
		string aside=retQuantum?givesColumn(curRet)?format("qSetAside(qWaiting,%s); %s = qNew();",retHolder,retHolder):format("qSetAside(qWaiting,qTake(%s));",retHolder):"qSetAside(qWaiting,0);";
		line(mayT?format("if(%s){ %s } else qOther();",rt,aside):"qOther();");
		block(ie.othw,new RetBlock(format("W%se",id),apart,mayE?re:null,mayT?rt:null,retBlocks[$-1]));
		apart--;
		auto names=rebinds[$-1].keys.sort().release;
		rebinds=rebinds[0..$-1];
		string before, between, pairs, first;
		foreach(k;names){
			if(k==retHolder) continue;
			auto was=format("s%s%s",id,k), one=format("u%s%s",id,k);
			auto type=trees.get(k,"Col");
			locals[was]=type~" "~was~";"; locals[one]=type~" "~one~";";
			before~=format("%s = qSnap(%s); ",was,k);
			between~=format("%s = %s; %s = qSnap(%s); ",one,k,k,was);
			pairs~=format("qPairAll(%s,%s); ",one,k);
			first~=format("%s = %s; ",k,one);
		}
		if(before.length) lines[atFork]=lines[atFork][0..$-lines[atFork].stripLeft.length]~before~lines[atFork].stripLeft;
		if(between.length) lines[atElse]=lines[atElse][0..$-lines[atElse].stripLeft.length]~between~lines[atElse].stripLeft;
		// (The rows that go on: of the second block, if the first returned; of the first, if the second did; else of both.)
		if(mayE) line(format("if(%s){ %s %s%s}",re,aside,first,back));
		auto join=first.length?format("%sif(!qUnfork()){ %s}",pairs,first):"qUnfork();";
		if(mayT&&mayE) line(format("else if(!%s){ %s }",rt,join));
		else if(mayE) line("else{ "~join~" }");
		else line(format("if(!%s){ %s }",rt,join));
	}
	// Whether what follows a condition would be translated in both of its
	// blocks, in a function that can print something: what it prints is
	// printed once in the simulator, for all rows that go on.
	bool saidTwice(IteExp ie){ return (effect(cur)&12)!=0&&!alwaysReturns(ie.then)&&!(ie.othw&&alwaysReturns(ie.othw)); }
	// Whether every way through a block returns, or fails.
	static bool alwaysReturns(Expression e){
		if(!e) return false;
		if(cast(ReturnExp)e) return true;
		if(auto ce=cast(CompoundExp)e) return ce.s.any!(x=>alwaysReturns(x));
		if(auto ie=cast(IteExp)e) return ie.othw&&alwaysReturns(ie.then)&&alwaysReturns(ie.othw);
		return e.type&&cast(BottomTy)unclassical(e.type)&&!cast(LiteralExp)e;
	}
	// Whether a function needs that.
	bool hasWaitingReturn(Expression body_){
		bool found=false;
		void look(Expression e,bool inLoop){
			if(!e||found||cast(FunctionDef)e||cast(LambdaExp)e) return;
			if(auto ie=cast(IteExp)e) if(isQuantum(ty(ie.cond))&&returnsInside(ie)&&(inLoop||saidTwice(ie))){ found=true; return; }
			if(cast(ForExp)e||cast(WhileExp)e||cast(DoWhileExp)e||cast(RepeatExp)e) inLoop=true;
			if(auto we=cast(WithExp)e){ look(we.trans,inLoop); look(we.bdy,inLoop); look(we.itrans,inLoop); return; }
			foreach(x;e.components) look(x,inLoop);
		}
		look(body_,false);
		return found;
	}
	// What a `return` in a block does once the value is in what holds the result.
	void leave(RetBlock b){
		if(b.first.length){
			line("if("~b.first~"){"); indent++;
			leave(b.outer);
			indent--; line("}");
		}
		if(b.flag.length) line(b.flag~" = true;");
		line("break "~b.label~";");
	}
	// A `return` in a block of such a condition: `giveBack` has put the
	// value into what holds the result; what the function still has ends.
	void leaveBlock(ReturnExp re){
		foreach(d;re.forgottenVars) if(auto key=declColumn(d)) if(key!=retHolder) line(ended(key));
		foreach(k;columns.keys.sort()) if(k!=retHolder&&columns[k]=="local") line(format("if(%s.isLive) %s.live=false;",k,k));
		foreach(k;trees.keys.sort()) if(k!=retHolder&&k !in lent){ line("qDrop("~k~");"); rebound(k); }
		if(tracing&&!apart) tracedReturn();
		leave(retBlocks[$-1]);
		failed=true;
	}
	// A value at the top level of a statement: effects inside it come first.
	string texpr(Expression e){ lift(e); return expr(e); }
	// A condition as a truth value. (One of the type ⊥ fails before it is asked.)
	string truth(string code,Expression e){
		return e&&e.type&&cty(ty(e),e).never?"slqNever!(long)("~code~")":code;
	}
	// The statements of a branch or a loop body, then the conversions at its end.
	void block(CompoundExp c){
		if(!c) return;
		if(branch&&kernel is null){
			auto saved=contRest;
			contRest=new Cont([(){ closeScope(c.blscope_); }],saved);
			bcompound(c);
			contRest=saved;
		}else statements(c.s);
		if(!failed) closeScope(c.blscope_);
	}
	void bcompound(CompoundExp ce){
		if(ce.blscope_) foreach(d;ce.blscope_.forgottenVarsOnEntry) if(auto key=declColumn(d)){ line(ended(key)); line("qCheckDistinct();"); }
		void end(){ if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(auto key=declColumn(d)){ line(ended(key)); line("qCheckDistinct();"); } }
		auto saved=contRest;
		contRest=new Cont([&end],saved);
		statements(ce.s);
		contRest=saved;
		if(failed) return;
		end();
	}
	// A classical assertion in a branch of a quantum condition is performed
	// whether or not any basis state takes the branch, as in the simulator:
	// here, ahead of the conditional.
	bool[void*] performed;
	// False, and nothing done, if an assertion is on values that are defined
	// under the condition: then the blocks have to run as they stand.
	bool hoistAsserts(IteExp ie,bool perform=true){
		if(perform&&!hoistAsserts(ie,false)) return false; // (first only looked at)
		bool[string] local;
		void defs(Expression e){
			walk(e,(x){ if(auto de=cast(DefineExp)x) walk(de.e1,(y){ if(auto id=cast(Identifier)y) if(id.meaning) local[id.meaning.getName]=true; }); });
		}
		defs(ie.then); defs(ie.othw);
		bool fine=true;
		void visit(Expression e){
			if(!e) return;
			// (What follows a statement that can return is only reached by
			// what did not return: nothing, after a `return` under a
			// classical condition, and then the simulator skips it.)
			if(auto ce=cast(CompoundExp)e){ foreach(x;ce.s){ visit(x); if(returnsInside(x)) break; } return; }
			if(auto inner=cast(IteExp)e){ if(isQuantum(ty(inner.cond))){ visit(inner.then); visit(inner.othw); } return; }
			auto ae=cast(AssertExp)e;
			if(!ae||cast(void*)ae in performed) return;
			bool quantum=false, dependent=false;
			walk(ae.e,(x){
				auto id=cast(Identifier)x;
				if(!id||!id.meaning||cast(FunctionDef)id.meaning) return;
				if(isQuantum(ty(x))) quantum=true;
				if(id.meaning.getName in local) dependent=true;
			});
			if(quantum) return;
			if(dependent){ fine=false; return; }
			if(!perform) return;
			sstmt(ae);
			performed[cast(void*)ae]=true;
		}
		visit(ie.then); visit(ie.othw);
		return fine;
	}
	// `x op= y` is `x = x op y` in the type that x has afterwards.
	void opAssign(Expression e,ABinaryExp ce,string op){
		auto id=cast(Identifier)ce.e1;
		if(!id||!id.meaning) unsupported(e,"compound assignment target");
		// `r+=n` can retype a classical variable (a `!𝔹` becomes a `!ℕ`). The
		// result has the type of the variable's new declaration, which the
		// frontend records on the assignment; this node has the old one.
		Expression newType=ty(ce.e1);
		if(auto aa=cast(AAssignExp)ce) foreach(r;aa.replacements) if(r.previous is id.meaning) if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) newType=vty(nd);
		auto t=cty(newType,ce.e1),old=cty(ty(ce.e1),ce.e1),tr=cty(ty(ce.e2),ce.e2);
		auto name=id.meaning.getName;
		bool q=isQuantum(newType);
		if(!q&&!ownWrite(name,old)) unsupported(e,"classical variable updated by a statement that runs once per branch");
		auto cur=readLocal(name,old,isQuantum(ty(ce.e1)));
		auto rhs=texpr(ce.e2);
		auto z=CTy(K.big,0,true);
		string value;
		if(op=="slqFdiv"||op=="slqFmod"){
			if(wordly(t,ce.e1,old,ce.e2,tr)) value=wordDivmod(op,t,old,tr,cur,tr.word()?rhs:wordOperand(ce.e2,tr),ce.e1,ce.e2);
			else{
				auto m=meet(old,tr,e);
				if(m.word()) m=z;
				value=coerce(format("%s(%s,%s)",op,coerce(cur,old,m,e),coerce(rhs,tr,m,e)),op=="slqFdiv"?z:m,t,e);
			}
		}else if(op=="slqPow"&&t.kind==K.scalar&&t.bits==1&&!t.signed&&tr.integral()){
			// (As in `power`.)
			value=format("(cast(long)((%s)!=0||(%s)==Z(0)))",coerce(cur,old,t,e),coerce(rhs,tr,z,e));
		}else if(op=="slqPow"){
			if(!tr.integral()&&t.kind!=K.real_) unsupported(e,"power with these types");
			if(t.kind==K.cplx&&!tr.integral()) unsupported(e,"power with these types");
			if(!tr.integral()&&t.kind==K.real_&&old.kind==K.scalar&&old.bits==1&&!old.signed) value=format("slqPowBit(%s,%s)",cur,coerce(rhs,tr,t,e));
			else value=format("slqPow(%s,%s)",coerce(cur,old,t,e),coerce(rhs,tr,tr.integral()?z:t,e));
			if(t.word()) unsupported(e,"power on a fixed-width integer");
		}else if(op=="slqNSub"&&t.kind==K.scalar){
			// Whether the result is negative is a question about the values, as for `sub`.
			if(old.word()&&tr.word()) value=wrap(t,format("%s(%s,%s)",u64(old)||u64(tr)?"slqNSubU":"slqNSub",cur,rhs));
			else value=coerce(format("slqNSub(%s,%s)",coerce(cur,old,z,e),coerce(rhs,tr,z,e)),z,t,e);
		}else if(t.kind==K.scalar){
			value=wrap(t,format("%s(%s,%s)",op,old.word()?cur:coerce(cur,old,t,e),tr.word()?rhs:coerce(rhs,tr,t,e)));
		}else if(t.kind==K.wide){
			value=norm(t,format("%s(%s,%s)",op,coerce(cur,old,z,e),coerce(rhs,tr,z,e)),e);
		}else if(t.kind==K.big||t.kind==K.rat||t.kind==K.real_||t.kind==K.cplx||t.kind==K.mod){
			value=arith(op,t,coerce(cur,old,t,e),coerce(rhs,tr,t,e));
		}else unsupported(e,"compound assignment on this type");
		writeLocal(name,t,q,value);
	}
	void logicAssign(Expression e,ABinaryExp ce,string op,int when){
		immutable choice=when&&ty(ce.e1).isClassical();
		if(!choice&&cast(Identifier)ce.e1){ opAssign(e,ce,op); return; }
		auto ta=cty(ty(ce.e1),ce.e1), tb=cty(ty(ce.e2),ce.e2);
		if(!ta.word()||!tb.word()) unsupported(e,"assignment of a truth value to this type");
		auto cur=freshLocal(ta);
		line(cur~" = "~expr(ce.e1)~";");
		auto aa=cast(AAssignExp)ce;
		auto saved=replaced;
		replaced=null;
		if(aa) foreach(r;aa.replacements) replaced[r.previous]=r.new_;
		scope(exit) replaced=saved;
		if(!choice){ assign(ce.e1,format("%s(%s,%s)",op,cur,expr(ce.e2)),ta,true); return; }
		if(branch&&(mentionsQuantum(e)||makesQuantum(e))){
			// (The component can be one of a quantum variable from here on, whatever decides: see also `choiceAssign`.)
			auto v=freshLocal(tb);
			line("if ("~(when==1?"!":"")~"("~cur~" != 0)) {"); indent++;
			line(v~" = "~expr(ce.e2)~";");
			indent--; line("} else "~v~" = "~cur~";");
			assign(ce.e1,v,tb,true);
			return;
		}
		line("if ("~(when==1?"!":"")~"("~cur~" != 0)) {"); indent++;
		assign(ce.e1,texpr(ce.e2),tb,true);
		indent--; line("}");
	}
	// Whether what is forgotten is not the value that it is forgotten as. A
	// function is forgotten as a function by what the two hold, as in the
	// simulator: name by name if they hold the same names, else in order.
	bool[void*] byComponent; // those that the simulator goes through component by component also where everything is classical
	string forgotten(ForgetExp fe){
		auto t=cty(ty(fe.var),fe.var);
		if(isFunTy(ty(fe.var))){
			auto sa=shapeOf(fe.var),sb=shapeOf(fe.val);
			if(!sa||!sb) unsupported(fe,"forget of a function that is not known where it is forgotten");
			if(!sa.isSet&&!fieldsOf(sa).length) return "false";
			if(sa !is sb||severalIn(sa)){
				auto a=freshLocal(fnTy(sa)), b=freshLocal(fnTy(sb));
				line(a~" = "~expr(fe.var)~";");
				line(b~" = "~expr(fe.val)~";");
				if(severalIn(sa)||severalIn(sb)) return format("%s(%s,%s)",differs(sa,sb,fe),a,b);
				return heldDiffer(a,sa,b,sb,fe);
			}
		}
		string a,b; both(a,b,expr(fe.var),exprAs(fe.val,t));
		// (The simulator goes through what is quantum component by component, and looks at the lengths of arrays first.)
		if((isQuantum(ty(fe.var))||cast(void*)fe in byComponent)&&(t.kind==K.array||t.kind==K.tuple&&!t.typeVal&&t.elems.any!(x=>x.kind==K.array))){
			auto x=freshLocal(t), y=freshLocal(t);
			// (A `const` parameter that is an array is a view of one that cannot be written; these are only looked at.)
			string held(string v){ return t.kind==K.array?"cast("~t.cname()~")("~v~")":v; }
			line(x~" = "~held(a)~"; "~y~" = "~held(b)~";");
			line(format("slqSameLengths(%s,%s,%s);",x,y,siteCode(fe.loc,true)));
			a=x; b=y;
		}
		return "("~a~" != "~b~")";
	}
	// Whether a function is one of several, or holds one that is.
	bool severalIn(Shape s){
		bool[int] seen;
		bool look(Shape s){
			if(s.isSet) return true;
			if(s.id in seen) return false;
			seen[s.id]=true;
			return fieldsOf(s).any!(f=>f.t.kind==K.fn&&look(shapeList[f.t.fn]));
		}
		return look(s);
	}
	// The same where one of them is one of several, or holds one that is: a
	// function of the program, as such functions can hold one another.
	string differs(Shape a,Shape b,Expression at){
		fieldsOf(a); fieldsOf(b);
		auto name=format("slqDiffer%s_%s",a.id,b.id);
		if(name in widenings) return name;
		widenings[name]="";
		string code;
		if(a.isSet||b.isSet){
			auto set=a.isSet?a:b;
			code=format("switch(%s.tag){",a.isSet?"a":"b");
			foreach(i,x;set.alts){
				if(a.isSet) code~=format(" case %s: return %s(%s,b);",i,differs(x,b,at),altOf(a,"a",i));
				else code~=format(" case %s: return %s(a,%s);",i,differs(a,x,at),altOf(b,"b",i));
			}
			code~=" default: assert(0); }";
		}else{
			auto fa=fieldsOf(a), fb=fieldsOf(b);
			size_t[2][] pairs;
			enum bad="slqFail(\"incompatible values for closure forget\"); assert(0);";
			if(!heldPairs(a,b,pairs)) code=bad;
			string[] conds;
			foreach(p;pairs){
				auto x=fa[p[0]], y=fb[p[1]];
				auto ca=format("a.f%s",p[0]), cb=format("b.f%s",p[1]);
				if(x.t.kind==K.fn&&y.t.kind==K.fn) conds~=format("%s(%s,%s)",differs(shapeList[x.t.fn],shapeList[y.t.fn],at),ca,cb);
				else if(x.t.key()==y.t.key()) conds~=format("%s != %s",ca,cb);
				else if((x.t.kind==K.fn)!=(y.t.kind==K.fn)) code=bad;
				else unsupported(at,"forget of functions that hold values that are laid out differently");
			}
			if(!code) code="return "~(conds.length?conds.join(" || "):"false")~";";
		}
		widenings[name]=format("bool %s(C%s a,C%s b){ %s }",name,a.id,b.id,code);
		return name;
	}
	string heldDiffer(string a,Shape sa,string b,Shape sb,Expression at){
		auto fa=fieldsOf(sa), fb=fieldsOf(sb);
		size_t[2][] pairs;
		if(!heldPairs(sa,sb,pairs)){ line("slqFail(\"incompatible values for closure forget\");"); return "false"; }
		if(!pairs.length) return "false";
		string[] conds;
		foreach(p;pairs){
			auto x=fa[p[0]], y=fb[p[1]];
			auto ca=format("%s.f%s",a,p[0]), cb=format("%s.f%s",b,p[1]);
			if((x.t.kind==K.fn)!=(y.t.kind==K.fn)){ line("slqFail(\"incompatible values for closure forget\");"); return "false"; }
			if(x.t.kind==K.fn&&x.t.fn!=y.t.fn) conds~=heldDiffer(ca,shapeList[x.t.fn],cb,shapeList[y.t.fn],at);
			else conds~=format("%s != %s",ca,coerce(cb,y.t,x.t,at));
		}
		return "("~conds.join(" || ")~")";
	}
	// Which of the things that two functions hold are held against each
	// other: those of the same name if the two hold the same names, else one
	// after the other. False if the simulator finds nothing to compare them
	// by. What takes no space here (a type, a function that holds nothing)
	// counts as something that a function holds.
	bool heldPairs(Shape a,Shape b,ref size_t[2][] pairs){
		auto fa=fieldsOf(a), fb=fieldsOf(b);
		auto da=contextDecls(a.fd), db=contextDecls(b.fd);
		if(!da.length) return true;
		if(da.length!=db.length) return false;
		immutable byName=da.all!(x=>db.canFind!(y=>y.getName==x.getName));
		foreach(i,x;da){
			auto y=db[i];
			if(byName) foreach(z;db) if(z.getName==x.getName) y=z;
			immutable k=fa.countUntil!(f=>f.d.getName==x.getName), l=fb.countUntil!(f=>f.d.getName==y.getName);
			// (A function that holds nothing is forgotten as any function.)
			if(k<0) continue;
			if(l<0) return false;
			pairs~=[cast(size_t)k,cast(size_t)l];
		}
		return true;
	}
	// `(a,b) := (b,a)` for two components: they change places, row by row if
	// an index or what they are components of is quantum. As in the
	// simulator, the two that are read are the ones on the right.
	Expression[2] swapped(DefineExp de){
		auto l=cast(TupleExp)unwrap(de.e1), r=cast(TupleExp)unwrap(de.e2);
		if(!l||!r||l.e.length!=2||r.e.length!=2) unsupported(de,"swap");
		Expression[2] x=[unwrap(r.e[0]),unwrap(r.e[1])];
		foreach(y;x) if(!cast(IndexExp)y) unsupported(de,"swap of what is not a component");
		return x;
	}
	void swapStmt(DefineExp de){
		auto x=swapped(de);
		translating~=x[0];
		scope(exit){ translating.length-=1; translating.assumeSafeAppend(); }
		auto a=cast(IndexExp)x[0], b=cast(IndexExp)x[1];
		auto ta=cty(ty(a.e),a.e), tb=cty(ty(b.e),b.e);
		// Two bits of one word, or of one integer of a width that is computed.
		static bool same(Expression p,Expression q){
			auto i=cast(Identifier)p, j=cast(Identifier)q;
			return i&&j&&i.meaning&&i.meaning is j.meaning;
		}
		// What the variable is laid out as stays, or the swap gives it another type.
		static Identifier baseOf(Expression x){
			for(;;){
				if(auto ie=cast(IndexExp)x) x=ie.e;
				else if(auto se=cast(SliceExp)x) x=se.e;
				else break;
			}
			return cast(Identifier)x;
		}
		auto l=cast(TupleExp)unwrap(de.e1);
		auto lb=baseOf(unwrap(l.e[0])), rb=baseOf(x[0]);
		immutable stays=lb&&rb&&lb.type&&rb.type&&cty(ty(lb),lb).key()==cty(ty(rb),rb).key()&&isQuantum(ty(lb))==isQuantum(ty(rb));
		if((ta.word()||ta.kind==K.wide)&&ta.key()==tb.key()&&same(a.e,b.e)&&stays){
			auto id=cast(Identifier)a.e;
			immutable q=isQuantum(ty(a.e));
			auto name=id.meaning.getName;
			if(!(q&&branch)&&!ownWrite(name,ta)) unsupported(de,"classical value written by a statement that runs once per branch");
			// (A classical vector whose components change places by quantum
			// indices is a quantum variable from here on, as with a component
			// that is given a quantum value.)
			if(branch&&q&&(ta.kind==K.wide?name !in quantumBorn:!turnsQuantum(name,ta))) unsupported(de,"classical value that a swap turns quantum");
			string i,j; both(i,j,expr(a.a),expr(b.a));
			if(ta.kind==K.wide){
				writeLocal(name,ta,q,format("slqSwapBitsZ(%s,%s,%s,%s,%s)",readLocal(name,ta,q),i,j,widthCode(ta,de),ta.signed));
				return;
			}
			auto base=local(name,ta,false,q);
			writes(a.e);
			line(format("%s = %s;",base,wrap(ta,format("slqSwapBits(%s,%s,%s,%s)",base,i,j,ta.bits)))); // (one of them can be the sign)
			return;
		}
		auto t0=cty(ty(x[0]),x[0]), t1=cty(ty(x[1]),x[1]);
		if(stays&&t0.key()==t1.key()&&ta.kind!=K.bits&&tb.kind!=K.bits&&!ta.word()&&!tb.word()&&ta.kind!=K.wide&&tb.kind!=K.wide){
			auto pa=place(a), pb=place(b);
			if(pa&&pb){ line(format("slqSwap(%s,%s);",pa,pb)); return; }
		}
		// Otherwise both are read, and each is written where the other was,
		// in what the variable is from here on: a variable whose components
		// are laid out differently gets another type by the swap.
		// (Both are written right away, so nothing is taken out: they may be the same component.)
		auto v0=freshLocal(t0), v1=freshLocal(t1);
		keptReads++;
		line(v0~" = slqDup("~expr(x[0])~");");
		line(v1~" = slqDup("~expr(x[1])~");");
		keptReads--;
		if(lb&&rb&&lb.type&&rb.type) priorType[cast(void*)lb]=ty(rb);
		assign(unwrap(l.e[0]),v0,t0,true);
		assign(unwrap(l.e[1]),v1,t1,true);
	}
	void bswap(DefineExp de){
		auto x=swapped(de);
		lift(de.e2);
		if(!mentionsQuantum(de)){ swapStmt(de); return; }
		// (The places are those that are read: what is on the left is not computed again.)
		if(!rowwise(de.e2)) unsupported(de,"swap on a superposition");
		auto a=cast(IndexExp)x[0], b=cast(IndexExp)x[1];
		// Two components of one array at places that are the same in every
		// row: what holds them changes places, and no row is touched.
		auto ia=cast(Identifier)a.e, ib=cast(Identifier)b.e;
		if(ia&&ib&&ia.meaning&&ia.meaning is ib.meaning&&isTree(a.e)&&cty(ty(a.e),a.e).kind==K.array&&!mentionsQuantum(a.a)&&!mentionsQuantum(b.a)){
			auto t=cty(ty(a.e),a.e);
			auto var=treeOf(a.e);
			turned(var,ia.meaning.getName,t);
			auto i=freshLocal(CTy(K.big,0,true)), j=freshLocal(CTy(K.big,0,true));
			line(i~" = "~exprAs(a.a,CTy(K.big,0,true))~"; "~j~" = "~exprAs(b.a,CTy(K.big,0,true))~";");
			line(format("slqSwap(slqRef(%s,%s),slqRef(%s,%s));",var,i,var,j));
			flags(de);
			return;
		}
		hoistClassical(de.e2);
		kernelBlock((){ swapStmt(de); });
		flags(de);
	}
	// A classical array or tuple that is a quantum variable from here on,
	// with what it held in every row, if nothing holds it as one yet.
	void turned(string var,string name,CTy t){
		auto key=slotKey(name,t);
		if(key !in locals) return;
		line(format("if(qUnset(%s)){ %s = qOf!(%s)(%s); }",var,var,trees[var],key));
		rebound(var);
	}
	// An update whose value, or whose variable, has the type ⊥: the value is
	// computed, which fails; there is nothing to update.
	bool neverUpdate(Expression e){
		auto aa=cast(AAssignExp)e;
		if(!aa||cast(AssignExp)e&&!never(aa.e1)) return false;
		if(!never(aa.e2)&&!never(aa.e1)) return false;
		if(aa.e2.type&&(never(aa.e2)||!isTypeTy(ty(aa.e2)))) line("cast(void)("~texpr(aa.e2)~");");
		// (What follows does not run; the variable is there for it, as what it would be.)
		if(auto id=cast(Identifier)aa.e1) if(id.meaning){
			Expression newType=ty(aa.e1);
			foreach(r;aa.replacements) if(r.previous is id.meaning) if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) newType=rt(nd.vtype);
			auto t=cty(newType,aa.e1);
			void write(){ writeLocal(id.meaning.getName,t,isQuantum(newType),t.cname()~".init"); }
			if(t.kind==K.tuple&&!t.elems.length&&!t.typeVal) return true;
			if(branch&&kernel is null&&isQuantum(newType)) kernelBlock(&write); else write();
		}
		return true;
	}
	// The type that a variable's value was made with, where that is known: the type of what the
	// variable was defined as, in the statements one after another since then. An assignment to
	// a component can give the variable another type, but in the simulator the value keeps the
	// type that it was made with, and what a function holds is printed by that. (Not followed
	// through conditions and loops; there a value is printed by the type of its variable.)
	Expression[string] madeAs;
	static bool branches(Expression st){ return cast(IteExp)st||cast(ForExp)st||cast(WhileExp)st||cast(DoWhileExp)st||cast(RepeatExp)st; }
	void noteMade(Expression st){
		if(branches(st)){ madeAs=null; return; }
		void forget(Expression lhs){
			if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) forget(x); return; }
			if(auto id=cast(Identifier)bare(lhs)) if(id.meaning) madeAs.remove(id.meaning.getName);
		}
		if(auto de=cast(DefineExp)st){
			auto id=cast(Identifier)de.e1;
			if(!id||!id.meaning||de.isSwap||!de.e2.type||de.witnesses.length||branch&&(kernel !is null||isQuantum(ty(id)))){ forget(de.e1); return; }
			auto src=cast(Identifier)de.e2;
			if(src&&src.meaning) if(auto m=src.meaning.getName in madeAs){ madeAs[id.meaning.getName]=*m; return; }
			madeAs[id.meaning.getName]=ty(de.e2);
			return;
		}
		if(auto ae=cast(AAssignExp)st) forget(ae.e1);
	}
	void repeatLoop(RepeatExp re,scope void delegate() emitBody){
		auto n=format("t%s",tmpCounter++),i=format("t%s",tmpCounter++);
		locals[n]="long "~n~";"; locals[i]="long "~i~";";
		line(n~" = ("~coerce(texpr(re.num),cty(ty(re.num),re.num),CTy(K.big,0,true),re)~").toLong();");
		loopEntry(re.bdy);
		line(format("for (%s = 0; %s < %s; %s++) {",i,i,n,i)); indent++;
		tracedRound("repetition: ",tiny(i~"+1"));
		auto left=openRounds;
		scope(exit) openRounds=left;
		if(tracing) openRounds~=(){ tracedLeft(format("%s++",i),format("%s < %s",i,n),"repetition: ",tiny(i~"+1")); };
		emitBody(); indent--;
		failed=false;
		line("}");
	}
	void forLoop(ForExp fe,scope void delegate() emitBody){
		Expression e=fe;
		auto r=fe.aggr.isRange();
		if(!r||!r.left||!r.right||!fe.var) unsupported(e,"loop form");
		auto z=CTy(K.big,0,true);
		auto rounds=rangeLoop(fe,(Expression x)=>coerce(texpr(x),cty(ty(x),x),z,e),(){ loopEntry(fe.bdy); });
		auto vt=fe.loopVar&&fe.loopVar.vtype?cty(vty(fe.loopVar),e):z;
		// (The variable of a loop inside a per-row statement is that statement's own,
		// also where the function has a variable of that name.)
		declaring=true;
		// (The variable can have another name than the one that is written: `i'` beside an `i` of the top level.)
		auto name=fe.loopVar?fe.loopVar.getName:fe.var.name;
		auto counter=local(name,vt,true);
		declaring=false;
		tracedRound("loop-index: ",rounds.number);
		auto left=openRounds;
		scope(exit) openRounds=left;
		if(tracing) openRounds~=(){ tracedLeft(rounds.next,rounds.goesOn,"loop-index: ",rounds.number); };
		line(counter~" = "~coerce(rounds.number,z,vt,e,true)~";");
		// (Where the name is that of nothing else, its value is that of the counter of the loop in D.)
		auto around=counters; auto loops=loopsAround;
		scope(exit){ counters=around; loopsAround=loops; }
		auto defs=definitions();
		if(defs&&defs.plainCounter(fe)){
			loopsAround=loopsAround.dup;
			loopsAround[name]=fe;
			counters=counters.dup; counters.remove(name);
			if(vt.kind==K.big&&!branch&&kernel is null&&wordIn(rounds.number)) counters[name]=rounds.counter;
		}else if(name in counters||name in loopsAround){
			// (Another variable of the name: not the counter of a loop around this one.)
			counters=counters.dup; counters.remove(name);
			loopsAround=loopsAround.dup; loopsAround.remove(name);
		}
		emitBody(); indent--;
		failed=false;
		line("}");
		if(rounds.after) line(rounds.after);
	}
	void sstmt(Expression e){
		noteMade(e);
		scope(exit) if(branches(e)) madeAs=null;
		if(standsFor(e)) return;
		if(neverUpdate(e)) return;
		if(auto ce=cast(CompoundExp)e){
			statements(ce.s);
			if(ce.blscope_&&!failed) closeScope(ce.blscope_,true);
			return;
		}
		if(auto de=cast(DefineExp)e){
			auto savedFrom=replacedFrom, savedLayout=layoutOf;
			replacedFrom=replacedFrom.dup;
			replaces(de.replacements,replacedFrom);
			scope(exit){ replacedFrom=savedFrom; layoutOf=savedLayout; }
			if(de.isSwap){ swapStmt(de); return; }
			auto value=texpr(de.e2);
			auto vt=cty(ty(de.e2),de.e2);
			value=openWitnesses(e,de.witnesses,de.opened,value,vt,de.e2);
			assign(de.e1,value,vt,true,de.witnesses.length?null:de.e2);
			return;
		}
		if(auto ae=cast(AssignExp)e){
			auto v=texpr(ae.e2);
			auto vt=cty(ty(ae.e2),ae.e2);
			v=openWitnesses(e,ae.witnesses,ae.opened,v,vt,ae.e2);
			auto saved=replaced, savedLayout=layoutOf;
			replaced=null;
			foreach(r;ae.replacements) replaced[r.previous]=r.new_;
			scope(exit){ replaced=saved; layoutOf=savedLayout; }
			assign(ae.e1,v,vt,true,ae.witnesses.length?null:ae.e2);
			return;
		}
		static foreach(pair;[["AddAssignExp","slqAdd"],["SubAssignExp","slqSub"],["MulAssignExp","slqMul"],["DivAssignExp","slqDiv"],
		                     ["IDivAssignExp","slqFdiv"],["ModAssignExp","slqFmod"],["NSubAssignExp","slqNSub"],["PowAssignExp","slqPow"],
		                     ["BitAndAssignExp","slqAnd"],["BitOrAssignExp","slqOr"],["BitXorAssignExp","slqXor"]]){
			if(auto ce=mixin("cast("~pair[0]~")e")){ opAssign(e,ce,pair[1]); return; }
		}
		// `∨←`, `⊻←`, `∧←`, and `||←` and `&&←` on a quantum variable: the
		// operator on the two values. On a classical variable `||←` and `&&←`
		// evaluate the right side only where the left one does not decide,
		// and then the variable gets that value.
		static foreach(triple;[["OrElseAssignExp","slqOr","1"],["AndThenAssignExp","slqAnd","2"],["OrAssignExp","slqOr","0"],
		                       ["XorAssignExp","slqXor","0"],["AndAssignExp","slqAnd","0"]]){
			if(auto ce=mixin("cast("~triple[0]~")e")){ logicAssign(e,ce,triple[1],mixin(triple[2])); return; }
		}
		if(auto we=cast(WithExp)e){
			notePrior(we);
			promoteReads(we.trans);
			stmt(we.trans);
			{
				// (What the block has taken out of variables, for a function that is made in it: see `closureValue`.)
				immutable mark=takenOut.length;
				scope(exit) takenOut.length=mark;
				takenOut~=takenBy(we.trans);
				if(!failed) stmt(we.bdy);
			}
			auto savedFrom=replacedFrom;
			replacedFrom=replacedFrom.dup;
			foreach(now,was;withReplaced(we)) replacedFrom[now]=was;
			scope(exit) replacedFrom=savedFrom;
			if(!failed) stmt(we.itrans);
			return;
		}
		if(auto fe=cast(ForgetExp)e){
			// Nothing to uncompute for a basis value, but a value that is given must be the right one.
			if(fe.val){
				line(format("if (%s) slqFail\x02(\"bad forget\",%s);",forgotten(fe),siteCode(fe.loc,ty(fe.var).isClassical())));
			}
			return;
		}
		if(auto re=cast(ReturnExp)e){
			// The simulator converts what is returned to the result type.
			if(!branch&&(curRet.kind==K.big||curRet.kind==K.scalar)) if(auto o=translatingAs in occurring) o.returned~=Returned(re.e,env,loopsAround);
			if(kinded(curRet)&&kernel is null&&!(branch&&isQuantum(ty(re.e)))&&curResult){
				string from;
				auto number=valueNumber(re.e,from);
				immutable asked=typeNumber(memberFor(curResult,ty(re.e)));
				if(from.length){
					// (A variable: the number beside it says whether it is converted.)
					askNumber(from);
					auto st=cty(ty(re.e),re.e);
					auto code=expr(re.e);
					auto tmp=freshLocal(curRet);
					line(format("if (%s == %s) {",number,asked)); indent++;
					line(tmp~" = "~coerce(code,st,curRet,re.e,false)~";"); indent--;
					line("} else {"); indent++;
					line(tmp~" = "~(slotClass(st)==slotClass(curRet)?"slqOwnKinds("~code~")":coerce(code,st,curRet,re.e,true))~";"); indent--;
					line("}");
					line("return "~tmp~";");
					return;
				}
				if(typeNumber(ty(re.e))==asked){ line("return "~exprAs(re.e,curRet,false)~";"); return; }
				if(slotClass(cty(ty(re.e),re.e))==slotClass(curRet)){
					line("return slqOwnKinds("~exprAs(re.e,curRet,true)~");");
					return;
				}
			}
			line("return "~exprAs(re.e,curRet,true)~";");
			return;
		}
		if(auto ie=cast(IteExp)e){
			if(isQuantum(ty(ie.cond))) hoistAsserts(ie);
			// (The block that is not for the widths that this function is emitted for can say what makes no sense for them.)
			bool holds;
			immutable known=decided(ie.cond,holds);
			void never(){ line("assert(0,\"slq: a block that does not run\");"); failed=true; }
			line("if ("~truth(texpr(ie.cond),ie.cond)~") {"); indent++;
			scratch(ie.then);
			auto held=turns();
			if(known&&!holds) never(); else block(ie.then); indent--;
			auto both=failed;
			nextTurn(held);
			failed=false;
			if(ie.othw&&(ie.othw.s.length||(branch&&kernel is null)||needsClose(ie.othw.blscope_))){ line("} else {"); indent++; scratch(ie.othw); if(known&&holds) never(); else block(ie.othw); indent--; }
			else both=false;
			line("}");
			endTurns(held);
			failed=failed&&both;
			return;
		}
		if(noRounds(e)) return;
		if(auto fe=cast(ForExp)e){ forLoop(fe,(){ block(fe.bdy); }); return; }

		if(auto ae=cast(AssertExp)e){
			if(cast(void*)ae in performed) return;
			// (An assertion on classical values holds or fails whatever the basis state: see qRows.)
			line(format("slqAssert(%s,%s);",truth(texpr(ae.e),ae.e),siteCode(ae.loc,ty(ae.e)&&ty(ae.e).isClassical())));
			return;
		}
		if(auto we=cast(WhileExp)e){
			// The condition is re-evaluated each time round, statements included.
			loopEntry(we.bdy);
			line("for (;;) {"); indent++;
			line("if (!("~truth(texpr(we.cond),we.cond)~")) break;");
			block(we.bdy); indent--;
			failed=false;
			line("}");
			return;
		}
		if(auto dw=cast(DoWhileExp)e){
			// The body runs, then the condition decides: on leaving, what the
			// body defined stays; before another round the reset block runs
			// (the frontend supplies one that forgets) and the body's scope ends.
			void forget(Declaration[] ds){
				if(!branch||kernel !is null) return;
				foreach(d;ds) if(auto key=declColumn(d)){ line(ended(key)); line("qCheckDistinct();"); }
			}
			loopEntry(dw.bdy);
			// (A variable that holds functions and that the body changes: see `backEdgesDoWhile`.)
			auto fnPairs=doWhilePairs(dw);
			void headConversions(bool entry){
				foreach(pr;fnPairs){
					auto head=pr[1], from=entry?head.splitFrom:pr[0];
					if(!from) continue;
					auto ht=typeForDecl(head), ft=typeForDecl(from);
					if(!ht||!ft||!holdsFunctions(rt(ht))) continue;
					convertFunctions(from,head,rt(ft),rt(ht),dw);
				}
			}
			headConversions(true);
			auto lsc=dw.bdy.blscope_;
			line("for (;;) {"); indent++;
			if(lsc) forget(lsc.forgottenVarsOnEntry);
			statements(dw.bdy.s);
			if(failed){
				// The body runs at least once, and never gets to its end.
				indent--;
				line("}");
				return;
			}
			if(cast(BottomTy)ty(dw.bdy)){
				// The body never gets to its end: the frontend has not looked at what follows it.
				line("assert(0,\"slq: control reached the end of a block that does not end\");");
				indent--;
				line("}");
				return;
			}
			line("if (!("~truth(texpr(dw.cond),dw.cond)~")) {"); indent++;
			if(dw.exitScope){
				forget(dw.exitScope.forgottenVarsOnEntry);
				forget(dw.exitScope.forgottenVars);
				closeScope(dw.exitScope);
			}
			line("break;"); indent--;
			line("}");
			if(!failed) block(dw.reset);
			failed=false;
			headConversions(false);
			if(lsc) forget(lsc.forgottenVars);
			closeScope(lsc);
			indent--;
			line("}");
			return;
		}
		if(auto re=cast(RepeatExp)e){ repeatLoop(re,(){ block(re.bdy); }); return; }
		if(auto ce=cast(CatAssignExp)e){
			auto id=cast(Identifier)ce.e1;
			if(!id||!id.meaning) unsupported(e,"concatenating assignment");
			// The array can get a wider type with what is appended.
			Expression newType=ty(ce.e1);
			Declaration longer_=null;
			foreach(r;ce.replacements) if(r.previous is id.meaning){
				longer_=r.new_;
				if(auto nd=cast(VarDecl)r.new_) if(nd.vtype) newType=vty(nd);
			}
			CTy t,old;
			if(holdsFunctions(newType)){
				// (Functions: the longer array holds what the variable holds from here on.)
				if(!longer_||!declCTy(longer_,newType,t)||!declCTy(id.meaning,ty(ce.e1),old)) unsupported(e,"type "~newType.toString());
			}else{ t=cty(newType,ce.e1); old=cty(ty(ce.e1),ce.e1); }
			auto name=id.meaning.getName;
			if(t.kind!=K.array){
				// A tuple or a vector of bits: the variable is the longer value from here on.
				if(t.kind!=K.tuple&&t.kind!=K.bits) unsupported(e,"concatenating assignment");
				immutable q0=isQuantum(ty(ce.e1)), q1=isQuantum(newType);
				if(!q1&&!ownWrite(name,old)) unsupported(e,"classical variable updated by a statement that runs once per branch");
				auto cur=readLocal(name,old,q0);
				auto more=texpr(ce.e2);
				writeLocal(name,t,q1,concat(cur,old,more,cty(ty(ce.e2),ce.e2),t,e));
				if(!q0&&!q1&&t.kind==K.tuple&&!holdsFunctions(newType)&&!typeLike(newType)){
					// (The value still has its type, with what is appended, if that was the type of the variable or one of the components that it has now.)
					auto el=elementOf(newType);
					auto n=numberName(name);
					valueHas(name,format("%s == %s%s ? %s : 0",n,typeNumber(ty(ce.e1)),el?format(" || %s == %s",n,arrayNumber(el,true)):"",typeNumber(newType)));
				}
				return;
			}
			auto rhs=coerce(texpr(ce.e2),cty(ty(ce.e2),ce.e2),t,e);
			if(branch&&(isQuantum(newType)||isQuantum(ty(ce.e1)))){
				// A quantum array, row by row: the longer array is what the
				// variable is from here on, in columns of its own.
				auto longer=freshLocal(t);
				line(longer~" = "~coerce(readLocal(name,old,isQuantum(ty(ce.e1))),old,t,e)~" ~ "~rhs~";");
				line(local(name,t,true,isQuantum(newType))~" = "~longer~";");
				return;
			}
			if(slotClass(old)==slotClass(t)) line(local(name,t,false)~" ~= "~rhs~";");
			else{
				auto cur=coerce(local(name,old,false),old,t,e);
				line(local(name,t,true)~" = "~cur~" ~ "~rhs~";");
			}
			// (The value still has its type, if that is one of the components that the array has now.)
			if(auto el=elementOf(newType)) if(!holdsFunctions(newType)&&!typeLike(newType)){
				immutable vector=arrayNumber(el,true), array=arrayNumber(el,false);
				auto n=numberName(name);
				immutable more=cast(ArrayTy)unclassical(ty(ce.e2)) !is null;
				valueHas(name,format("%s == %s || %s == %s ? %s : 0",n,vector,n,array,more?text(array):n));
			}
			return;
		}
		if(auto ce=cast(CommaExp)e){ stmt(ce.e1); stmt(ce.e2); return; }
		// What is computed once, and then a statement that uses it (see `lowerReverse`).
		if(auto ho=cast(HoldExp)e) if(ho.type is unit){
			auto ht=cty(ty(ho.held),ho.held);
			auto tmp=freshLocal(ht);
			line(tmp~" = "~expr(ho.held)~";");
			heldCode[cast(void*)ho]=tmp;
			stmt(ho.body);
			return;
		}
		if(auto ce=cast(CallExp)e){ line("cast(void)("~call(ce)~");"); return; }
		if(auto fd=cast(FunctionDef)e){
			// A function defined inside is emitted where it is called. What it
			// uses from around it, it holds as that is here.
			auto de=definingEnv(fd);
			if(!de&&fd.body_&&letDepth){ definedHere[cast(void*)fd]=env; de=env; }
			if(!de||!fd.body_) return;
			auto s=shapeFor(fd,de);
			if(fieldsOf(s).length){
				auto t=fnTy(s);
				line(local(fd.getName,t,true,fd.ftype&&isQuantum(fd.ftype))~" = "~closureValue(s,e,false,fd.getName)~";");
			}
			return;
		}
		unsupported(e,"statement");
	}

	void request(Inst inst){
		if(inst in done) return;
		done[inst]=true;
		pending~=inst;
	}
	// (For work on slq2d itself: a declaration with what it was split from
	// and merged from, each numbered by when it was first shown.)
	int[void*] declNumbers;
	string declGraph(Declaration d,int depth=0){
		if(!d) return "-";
		bool seen=(cast(void*)d in declNumbers)!is null;
		if(!seen) declNumbers[cast(void*)d]=cast(int)declNumbers.length;
		auto r=format("#%s",declNumbers[cast(void*)d]);
		if(seen||depth>6) return r;
		if(d.splitFrom) r~=format(" splitFrom(%s)%s",declGraph(d.splitFrom,depth+1),d.loopExitSplit?"!exit":"");
		if(d.mergedFrom.length) r~=format(" mergedFrom(%s)",d.mergedFrom.map!(m=>declGraph(m,depth+1)).join("; "));
		if(d.mergedInto) r~=format(" mergedInto(%s)",declGraph(d.mergedInto,depth+1));
		if(d.supersededBy) r~=format(" supersededBy(%s)",declGraph(d.supersededBy,depth+1));
		return r;
	}
	void emit(Inst inst,Handed second=null){
		auto fd=inst.fd;
		auto savedHanding=handing; auto savedMay=mayHandOver; auto savedLentNames=lentNames, savedHandedNames=handedNames;
		scope(exit){ handing=savedHanding; mayHandOver=savedMay; lentNames=savedLentNames; handedNames=savedHandedNames; }
		handing=second; lentNames=null; handedNames=null;
		auto savedSpans=spanMemo; auto savedNamed=spanOfName; auto savedCounters=counters; auto savedLoops=loopsAround;
		scope(exit){ spanMemo=savedSpans; spanOfName=savedNamed; counters=savedCounters; loopsAround=savedLoops; }
		spanMemo=null; spanOfName=null; counters=null; loopsAround=null;
		auto savedAs=translatingAs;
		scope(exit) translatingAs=savedAs;
		translatingAs=second?second.name:inst.name;
		occurring[translatingAs]=Occurring(inst,null,null,assumed.get(inst,null).dup);
		// (`dump` shows what every function holds that is not done yet.)
		mayHandOver=!needsBranch(inst)&&!(effect(inst)&8);
		// For work on slq2d itself: SLQ2D_SHOW=1 prints each function as the
		// frontend left it, which is what is translated, before translating it.
		{ import std.process: environment; if(environment.get("SLQ2D_SHOW","").length) stderr.writeln("// ",inst.name,needsBranch(inst)?" (on a superposition)":"","\n",fd.toString()); }
		// (SLQ2D_SHOW=types: every name in it with the variable that it means and its type.)
		{ import std.process: environment; if(environment.get("SLQ2D_SHOW","")=="types"&&fd.body_){
			void show(Expression x,int depth){
				if(!x) return;
				string pad; foreach(i;0..depth) pad~="  ";
				if(auto id=cast(Identifier)x) stderr.writeln("//   ",pad,"name `",id.name,"` means `",id.meaning?id.meaning.getName:"?","`: ",id.type?id.type.toString():"?",id.constLookup?" const":"",id.implicitDup?" dup":"",id.byRef?" byRef":"",
					id.meaning&&id.type&&(isFunTy(id.type)||id.type.isTupleTy()||cast(ArrayTy)id.type||cast(VectorTy)id.type)?"   "~declGraph(id.meaning):"");
				else{
					string reps;
					void show2(AAssignExp.Replacement[] rs){ foreach(r;rs) reps~=format("  replaces(%s by %s)",declGraph(r.previous),declGraph(r.new_)); }
					if(auto we=cast(WithExp)x) show2(we.replacements);
					if(auto de=cast(DefineExp)x) show2(de.replacements);
					if(auto ae=cast(AAssignExp)x) show2(ae.replacements);
					if(auto ie=cast(IndexExp)x) show2(ie.replacements);
					if(auto se=cast(SliceExp)x) show2(se.replacements);
					stderr.writeln("//   ",pad,typeid(x).name.split(".")[$-1]," `",shorten(x.toString()),"`: ",x.type?x.type.toString():"?",x.constLookup?" const":"",x.implicitDup?" dup":"",x.byRef?" byRef":"",reps);
				}
				if(auto we=cast(WithExp)x){ show(we.trans,depth+1); show(we.bdy,depth+1); show(we.itrans,depth+1); return; }
				foreach(y;x.components) show(y,depth+1);
			}
			show(fd.body_,0);
		} }
		auto savedEnv=env, savedCur=cur;
		env=inst.env; cur=inst;
		scope(exit){ env=savedEnv; cur=savedCur; }
		auto savedLocals=locals; auto savedLines=lines; auto savedIndent=indent; auto savedTmp=tmpCounter;
		auto savedBranch=branch, savedColumns=columns, savedMask=mask, savedKernel=kernel, savedEnclosing=enclosing, savedRetQuantum=retQuantum, savedKernels=kernelCounter;
		auto savedLifted=lifted, savedReplaced=replaced, savedPerformed=performed, savedMasks=masks, savedApart=apart, savedRebinds=rebinds, savedApartCounter=apartCounter;
		masks=null; apart=0; rebinds=null; apartCounter=0;
		scope(exit){ masks=savedMasks; apart=savedApart; rebinds=savedRebinds; apartCounter=savedApartCounter; }
		auto savedCont=contRest, savedContOK=contOK, savedRetBlocks=retBlocks, savedRetHolder=retHolder, savedRetCounter=retCounter;
		contRest=null; contOK=true; retBlocks=null; retHolder=null; retCounter=0;
		scope(exit){ contRest=savedCont; contOK=savedContOK; retBlocks=savedRetBlocks; retHolder=savedRetHolder; retCounter=savedRetCounter; }
		auto savedMoved=moved;
		moved=null;
		scope(exit) moved=savedMoved;
		locals=null; lines=null; indent=1; tmpCounter=0; lifted=null; replaced=null; performed=null;
		branch=needsBranch(inst); columns=null; mask="null"; kernel=null; enclosing=null; kernelCounter=0;
		auto savedNames=quantumNames, savedRowLocal=rowLocal, savedBorn=quantumBorn, savedTrees=trees, savedLent=lent, savedTreeKeys=treeKeys, savedTreeDefined=treeDefined;
		quantumNames=null; rowLocal=null; quantumBorn=null; holds=null; trees=null; lent=null; treeKeys=null; treeDefined=null; sizes=null;
		auto savedMade=madeAs, savedTaken=takenOut;
		madeAs=null; takenOut=null;
		scope(exit){ madeAs=savedMade; takenOut=savedTaken; }
		scope(exit){ quantumNames=savedNames; rowLocal=savedRowLocal; quantumBorn=savedBorn; trees=savedTrees; lent=savedLent; treeKeys=savedTreeKeys; treeDefined=savedTreeDefined; }
		scope(exit){
			locals=savedLocals; lines=savedLines; indent=savedIndent; tmpCounter=savedTmp; lifted=savedLifted; replaced=savedReplaced; performed=savedPerformed;
			branch=savedBranch; columns=savedColumns; mask=savedMask; kernel=savedKernel; enclosing=savedEnclosing; retQuantum=savedRetQuantum; kernelCounter=savedKernels;
		}
		if(!fd.ftype||!fd.body_) unsupported(fd,"function without a body");
		auto inner=inst.merged?templateBody(fd):null;
		auto bodyFd=inner?inner:fd;
		if(!bodyFd.ftype||!bodyFd.body_) unsupported(fd,"function without a body");
		auto cod=codOf(inst);
		auto ret=retCTy(inst,fd);
		// (A function that is given back counts by what it holds.)
		retQuantum=branch&&isQuantum(cod)&&(!isFunTy(cod)||fnQ(ret));
		auto savedRet=curRet; curRet=ret;
		scope(exit) curRet=savedRet;
		auto savedResult=curResult; curResult=codOf(inst);
		scope(exit) curResult=savedResult;
		auto savedAsked=askedTypes; auto savedNumbers=numberFrom;
		scope(exit){ askedTypes=savedAsked; numberFrom=savedNumbers; }
		askedTypes=null; numberFrom=null;
		string[] ps, lentHere;
		bool[string] isParam, handed;
		// What the function uses from around it comes with its closure.
		if(hasCtx(inst)){
			// In a function that works on a superposition, what it holds of
			// quantum variables comes as what holds them: a column is the
			// function's column of that name, an array or a tuple what holds
			// its variable. What the body consumes is the function's from
			// here on; the rest is lent to it.
			immutable held=branch&&holdsQuantum(inst.shape);
			foreach(f;fieldsOf(inst.shape)) lentNames[f.d.getName]=true;
			ps~=(held?qrep(fnTy(inst.shape)):format("C%s",inst.shape.id))~" ctx";
			foreach(i,f;fieldsOf(inst.shape)){
				auto name=f.d.getName;
				if(!held){ line(format("%s = ctx.f%s;",local(name,f.t,true),i)); continue; }
				// (A function that it holds counts by what that one holds, not by its type.)
				immutable q=f.t.kind==K.fn?fnQ(f.t):f.q;
				if(q&&columnar(f.t)){
					auto qkey=column(name,f.t);
					columns[qkey]="="~colOf(format("ctx.f%s",i),f.t);
					quantumBorn[name]=true;
				}else if(q){
					auto qkey=tree(name,f.t);
					line(format("%s = ctx.f%s;",qkey,i));
					treeDefined[qkey]=true;
					if(!consumedCapture(inst.shape,f.d)) lent[qkey]=true;
					quantumBorn[name]=true;
				}else if(qrep(f.t)==f.t.cname()) line(format("%s = ctx.f%s;",local(name,f.t,true),i));
				// (A classical word is in a column, the same in every row.)
				else line(format("%s = qFirst!(%s)(ctx.f%s);",local(name,f.t,true),f.t.cname(),i));
			}
		}
		// A function turned around holds a variable of which the function holds only components:
		// the variable with those components, and nothing where the function holds none.
		if(auto rb=inst.shape.id in rebuiltOf) if(auto fw=inst.shape.id in forwardShapes) foreach(d;*rb){
			auto comps=fw.fd.componentCaptures.filter!(c=>c.aggregate&&c.aggregate.getName==d.getName).array;
			auto atype=rt(typeForDecl(comps[0].aggregate));
			if(!atype) unsupported(fd,"function turned around that holds components of a variable without a type");
			auto at=cty(atype,fd);
			if(branch&&isQuantum(atype)){
				// (Row by row: columns of its own, which go when the function ends.)
				if(at.kind==K.mod) unsupported(fd,"function that holds components of a quantum variable, turned around in a function that works on a superposition");
				quantumBorn[d.getName]=true;
				kernelBlock((){
					writeLocal(d.getName,at,true,dummyOf(atype,fd));
					foreach(c;comps){
						auto ct=cty(c.vtype,fd);
						assign(c.access,readLocal(c.getName,ct,isQuantum(c.vtype)),ct,false);
					}
				});
				if(columnar(at)) line(column(d.getName,at)~".live=true;");
				continue;
			}
			line(local(d.getName,at,true)~" = "~dummyOf(atype,fd)~";");
			foreach(c;comps){
				auto ct=cty(c.vtype,fd);
				assign(c.access,readLocal(c.getName,ct,false),ct,false);
			}
		}
		// What the types that it was given say about values of its caller.
		foreach(v;inst.env.values){
			auto t=cty(v.vtype,v);
			auto key=slotKey(v.getName,t);
			isParam[key]=true;
			lentNames[v.getName]=true;
			locals[key]="";
			holds[v.getName]=t;
			ps~=t.cname()~" "~key;
		}
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params){
			bool skip;
			auto t=paramCTy(inst,p,p,skip);
			if(skip) continue;
			auto pq=isQuantum(vty(p))&&(t.kind!=K.fn||fnQ(t));
			if(branch&&pq){
				quantumBorn[p.getName]=true;
				if(!columnar(t)){
					// What holds the variable: the caller's still if it is only read here.
					auto qkey=tree(p.getName,t);
					handed[qkey]=true; treeDefined[qkey]=true;
					if(p.isConst) lent[qkey]=true;
					ps~=trees[qkey]~" "~qkey;
					continue;
				}
				auto qkey=column(p.getName,t);
				columns[qkey]="";
				ps~="Col "~qkey;
				continue;
			}
			auto key=slotKey(p.getName,t);
			if(key in isParam) unsupported(fd,"template whose round parameter shadows a square parameter");
			isParam[key]=true;
			locals[key]="";
			holds[p.getName]=t;
			// `const` array parameters are const in D too, so a stray write is a compile error.
			immutable pi=second&&p.isConst?parameterIndex(inst,p):-1;
			immutable handed_=pi>=0&&(second.own>>pi&1);
			immutable pl=second&&!p.isConst?parameterIndex(inst,p):-1;
			immutable lent_=pl>=0&&(second.lent>>pl&1);
			if(handed_) handedNames[p.getName]=true;
			else if(p.isConst||lent_) lentNames[p.getName]=true;
			if(lent_) lentHere~=p.getName;
			ps~=(t.kind==K.array&&(p.isConst||lent_)&&!handed_?"const("~t.elems[0].cname()~")[]":t.cname())~" "~key;
		}
		auto savedRead=readOnly, savedThere=readThere, savedUnchanging=unchanging, savedHolds=holdsThese;
		scope(exit){ readOnly=savedRead; readThere=savedThere; unchanging=savedUnchanging; holdsThese=savedHolds; }
		findReadOnly();
		foreach(n;lentHere) readOnly[n]=true; // (what uses it up gets a copy)
		if(branch){
			void born(Expression x){
				if(auto tpl=cast(TupleExp)x){ foreach(y;tpl.e) born(y); return; }
				if(isQVar(x)) quantumBorn[(cast(Identifier)x).meaning.getName]=true;
			}
			walk(bodyFd.body_,(sub){
				if(isQVar(sub)) quantumNames[(cast(Identifier)sub).meaning.getName]=true;
				if(auto de=cast(DefineExp)sub) born(de.e1);
				if(auto ae=cast(AssignExp)sub) born(ae.e1);
			});
		}
		// (A type is shared by all that has it: what is done first in a function on the whole state is done for this place alone.)
		void compute(Expression x){
			if(branch){
				Expression.CopyArgs same={preserveSemantic:true};
				x=x.copy(same);
				lift(x);
			}
			line("cast(void)("~expr(x)~");");
		}
		void typeEffects(Expression t){
			typeCalls(t,(x){
				if(!cast(LetExp)x){ compute(x); return; }
				// (What cannot be translated here is left out: it is computed where the type is used.)
				immutable mark=lines.length, depth=indent;
				try compute(x);
				catch(Exception){ lines.length=mark; indent=depth; }
			});
		}
		foreach(pfd;inner?branch?[inner]:[fd,inner]:[fd]) if(saysCalls(pfd)) sayCall(pfd);
		foreach(pfd;inner?[fd,inner]:[fd]){
			foreach(p;pfd.params) typeEffects(p.dtype);
			typeEffects(pfd.rret);
		}
		// A `const` parameter of a union type, or an array that the body
		// uses as a vector, is opened where the function starts: its
		// witnesses are constants of the body.
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params) if(p.witnesses.length) openParameter(inst,p,fd);
		auto savedHeld=heldBefore;
		scope(exit) heldBefore=savedHeld;
		if(effect(inst)&8) keepHeld(bodyFd);
		failed=false;
		if(branch&&hasWaitingReturn(bodyFd.body_)){
			// (Every `return` leaves the body as a block; then the rows that wait come back.)
			makeHolder();
			locals["qWaiting"]=format("QWait!(%s)[] qWaiting;",retQuantum?givesColumn(curRet)?"Col":trees[retHolder]:"int");
			line("R_: do {"); indent++;
			retBlocks~=new RetBlock("R_",0);
			stmt(bodyFd.body_);
			retBlocks=null;
			indent--; line("} while(false);");
			line(retQuantum?format("qRejoinAll(qWaiting,%s);",retHolder):"qRejoinAll(qWaiting);");
			returnHeld();
		}else stmt(bodyFd.body_);
		failed=false;
		settleNumbers();
		string told;
		foreach(pfd;inner?[fd,inner]:[fd]) foreach(p;pfd.params){
			auto n=p.getName, of=inst.name~"_"~text(parameterIndex(inst,p));
			immutable asks=(numberName(n) in locals)!is null&&!isQuantum(vty(p));
			toldNumber[of]=asks;
			if(asks) told~=format("\t%s = %s; %s = 0;\n",numberName(n),toldName(of),toldName(of));
		}
		auto sig="@slqOwnFrame "~(retQuantum?givesColumn(ret)?"Col":qrep(ret):ret.cname())~" "~(second?second.name:inst.name)~"("~ps.join(", ")~")";
		auto b=sig~" {\n";
		foreach(k;locals.keys.sort()) if(k !in isParam) b~="\t"~locals[k]~"\n";
		string[] own;
		foreach(k;columns.keys.sort()){
			if(columns[k].startsWith("=")){ b~="\tCol "~k~" = "~columns[k][1..$]~"; Col i"~k~" = "~k~";\n"; own~="if("~k~" !is i"~k~") qRelease("~k~");"; }
			else if(columns[k].length){ b~="\tCol "~k~" = qNew();\n"; own~="qRelease("~k~");"; }
			// The name of a column that was handed over can come to hold another column, which is this function's.
			else{ b~="\tCol i"~k~" = "~k~";\n"; own~="if("~k~" !is i"~k~") qRelease("~k~");"; }
		}
		// What holds a variable of more than one column, and what goes with the function if it is still there.
		foreach(k;trees.keys.sort()){
			if(k !in handed) b~="\t"~trees[k]~" "~k~";\n";
			if(k !in lent) own~="qDrop("~k~");";
		}
		foreach(k;masks){ b~="\tCol "~k~", "~k~"s = qNew();\n"; own~="qRelease("~k~"s);"; }
		b~=told;
		if(own.length) b~="\tscope(exit){ "~own.join(" ")~" }\n";
		b~=lines.join("\n")~"\n\tassert(0,\"slq: control reached the end of a function\");\n}\n";
		if(second) second.code=b;
		else if(auto at=inst in bodyAt) bodies[*at]=b;
		else{ bodyAt[inst]=bodies.length; bodies~=b; }
	}
	size_t[Inst] bodyAt; // where the code of a function is in `bodies`

	void openParameter(Inst inst,Parameter p,Expression at){
		bool skip;
		auto t=paramCTy(inst,p,p,skip);
		if(skip) return;
		immutable pq=isQuantum(vty(p))&&(t.kind!=K.fn||fnQ(t));
		auto z=CTy(K.big,0,true);
		if(t.pair){
			// The witnesses are beside the value, and the parameter goes on as its member.
			immutable held=branch&&pq;
			auto v=held?tree(p.getName,t):local(p.getName,t,false);
			auto mt=t;
			foreach(i,w;p.witnesses){
				if(w.vtype&&typeLike(w.vtype)) continue;
				auto wt=cty(w.vtype,at);
				string code=null;
				if(mt.pair){ code=coerce(v~".f1",mt.elems[1],wt,at); v~=".f0"; mt=mt.elems[0]; }
				else if(i<p.opened.length&&!(held&&columnar(mt))) if(auto u=cast(UnionTy)unclassical(p.opened[i])) code=witnessOf(u,u.cod,v,mt,wt,at);
				if(!code) unsupported(at,"union witnesses of a parameter ("~(i<p.opened.length?p.opened[i].toString():"?")~")");
				line(local(w.getName,wt,true)~" = "~code~";");
			}
			if(!held){ line(local(p.getName,mt,true)~" = "~v~";"); return; }
			if(columnar(mt)){
				auto c=column(p.getName,mt);
				line(c~" = "~v~";");
				return;
			}
			auto member=tree(p.getName,mt);
			line(member~" = "~v~";");
			treeDefined[member]=true;
			lent[member]=true;
			return;
		}
		foreach(i,w;p.witnesses){
			if(w.vtype&&typeLike(w.vtype)) continue;
			Expression o=i<p.opened.length?unclassical(p.opened[i]):null;
			auto wt=cty(w.vtype,at);
			string code;
			if(branch&&pq){
				// What holds a quantum array says how long it is; what else
				// a value says, it says row by row.
				if(!columnar(t)&&t.kind==K.array&&cast(ArrayTy)o&&p.witnesses.length==1) code=coerce(tiny(format("cast(long)%s.length",tree(p.getName,t))),z,wt,at);
				else if(auto u=columnar(t)?null:cast(UnionTy)o) code=witnessOf(u,u.cod,tree(p.getName,t),t,wt,at);
			}else{
				auto v=local(p.getName,t,false);
				if(t.kind==K.array&&cast(ArrayTy)o&&p.witnesses.length==1) code=coerce(tiny(format("cast(long)%s.length",v)),z,wt,at);
				else if(auto u=cast(UnionTy)o) code=witnessOf(u,u.cod,v,t,wt,at);
			}
			if(!code) unsupported(at,"union witnesses of a parameter ("~(o?o.toString():"?")~")");
			line(local(w.getName,wt,true)~" = "~code~";");
		}
	}

	// A function as the simulator prints it: its definition and, for one
	// defined inside another function, what it captured, in the order in
	// which the frontend lists that.
	// The simulator puts functions of one definition in the order of what
	// they hold: variable by variable, the variables in the order of their names.
	string lessClosure(Shape s,string a,string b){
		// (Functions can hold one another.)
		if(s.id in comparing) return "false";
		comparing[s.id]=true;
		scope(exit) comparing.remove(s.id);
		if(s.isSet){
			// (Which one it is, is the same in every term of a state.)
			string r="false";
			foreach_reverse(i,x;s.alts) r=format("(%s.tag==%s?%s:%s)",a,i,lessClosure(x,altOf(s,a,i),altOf(s,b,i)),r);
			return format("(%s.tag!=%s.tag?%s.tag<%s.tag:%s)",a,b,a,b,r);
		}
		auto fields=fieldsOf(s);
		auto order=iota(fields.length).array;
		order.sort!((i,j)=>fields[i].d.getName<fields[j].d.getName);
		auto saved=env; env=s.env;
		scope(exit) env=saved;
		string r="false";
		foreach_reverse(i;order){
			auto f=fields[i];
			auto fa=format("%s.f%s",a,i), fb=format("%s.f%s",b,i);
			auto savedSource=shapeSource;
			shapeSource=(long[] place)=>heldAt(f.d,place);
			scope(exit) shapeSource=savedSource;
			auto type=f.t.kind==K.fn?null:rt(typeForDecl(f.d));
			r=lessThen(f.t,(x,y)=>type?lessCode(type,x,y):lessClosure(shapeList[f.t.fn],x,y),fa,fb,r);
		}
		return r;
	}
	bool[int] comparing;
	// Of two values with the same beginning, which comes first: by a component of them, and else as `then` says.
	string lessThen(CTy t,scope string delegate(string,string) less,string a,string b,string then){
		if(!hasFn(t)) return format("(%s||(%s==%s&&%s))",less(a,b),a,b,then);
		auto lt=less(a,b), gt=less(b,a);
		if(lt=="false"&&gt=="false") return then;
		return format("(%s||(!%s&&%s))",lt,gt,then);
	}
	static bool hasFn(CTy t){ return t.kind==K.fn||t.elems.any!(x=>hasFn(x)); }
	// A type that a function holds, as the simulator prints it. What makes
	// types of numbers (`uint`, a function that gives a type) is a function
	// there, with what it holds: only one that holds nothing is printed.
	// (`valueOf`: see `typeText`.)
	string printTypeValue(Expression bound,Expression at,string delegate(Identifier) valueOf=null){
		if(!bound) return "slqPut(\"_\");";
		import std.process: environment;
		if(environment.get("SLQ2D_SHOW","")=="types") stderr.writeln("// type value ",typeid(bound).name," `",bound,"` : ",bound.type?bound.type.toString():"?",
			cast(Identifier)bound&&(cast(Identifier)bound).meaning?" means "~typeid((cast(Identifier)bound).meaning).name:"");
		if(!bound.type||!cast(ProductTy)unclassical(bound.type)) return "slqPut("~typeText(bound,at,valueOf)~");";
		FunctionDef fd=null;
		if(auto id=cast(Identifier)bound){
			fd=cast(FunctionDef)id.meaning;
			// (The integers of a width.)
			if(cast(DatDecl)id.meaning&&(id.name=="uint"||id.name=="int"))
				return "slqPut("~dString("⟨[const n: !ℕ]qfree ⇒ "~id.name~"[n]⟩")~");";
		}
		if(auto le=cast(LambdaExp)bound) fd=le.fd;
		if(!fd) unsupported(at,"printing a function that holds what makes types: "~bound.toString());
		if(fd.isNested){
			if(contextDecls(fd).length) unsupported(at,"printing a function that holds a function that makes types and holds variables");
			auto text=writtenText(fd);
			if(text.startsWith("def ")) text=text[4..$];
			return "slqPut("~dString("⟨"~text~",{}⟩")~");";
		}
		auto text=writtenText(fd);
		if(text.startsWith("def ")) text=text[4..$];
		return "slqPut("~dString("⟨"~text~"⟩")~");";
	}
	// (`spent`: after its only call a function no longer holds what the call used up.)
	static bool spentFn(Expression type){
		while(auto ct=cast(ClassicalTy)type) type=ct.inner;
		auto pt=cast(ProductTy)type;
		return pt&&pt.captureAnnotation==CaptureAnnotation.spent;
	}
	string printClosure(Shape s,string v,bool spent=false){
		// (A function that holds no quantum variable is a value also where what holds others is printed.)
		auto savedRefs=refs, savedHoles=holes;
		refs=refs&&holdsQuantum(s); holes=null;
		scope(exit){ refs=savedRefs; holes=savedHoles; }
		if(s.isSet){
			// One of several functions: the one that it is. (In a function
			// of its own: one of the functions may hold such a value again.)
			auto name=format("slqPrintSet%s%s",s.id,spent?"s":"");
			if(name !in widenings){
				widenings[name]="";
				auto code=format("void %s(C%s v){ switch(v.tag){",name,s.id);
				foreach(i,a;s.alts) code~=format(" case %s: { %s } break;",i,printClosure(a,altOf(s,"v",i),spent));
				widenings[name]=code~" default: assert(0); } }";
			}
			return format("%s(%s);",name,v);
		}
		auto text=writtenText(s.fd);
		if(text.startsWith("def ")) text=text[4..$];
		auto code="slqPut("~dString("⟨"~text)~");";
		if(s.fd.isNested){
			code~="slqPut(\",{\");";
			auto fields=fieldsOf(s);
			auto saved=env; env=s.env;
			scope(exit) env=saved;
			string at(Declaration d){
				foreach(i,f;fields) if(f.d is d) return format("%s.f%s",v,i);
				return null;
			}
			bool first=true;
			foreach(d;contextDecls(s.fd)){
				if(spent&&consumedCapture(s,d)) continue;
				if(!first) code~="slqPut(\",\");";
				first=false;
				code~="slqPut("~dString(d.getName~" ↦ ")~");";
				if(auto g=cast(FunctionDef)d){
					auto inner=shapeFor(g,definingEnv(g));
					auto field=at(d);
					code~=printClosure(inner,field?field:format("C%s()",inner.id));
					continue;
				}
				auto type=rt(typeForDecl(d));
				if(typeLike(type)){
					Expression bound=null;
					for(auto e=env;e&&!bound;e=e.parent) if(auto p=d in e.types) bound=*p;
					// (The numbers in it are what the function holds.)
					code~=printTypeValue(bound,s.fd,(Identifier id){
						foreach(i,f;fields) if(f.d is id.meaning) return coerce(format("%s.f%s",v,i),f.t,CTy(K.big,0,true),s.fd);
						unsupported(s.fd,"type that a function holds, with a number that it does not hold");
						assert(0);
					});
					continue;
				}
				if(isFunTy(type)){
					auto inner=heldAt(d,null);
					if(!inner) unsupported(s.fd,"function value whose function is not known where it is used");
					auto field=at(d);
					code~=printClosure(inner,field?field:format("C%s()",inner.id));
					continue;
				}
				auto savedSource=shapeSource;
				shapeSource=(long[] place)=>heldAt(d,place);
				scope(exit) shapeSource=savedSource;
				auto made=format("%s.%s",s.id,d.getName) in printAs;
				code~=printer(type,at(d),false,false,null,made?*made:null);
			}
			code~="slqPut(\"}\");";
		}
		return code~"slqPut(\"⟩\");";
	}

	// Structural identity of a type for the bracket rule below: classical and
	// quantum versions of a type are the same, ℕ and ℤ are not.
	static string pkey(Expression t,bool exact=false){
		if(exact) return t.toString();
		if(auto ct=cast(ClassicalTy)t) return pkey(ct.inner);
		if(auto ut=cast(UnionTy)t) return pkey(ut.cod);
		if(isBoolTy(t)) return "B";
		if(auto it=isFixedIntTy(t)) return (it.isSigned?"i":"u")~it.bits.toString();
		if(t==ℕt(true)) return "N";
		if(t==ℤt(true)) return "Z";
		if(auto at=cast(ArrayTy)t) return "A("~pkey(at.next)~")";
		if(auto vt=cast(VectorTy)t) return "V"~vt.num.toString()~"("~pkey(vt.next)~")";
		if(auto tt=t.isTupleTy()) return "T("~iota(tt.length).map!(i=>pkey(tt[i])).join(",")~")";
		return t.toString();
	}
	// Whether a value of a quantum type happens to have no quantum component:
	// the simulator prints such a value plainly.
	string componentless(Expression type,string v,long[] place=null){
		if(!isQuantum(type)) return "true";
		for(int level=0;;){
			type=unclassical(type);
			auto ut=cast(UnionTy)type;
			if(!ut) break;
			if(bindsType(ut)) type=memberType(ut,null,place,level++);
			else{ if(carries(ut)) v="("~v~").f0"; type=ut.cod; }
			if(!isQuantum(type)) return "true";
		}
		auto t=cty(type,type,place);
		// (A function is as quantum as what it holds.)
		if(t.kind==K.fn) return holdsQuantum(shapeList[t.fn])?"false":"true";
		if(t.kind==K.sum){
			string any="false";
			foreach_reverse(k,x;distinct(optionsOf(type))) any=format("(%s.tag==%s?%s:%s)",v,k,componentless(x,format("%s.f%s",v,k),place),any);
			return any;
		}
		if(t.kind==K.array){
			auto et=elementOf(type);
			if(!et) return "false";
			auto inner=componentless(et,"x",place~-1);
			return inner=="false"?"(("~v~").length==0)":inner=="true"?"true":format("(){ foreach(x;%s) if(!%s) return false; return true; }()",v,inner);
		}
		if(t.kind==K.tuple){
			auto tt=type.isTupleTy();
			if(!tt||tt.length!=t.elems.length) return "false";
			string[] parts;
			foreach(i;0..tt.length) parts~=componentless(tt[i],format("%s.f%s",v,i),place~cast(long)i);
			return parts.canFind("false")?"false":"("~(parts.length?parts.join("&&"):"true")~")";
		}
		return "false";
	}
	// Formats like `silq --run` for values the interpreter treats as classical:
	// arrays and vectors in brackets; a tuple in brackets if it has components
	// and they all have the same type, else in parentheses; booleans as 1/0;
	// uint[64] unsigned; no spaces.
	// In a printed state (`exact`) the components keep their own types, so a
	// pair of a quantum and a classical bit is a tuple there, not a vector.
	// Whether a tuple whose components have types that differ only in lengths
	// that are computed is printed as one of components of the same type
	// depends on what the simulator prints it by: by the type that the program
	// states, as the result of a run (then it is not), or by the type of the
	// value itself (`closed`), in which lengths are numbers: as what `print`
	// is given, and as a value of a union type `⋃[n:!ℕ]. …`, which is where a
	// result type that depends on a value of its function ends up.
	int printDepth;
	// (`place`: where the value is in what `shapeSource` knows the functions of.)
	// (`fmt`: the type that the value was made with, where it is written by that and laid out by `type`:
	// what a function holds, see `madeAs`. The two have the same shape.)
	// `refs`: `v` is what holds a quantum variable, not a value of it, and its
	// quantum values are printed as references (see `emitDump`).
	bool refs;
	// Components of the variable being printed that have been taken out and not yet put back:
	// under which condition the value is part of one, and the indices from there on.
	// (An index `a..b` stands for all from `a` on that are before `b`.)
	static struct Hole{ string guard; string[] path; }
	Hole[] holes;
	// Prints a component, given the code of its index: what the holes say of it, and the code that prints it.
	// (`held`: what holds it, if that is a column: where it is taken out, the state has it for nothing.)
	string part(string index,bool constant,scope string delegate() print,string held=null){
		if(!holes.length) return print();
		auto saved=holes;
		scope(exit) holes=saved;
		string[] gone;
		holes=null;
		foreach(h;saved){
			static bool number(string x){ return x.length&&x.length<10&&x.all!(d=>d>='0'&&d<='9'); }
			auto range=h.path[0].findSplit("..");
			auto c=h.path[0]==index?"true":constant&&number(h.path[0])?"false":h.path[0]~"=="~index;
			if(range[1].length){
				if(constant&&number(range[0])&&number(range[2])) c=to!int(range[0])<=to!int(index)&&to!int(index)<to!int(range[2])?"true":"false";
				else c=format("(%s<=%s&&%s<%s)",range[0],index,index,range[2]);
			}
			if(c=="false") continue;
			auto g=c=="true"?h.guard:h.guard=="true"?c:h.guard~"&&"~c;
			if(h.path.length==1) gone~=g;
			else holes~=Hole(g,h.path[1..$]);
		}
		if(!gone.length) return print();
		auto none="slqPut(\"Value.init\");";
		if(refs&&held.length) none="{ qShow("~held~"); "~none~" }";
		if(gone.canFind("true")) return none;
		return "if("~gone.join("||")~") "~none~" else{ "~print()~" }";
	}
	string printer(Expression type,string v,bool exact=false,bool closed=false,long[] place=null,Expression fmt=null){
		if(refs&&!isQuantum(type)&&!isFunTy(type)){
			// A classical part of a variable that is held in columns: the same in every row.
			refs=false;
			scope(exit) refs=true;
			auto ct=cty(type,type,place);
			auto x=format("p%s",printDepth);
			printDepth++;
			scope(exit) printDepth--;
			return format("{ qShow(%s); auto %s=qFirst!(%s)(%s); %s }",v,x,ct.cname(),v,printer(type,x,false,closed,place,fmt));
		}
		int level=0;
		auto savedWitnesses=witnessCode;
		witnessCode=witnessCode.dup;
		scope(exit) witnessCode=savedWitnesses;
		for(;;){
			if(auto ct=cast(ClassicalTy)type) type=ct.inner;
			else if(bindsType(cast(UnionTy)type)){ type=memberType(cast(UnionTy)type,null,place,level++); closed=true; }
			else if(auto ut=cast(UnionTy)type){
				if(carries(ut)){ if(ut.name) witnessCode[ut.name]=[v~".f1",cty(ut.dom,null).kind==K.big?"":null]; v="("~v~").f0"; }
				type=ut.cod; closed=true;
			}
			else break;
		}
		fmt=unclassical(fmt);
		auto t=cty(type,type,place);
		if(t.kind==K.tuple&&t.typeVal) return "slqPut(("~v~").text);";
		if(refs) switch(t.kind){
			case K.scalar: return format("qPutRef(%s,-1,%s);",v,t.bits==64&&!t.signed?"QAs.unsigned":"QAs.signed");
			case K.wide,K.mod: return format("qPutRef(%s,-1,QAs.kept);",v);
			case K.bits:
				// Bits in one word: each is a reference of its own.
				auto bt=cast(VectorTy)type?null:type.isTupleTy();
				string[] bs;
				foreach(i;0..t.bits) bs~=part(text(i),true,()=>bt&&i<bt.length&&!isQuantum(bt[i])?format("{ qShow(%s); putchar('0'+cast(int)((qFirst!long(%s)>>%s)&1)); }",v,v,i):format("qPutRef(%s,%s,QAs.signed);",v,i));
				immutable mixed=bt&&bt.length&&!iota(bt.length).all!(i=>pkey(bt[i],true)==pkey(bt[0],true));
				return format("putchar('%s'); %s putchar('%s');",mixed?'(':'[',bs.join(" putchar(','); "),mixed?')':']');
			default: break;
		}
		final switch(t.kind){
			case K.scalar: return format("printf(\"%s\",%s);",t.bits==64&&!t.signed?"%llu":"%lld",v);
			case K.big,K.wide,K.rat,K.real_,K.cplx: return "slqPut(("~v~").toString());";
			case K.mod: return "slqPut(("~v~").v.toString());";
			case K.fn: return printClosure(shapeList[t.fn],v,spentFn(type));
			case K.sum: return printPicked(type,v,(Expression x,string y)=>printer(x,y,exact,closed,place));
			case K.bits:
				// Bits of mixed classicality are a tuple in a printed state.
				auto bt=exact&&!cast(VectorTy)type?type.isTupleTy():null;
				bool mixed=bt&&bt.length&&!iota(bt.length).all!(i=>pkey(bt[i],true)==pkey(bt[0],true));
				if(holes.length){
					string[] bs;
					foreach(i;0..t.bits) bs~=part(text(i),true,()=>format("putchar('0'+cast(int)((%s>>%s)&1));",v,i));
					return format("putchar('%s'); %s putchar('%s');",mixed?'(':'[',bs.join(" putchar(','); "),mixed?')':']');
				}
				return format("slqPrintBits(%s,%s,%s);",v,t.bits,mixed);
			case K.array:
				auto et=elementOf(type);
				enforce(et!is null,"slq2d: cannot print a value of type "~type.toString());
				auto x=format("p%s",printDepth),i=format("pi%s",printDepth);
				printDepth++;
				scope(exit) printDepth--;
				return format("putchar('['); foreach(%s,%s;%s){ if(%s) putchar(','); %s } putchar(']');",i,x,v,i,part(i,false,()=>printer(et,x,exact,closed,place~-1),x));
			case K.tuple: break;
		}
		if(t.never) return "assert(0,\"slq: a value of the type ⊥\");";
		auto tt=type.isTupleTy();
		enforce(tt&&tt.length==t.elems.length,"slq2d: cannot print a value of type "~type.toString());
		bool uniform=cast(VectorTy)type!is null;
		if(!uniform&&tt.length) uniform=iota(tt.length).all!(i=>pkey(tt[i],exact)==pkey(tt[0],exact));
		// (Written by the type that the value was made with: a vector in brackets, whatever its components are now.)
		Expression delegate(size_t) fmtAt=null;
		if(auto fv=cast(VectorTy)fmt){ uniform=true; fmtAt=(size_t i)=>fv.next; }
		else if(auto ft=cast(TupleTy)fmt){
			if(ft.length==tt.length){
				if(ft.length) uniform=iota(ft.length).all!(i=>pkey(ft.types[i],exact)==pkey(ft.types[0],exact));
				fmtAt=(size_t i)=>ft.types[i];
			}
		}
		// Components whose types differ only in a length that is computed have
		// the same type if the lengths come out the same: the values say.
		string same;
		if(!uniform&&closed&&tt.length>1){
			string[] conds;
			foreach(i;1..tt.length){
				// (In a state, a classical component and a quantum one are not of the same type.)
				auto c=exact&&isQuantum(tt[0])!=isQuantum(tt[i])?"false":sameType(tt[0],t.elems[0],v~".f0",tt[i],t.elems[i],format("%s.f%s",v,i));
				if(c=="true") continue;
				conds~=c;
				if(c=="false") break;
			}
			if(!conds.length) uniform=true;
			else if(!conds.canFind("false")) same=conds.join("&&");
		}
		string open="'"~(uniform?"[":"(")~"'",close="'"~(uniform?"]":")")~"'",s;
		if(same){
			auto u=format("pu%s",printDepth);
			s="bool "~u~"="~same~"; ";
			open=u~"?'[':'('"; close=u~"?']':')'";
		}
		printDepth++;
		scope(exit) printDepth--;
		s~="putchar("~open~");";
		foreach(i;0..tt.length){
			if(i) s~=" putchar(',');";
			s~=" "~part(text(i),true,()=>printer(tt[i],format("%s.f%s",v,i),exact,closed,place~cast(long)i,fmtAt?fmtAt(i):null),format("%s.f%s",v,i));
		}
		// A tuple of one component is written with a trailing comma.
		if(!uniform&&tt.length==1) s~=" putchar(',');";
		s~=" putchar("~close~");";
		return same?"{ "~s~" }":s;
	}
	// Of a type that is one of several: as the one that the value has.
	string printPicked(Expression type,string v,string delegate(Expression,string) print){
		auto s=format("switch((%s).tag){",v);
		foreach(k,x;distinct(optionsOf(type))) s~=format(" case %s: { %s } break;",k,print(x,format("(%s).f%s",v,k)));
		return s~" default: }";
	}
	// The value as the simulator writes it in JSON.
	bool json; // --print-format=json-stream
	string jsonPrinter(Expression type,string v,long[] place=null){
		int level=0;
		for(;;){
			if(auto ct=cast(ClassicalTy)type) type=ct.inner;
			else if(bindsType(cast(UnionTy)type)) type=memberType(cast(UnionTy)type,null,place,level++);
			else if(auto ut=cast(UnionTy)type){ if(carries(ut)) v="("~v~").f0"; type=ut.cod; }
			else break;
		}
		static string quoted(string text){ return "slqPut(`"~text~"`);"; }
		auto t=cty(type,type,place);
		if(t.never) return "assert(0,\"slq: a value of the type ⊥\");";
		if(t.kind==K.tuple&&t.typeVal) return quoted(`{"type":"type"}`);
		string listed(size_t n,string delegate(size_t) component){
			return "putchar('['); "~iota(n).map!component.join(" putchar(','); ")~" putchar(']');";
		}
		final switch(t.kind){
			case K.scalar:
				if(isBoolTy(type)) return format("slqPut(%s?\"true\":\"false\");",v);
				return t.bits==64&&!t.signed?format("slqJson(slqWide(%s,false));",v):format("printf(\"%%lld\",%s);",v);
			case K.bits: return listed(t.bits,(size_t i)=>format("slqPut((%s>>%s)&1?\"true\":\"false\");",v,i));
			case K.big,K.wide,K.rat,K.real_,K.cplx: return format("slqJson(%s);",v);
			case K.mod: return format("slqJson((%s).v);",v);
			case K.fn: return quoted(`{"type":"function"}`);
			case K.sum: return printPicked(type,v,(Expression x,string y)=>jsonPrinter(x,y,place));
			case K.array:
				auto et=elementOf(type);
				enforce(et!is null,"slq2d: cannot print a value of type "~type.toString());
				auto x=format("p%s",printDepth),i=format("pi%s",printDepth);
				printDepth++;
				scope(exit) printDepth--;
				return format("putchar('['); foreach(%s,%s;%s){ if(%s) putchar(','); %s } putchar(']');",i,x,v,i,jsonPrinter(et,x,place~-1));
			case K.tuple:
				auto tt=type.isTupleTy();
				enforce(tt&&tt.length==t.elems.length,"slq2d: cannot print a value of type "~type.toString());
				return listed(tt.length,(size_t i)=>jsonPrinter(tt[i],format("%s.f%s",v,i),place~cast(long)i));
		}
	}
	// ---- `dump` ----
	// What a `const` parameter is held in where that is not what holds the
	// argument (a vector whose length the function does not know as an array,
	// a component in a column of its own): the values are those of the
	// argument, and are printed by the same numbers.
	string[] passedSame;
	void sameValues(Expression ptype,CTy pt,string passed,Expression a){
		a=bare(a);
		// (What holds the argument, if that is a variable or a component of one at a place that is not quantum.)
		string held(Expression e){
			if(auto id=cast(Identifier)e){
				if(!isQVar(e)||cast(FunctionDef)id.meaning||isFunTy(ty(e))) return null;
				auto t=cty(ty(e),e);
				return columnar(t)?column(id.meaning.getName,t):tree(id.meaning.getName,t);
			}
			if(auto ta=cast(TypeAnnotationExp)e) return held(ta.e);
			auto ie=cast(IndexExp)e;
			if(!ie||isQuantum(ty(ie.a))||mentionsQuantum(ie.a)) return null;
			auto h=held(ie.e);
			if(!h) return null;
			auto t=cty(ty(ie.e),ie.e);
			BigInt k;
			immutable known=constValue(ie.a,k)&&k>=0;
			auto ix=known?text(k):"cast(size_t)("~exprAs(ie.a,CTy(K.big,0,true))~").toLong()";
			if(t.kind==K.array) return h~"["~ix~"]";
			if(t.kind==K.bits) return "QBit("~h~",cast(int)("~ix~"))";
			if(t.kind==K.tuple&&known&&k<t.elems.length) return h~".f"~text(k);
			return null;
		}
		auto h=held(a);
		if(!h||h==passed) return;
		auto savedRefs=refs;
		refs=true;
		scope(exit) refs=savedRefs;
		passedSame~="qAlias((){ "~printer(ptype,passed,true)~" },(){ "~printer(ty(a),h,true)~" });";
	}
	// `dump()` prints the state and the variables of the functions that are
	// running, in the layout of the simulator. A function that can get to one
	// is a function that works on a superposition (see `effect`), so what
	// holds a quantum variable is a column, or several laid out like its
	// values. A quantum value in it is printed as a reference, `ref(k)`, and
	// `k` is the subscript of its value in the state. The numbers are slq2d's
	// own: 0, 1, 2, … in the order in which the variables are listed. (The
	// simulator counts every quantum value that has come to be so far,
	// including those of its own making; nothing here corresponds to that.)
	//
	// Which variables a function has at a point of it is what the simulator
	// has in its frame there: those that were defined before and not consumed
	// since, in the order in which they came. `frameWalk` goes through the
	// body as it is evaluated and keeps that list.
	static struct FrameVars{
		Declaration[] vars;
		void put(Declaration d){
			if(!d||!d.name) return;
			foreach(ref x;vars) if(x.getName==d.getName){ x=d; return; }
			vars~=d;
		}
		// (Another declaration of a variable that is there: after an assignment, or inside a block.)
		void turn(Declaration d){
			if(!d||!d.name) return;
			foreach(ref x;vars) if(x.getName==d.getName){ x=d; return; }
		}
		void take(Declaration d){ if(d&&d.name) take(d.getName); }
		void take(string name){ vars=vars.filter!(x=>x.getName!=name).array; }
	}
	bool frameBlock(CompoundExp c,Expression value,Expression at,ref FrameVars f){
		auto sc=c?c.blscope_:null;
		if(sc){
			foreach(d;sc.forgottenVarsOnEntry) f.take(d);
			foreach(d;sc.splitVars) f.turn(d);
		}
		if(c) foreach(x;c.s) if(frameWalk(x,at,f)) return true;
		if(value&&frameWalk(value,at,f)) return true;
		if(sc) frameClose(sc,f);
		return false;
	}
	void frameClose(Scope sc,ref FrameVars f){
		if(auto bs=cast(BlockScope)sc) foreach(w;bs.mergeWitnesses) f.put(w[0]);
		foreach(d;sc.forgottenVars) f.take(d);
		foreach(d;sc.mergedVars) if(d.mergedInto) f.turn(d.mergedInto);
	}
	bool frameBefore; // up to where `at` begins, not to where it is called
	// Goes through `e` as it is evaluated, up to the call `at`: whether it gets there.
	bool frameWalk(Expression e,Expression at,ref FrameVars f){
		if(!e) return false;
		if(frameBefore&&e is at) return true;
		bool walk(Expression x){ return frameWalk(x,at,f); }
		// (What a function that is made takes with it.)
		void taken(FunctionDef fd){
			foreach(d;contextDecls(fd)) if(!cast(ComponentCaptureDecl)d&&d in fd.captures&&fd.isConsumedCapture(d)) f.take(d);
		}
		void defined(Expression lhs){
			lhs=bare(lhs);
			if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) defined(x); return; }
			if(auto ve=cast(VectorExp)lhs){ foreach(x;ve.e) defined(x); return; }
			if(auto cat=cast(CatExp)lhs){ defined(cat.e1); defined(cat.e2); return; }
			if(auto id=cast(Identifier)lhs){ f.put(id.meaning); return; }
			// (A component that is put back: the variable can have another type from here on.)
			if(cast(IndexExp)lhs||cast(SliceExp)lhs) if(auto id=rootOf(lhs)) f.turn(id.meaning);
		}
		// (Where the body of a loop never gets to its end, what follows the loop has what was there before it.)
		bool rounds(CompoundExp c,Declaration counter){
			import ast.semantic_: definitelyReturns;
			auto g=f;
			g.vars=f.vars.dup;
			if(counter) g.put(counter);
			immutable found=frameBlock(c,null,at,g);
			if(found||!definitelyReturns(c)) f=g;
			return found;
		}
		if(auto ls=loweredReverse(e)){ foreach(x;ls) if(walk(x)) return true; return false; }
		if(auto fd=cast(FunctionDef)e){ if(!fd.body_) return false; f.put(fd); taken(fd); return false; }
		if(cast(Declaration)e) return false;
		if(auto c=cast(CompoundExp)e) return frameBlock(c,null,at,f);
		if(auto le=cast(LetExp)e) return frameBlock(le.s,le.e,at,f);
		if(auto we=cast(WithExp)e){
			if(walk(we.trans)||walk(we.bdy)||walk(we.itrans)) return true;
			foreach(r;we.replacements) f.turn(r.new_);
			return false;
		}
		if(auto ce=cast(CommaExp)e) return walk(ce.e1)||walk(ce.e2);
		if(auto ie=cast(IteExp)e){
			if(walk(ie.cond)) return true;
			auto g=f, h=f;
			g.vars=f.vars.dup; h.vars=f.vars.dup;
			if(frameBlock(ie.then,null,at,g)){ f=g; return true; }
			if(frameBlock(ie.othw,null,at,h)){ f=h; return true; }
			import ast.semantic_: definitelyReturns;
			f=ie.then&&ie.othw&&definitelyReturns(ie.then)?h:g;
			return false;
		}
		if(auto vfe=cast(VectorForExp)e){
			// (What it goes through, and then the calls that it makes.)
			if(vfe.fe){
				if(auto r=vfe.fe.aggr.isRange()){ if(walk(r.left)||walk(r.step)||walk(r.right)) return true; }
				else if(auto cnt=vfe.fe.aggr.isContainer()) if(walk(cnt.e)) return true;
			}
			if(vfe.fd) taken(vfe.fd);
			return e is at;
		}
		if(auto fe=cast(ForExp)e){
			if(auto r=fe.aggr.isRange()) if(walk(r.left)||walk(r.step)||walk(r.right)) return true;
			return rounds(fe.bdy,fe.loopVar);
		}
		if(auto we=cast(WhileExp)e) return walk(we.cond)||rounds(we.bdy,null);
		if(auto re=cast(RepeatExp)e) return walk(re.num)||rounds(re.bdy,null);
		if(auto dw=cast(DoWhileExp)e){
			auto sc=dw.bdy.blscope_;
			if(sc){ foreach(d;sc.forgottenVarsOnEntry) f.take(d); foreach(d;sc.splitVars) f.turn(d); }
			foreach(x;dw.bdy.s) if(walk(x)) return true;
			if(walk(dw.cond)) return true;
			if(dw.reset){
				auto g=f;
				g.vars=f.vars.dup;
				if(frameBlock(dw.reset,null,at,g)){ f=g; return true; }
			}
			if(dw.exitScope){ foreach(d;dw.exitScope.forgottenVarsOnEntry) f.take(d); frameClose(dw.exitScope,f); }
			return false;
		}
		if(auto de=cast(DefineExp)e){
			if(de.isSwap) return false;
			if(walk(de.e2)) return true;
			foreach(w;de.witnesses) f.put(w);
			defined(de.e1);
			foreach(r;de.replacements) f.turn(r.new_);
			return false;
		}
		if(auto ae=cast(AAssignExp)e){
			if(walk(ae.e2)) return true;
			if(auto se=cast(AssignExp)ae){ foreach(w;se.witnesses) f.put(w); defined(se.e1); }
			foreach(r;ae.replacements) f.turn(r.new_);
			return false;
		}
		if(auto ce=cast(CallExp)e){
			if(auto d=dispatch(ce)){
				auto g=f;
				g.vars=f.vars.dup;
				if(frameWalk(d,at,g)){ f=g; return true; }
			}
			if(ce.argumentsFirst){ if(walk(ce.arg)||walk(ce.e)) return true; }
			else if(walk(ce.e)||walk(ce.arg)) return true;
			if(e is at) return true;
			if(ce.newFunctionVar) f.put(ce.newFunctionVar);
			return false;
		}
		if(auto le=cast(LambdaExp)e){ if(le.fd) taken(le.fd); return false; }
		if(auto id=cast(Identifier)e){
			if(id.constLookup||id.implicitDup||!id.meaning) return false;
			if(id.lazyCapture) if(auto fd=cast(FunctionDef)id.meaning){ taken(fd); return false; }
			f.take(id.meaning);
			return false;
		}
		if(auto oe=cast(OpenExp)e){
			if(walk(oe.e)) return true;
			if(oe.declares) foreach(w;oe.witnesses) f.put(w);
			return false;
		}
		if(auto ta=cast(TypeAnnotationExp)e) return walk(ta.e);
		if(e.type&&isTypeTy(e.type)) return false;
		foreach(x;e.components) if(walk(x)) return true;
		return false;
	}
	// The variables of the function being emitted at the call `at`, and those that it holds.
	FunctionDef frameFunction(){ return cur.merged?templateBody(cur.fd):cur.fd; }
	Declaration[] frameAt(Expression at){
		auto fd=frameFunction();
		FrameVars start;
		if(fd.isNested) foreach(d;contextDecls(fd)) start.put(d);
		foreach(p;fd.params) start.put(p);
		foreach(p;fd.params) foreach(w;p.witnesses) start.put(w);
		auto f=start;
		f.vars=start.vars.dup;
		if(frameWalk(fd.body_,at,f)) return f.vars;
		// (A call that the program does not have there, of a function in the type of a value: what there is before the
		// innermost part of the program that the call is made for.)
		immutable before=frameBefore;
		frameBefore=true;
		scope(exit) frameBefore=before;
		foreach_reverse(x;translating){
			f=start;
			f.vars=start.vars.dup;
			if(frameWalk(fd.body_,x,f)) return f.vars;
		}
		return start.vars;
	}
	// What a function was given of the variables around it, where it has given its own ones other values since.
	string[string] heldBefore;
	void keepHeld(FunctionDef fd){
		heldBefore=null;
		if(!fd.isNested) return;
		bool[string] changed;
		void target(Expression e){
			e=bare(e);
			if(auto tpl=cast(TupleExp)e){ foreach(x;tpl.e) target(x); return; }
			if(auto ve=cast(VectorExp)e){ foreach(x;ve.e) target(x); return; }
			if(auto cat=cast(CatExp)e){ target(cat.e1); target(cat.e2); return; }
			if(auto id=rootOf(e)) if(id.meaning) changed[id.meaning.getName]=true;
		}
		walk(fd.body_,(x){
			if(auto de=cast(DefineExp)x) target(de.e1);
			else if(auto ae=cast(AAssignExp)x) target(ae.e1);
			else if(auto fe=cast(ForExp)x) if(fe.loopVar) changed[fe.loopVar.getName]=true;
		});
		foreach(d;contextDecls(fd)) if(d.getName in changed){
			auto type=typeForDecl(d);
			if(!type) continue;
			type=rt(type);
			if(isFunTy(type)||typeLike(type)||isQuantum(type)||isUnit(type)) continue;
			auto t=cty(type,fd);
			auto tmp=freshLocal(t);
			line(tmp~" = slqDup("~readLocal(d.getName,t,false)~");");
			heldBefore[d.getName]=tmp;
		}
	}
	// Prints what a variable of the function being emitted has.
	string frameValue(Declaration d,Expression at,bool before=false){
		auto savedRefs=refs, savedHoles=holes, savedSource=shapeSource;
		scope(exit){ refs=savedRefs; holes=savedHoles; shapeSource=savedSource; }
		refs=false; holes=null;
		auto type=typeForDecl(d);
		if(!type) unsupported(at,"`dump` where there is a variable without a type (`"~d.getName~"`)");
		type=rt(type);
		if(typeLike(type)){
			Expression bound=null;
			for(auto x=d;x&&!bound;x=x.splitFrom) for(auto e=env;e&&!bound;e=e.parent) if(auto p=x in e.types) bound=*p;
			if(!bound){
				// (One that is defined in the function: see `typeDefinition`.)
				auto tv=CTy(K.tuple);
				tv.typeVal=true;
				if(slotKey(d.getName,tv) in locals) return "slqPut("~readLocal(d.getName,tv,false)~".text);";
			}
			return printTypeValue(bound,at);
		}
		auto id=new Identifier(d.name.id);
		id.meaning=d; id.type=typeForDecl(d); id.loc=at.loc; id.constLookup=true; id.scope_=d.scope_;
		id.setSemCompleted();
		if(isFunTy(type)){
			auto s=shapeOf(id);
			if(!s) unsupported(at,"`dump` where there is a function that is not known (`"~d.getName~"`)");
			auto t=fnTy(s);
			if(fnQ(t)&&isQuantum(type)&&treeKey(d.getName,t) in treeDefined){ refs=true; return printClosure(s,tree(d.getName,t),spentFn(type)); }
			return printClosure(s,expr(id),spentFn(type));
		}
		shapeSource=(long[] place)=>heldAt(d,place);
		// (The components that the statements around have taken out of it.)
		foreach(c;takenOut~stillOut) if(rootOf(c)&&rootOf(c).meaning&&rootOf(c).meaning.getName==d.getName){
			string[] path;
			string number(Expression a){ BigInt k; return constValue(a,k)&&k>=0?text(k):"("~exprAs(a,CTy(K.big,0,true))~").toLong()"; }
			bool same=true;
			for(auto x=c;;){
				if(auto ie=cast(IndexExp)x){ if(isQuantum(ty(ie.a))){ same=false; break; } path=number(ie.a)~path; x=ie.e; }
				else if(auto se=cast(SliceExp)x){
					// (Of a slice of a slice, or a component of one, nothing is said.)
					if(x !is c||cast(SliceExp)se.e||isQuantum(ty(se.l))||isQuantum(ty(se.r))){ same=false; break; }
					path=[number(se.l)~".."~number(se.r)];
					x=se.e;
				}else break;
			}
			if(path.length&&same) holes~=Hole("true",path);
		}
		auto t=cty(type,at);
		if(isUnit(type)) return printer(type,t.cname()~"()",false,true);
		if(before) if(auto was=d.getName in heldBefore) return printer(type,*was,false,true);
		if(!isQuantum(type)) return printer(type,readLocal(d.getName,t,false),false,true);
		refs=true;
		auto held=columnar(t)?column(d.getName,t):tree(d.getName,t);
		return printer(type,held,true);
	}
	// The variables that a function holds, as the simulator has them beside the function's own.
	string contextRecord(FunctionDef fd,Expression at){
		auto ann=fd.ftype.captureAnnotation;
		immutable moved=ann==CaptureAnnotation.moved||ann==CaptureAnnotation.once;
		auto code="putchar('{');";
		bool first=true;
		foreach(d;contextDecls(fd)){
			if(moved&&!cast(ComponentCaptureDecl)d&&d in fd.captures&&fd.isConsumedCapture(d)) continue;
			code~=" slqPut("~dString((first?"":",")~d.getName~" ↦ ")~"); "~frameValue(d,at,true);
			first=false;
		}
		return code~" putchar('}');";
	}
	string framed(Inst inst,string code,Expression at){ return effect(inst)&8?format("slqUnframed(slqFrame(%s),%s)",pushFrame(at),code):code; }
	// While a call runs that can get to a `dump`: what this function has, for that to print.
	string pushFrame(Expression at){
		auto fd=frameFunction();
		auto vars=frameAt(at);
		auto name=format("frame%s",kernelCounter++);
		line("void "~name~"(){"); indent++;
		foreach(x;passedSame) line(x);
		line("putchar('{'); bool sep=slqFrameParent();");
		string[] names;
		void entry(string name,string code){
			line("if(sep) putchar(','); sep=true; slqPut("~dString(name~" ↦ ")~"); "~code);
		}
		// (In the order in which they came: what the function holds, that as a whole, its parameters, its variables.)
		Declaration[] held=fd.isNested?contextDecls(fd).array.to!(Declaration[]):null;
		bool context=!fd.isNested;
		foreach(d;vars){
			if(!context&&!held.canFind!(h=>h.getName==d.getName)){ entry(fd.contextName,contextRecord(fd,at)); context=true; }
			entry(d.getName,frameValue(d,at));
		}
		if(!context) entry(fd.contextName,contextRecord(fd,at));
		line("putchar('}');"); indent--;
		line("}");
		return "&"~name;
	}
	// (`said`: a statement that is printed after the state.)
	void emitDump(Expression at,Expression said=null){
		auto fd=frameFunction();
		immutable before=frameBefore;
		frameBefore=said !is null;
		scope(exit) frameBefore=before;
		auto vars=frameAt(at);
		vars.sort!((a,b)=>a.getName<b.getName);
		line("if(qDumpStart()){"); indent++;
		foreach(d;vars) line("slqPut("~dString(d.getName~" ↦ ")~"); "~frameValue(d,at)~" putchar('\\n');");
		immutable any=vars.length!=0;
		if(fd.isNested) line((any?"putchar('\\n'); ":"")~"slqPut("~dString(fd.contextName~" ↦ ")~"); "~contextRecord(fd,at)~" putchar('\\n');");
		line("if(slqFrames.length){ "~(any&&!fd.isNested?"putchar('\\n'); ":"")~"slqPut(\"`parent ↦ \"); slqFrameUp(); putchar('\\n'); }");
		line("qDumpEnd();");
		if(said) line("slqPut("~dString("\nSTATEMENT\n"~said.toString()~"\n\n")~");");
		indent--;
		line("}");
	}
	// `@[trace]`: the function and what it is given, when it starts. (`f[n](x)` for a function in brackets that is traced as well: both.)
	void sayCall(FunctionDef fd){
		auto name=fd.getName;
		if(!name.length){
			auto around=fd;
			while(around&&!around.getName.length) around=around.scope_?around.scope_.getFunction():null;
			name=(around?around.getName:"")~".lambda";
		}
		line(branch?"{ qSayStart();":"{"); indent++;
		line("slqPut("~dString(name)~");");
		if(fd.isSquare) line("putchar('[');");
		if(fd.isTuple){
			// (As a value of its type, a tuple, is printed: in brackets if the components are of one type.)
			immutable one=fd.params.length&&fd.params.all!(p=>pkey(rt(vty(p)),true)==pkey(rt(vty(fd.params[0])),true));
			line(one?"putchar('[');":"putchar('(');");
			foreach(i,p;fd.params) line((i?"putchar(','); ":"")~frameValue(p,fd));
			line(one?"putchar(']');":"putchar(')');");
		}else{
			auto t=unclassical(rt(vty(fd.params[0])));
			immutable several=!typeLike(t)&&(cast(ArrayTy)t||cast(VectorTy)t||t.isTupleTy()||isUnit(t));
			if(!several&&!fd.isSquare) line("putchar('(');");
			line(frameValue(fd.params[0],fd));
			if(!several&&!fd.isSquare) line("putchar(')');");
		}
		if(fd.isSquare) line("putchar(']');");
		line("putchar('\\n'); slqFlush();"); indent--;
		line("}");
	}
	// `--trace`: before the statement `s` runs. (A block does not run where no
	// basis state is left, as after a `return`: then nothing is printed.)
	void traced(Expression s){
		if(!tracing) return;
		// (Not one that computes a type: these run where the type is used.)
		auto f=FrameVars();
		frameBefore=true;
		scope(exit) frameBefore=false;
		if(frameWalk(frameFunction().body_,s,f)) emitDump(s,s);
	}
	// (After a `return` the simulator goes on with the rounds of the loops around it, on a state that is not there: it prints their numbers.)
	void delegate()[] openRounds; // of the loops around, innermost last
	void tracedLeft(string next,string goesOn,string what,string number){
		line(format("for (%s; %s; %s) {",next,goesOn,next)); indent++;
		tracedRound(what,number); indent--;
		line("}");
	}
	void tracedReturn(){ foreach_reverse(d;openRounds) d(); }
	void tracedRound(string what,string number){
		if(tracing) line("slqPut("~dString(what)~"); slqPut(("~number~").toString()); putchar('\\n');");
	}
	// Whether two values have the same type where their types say the same but
	// for the lengths of vectors that are computed: as D code that asks the
	// values, or `true` or `false` where the types settle it.
	// While a value of a union type is printed: what holds the witness, if it is a number.
	string[2][Id] witnessCode;
	bool numbersHere; // what is printed is printed where the variables are that its type mentions
	// A number in a type, as code: written with numbers and with what the unions around bind.
	string numberCode(Expression e){
		e=bare(e);
		if(auto id=cast(Identifier)e) if(auto c=id.id in witnessCode) return (*c)[1] !is null?(*c)[0]:null;
		BigInt v;
		if(cast(LiteralExp)e) return constValue(e,v)?bigLiteral(v):null;
		if(numbersHere) return "("~exprAs(e,CTy(K.big,0,true))~")";
		if(!cast(ABinaryExp)e) return null;
		auto be=cast(ABinaryExp)e;
		auto x=numberCode(be.e1), y=numberCode(be.e2);
		if(!x||!y) return null;
		if(cast(AddExp)e) return format("(%s+%s)",x,y);
		if(cast(MulExp)e) return format("(%s*%s)",x,y);
		if(cast(SubExp)e) return format("(%s-%s)",x,y);
		return null;
	}
	static string allOf(string[] cs){
		if(cs.canFind("false")) return "false";
		cs=cs.filter!(c=>c!="true").array;
		return cs.length?"("~cs.join("&&")~")":"true";
	}
	// Whether two types come out the same once their numbers are computed, as
	// code that computes them. Null if something in them has to be asked of a value.
	string sameNumbers(Expression a,Expression b){
		while(auto ct=cast(ClassicalTy)a) a=ct.inner;
		while(auto ct=cast(ClassicalTy)b) b=ct.inner;
		if(cast(UnionTy)a||cast(UnionTy)b) return null;
		if(pkey(a)==pkey(b)) return "true";
		string equal(Expression x,Expression y){
			auto cx=numberCode(x),cy=numberCode(y);
			return cx&&cy?format("(%s==%s)",cx,cy):null;
		}
		string both(string x,lazy string y){
			if(!x||x=="false") return x;
			auto z=y;
			return z?allOf([x,z]):null;
		}
		if(auto ia=isFixedIntTy(a)) if(auto ib=isFixedIntTy(b)) return ia.isSigned!=ib.isSigned?"false":equal(ia.bits,ib.bits);
		if(auto za=isℤmodTy(a)) if(auto zb=isℤmodTy(b)) return za.isStar!=zb.isStar?"false":equal(za.N,zb.N);
		auto av=cast(VectorTy)a,bv=cast(VectorTy)b;
		if(av&&bv) return both(sameNumbers(av.next,bv.next),equal(av.num,bv.num));
		if(auto aa=cast(ArrayTy)a) if(auto ba=cast(ArrayTy)b) return sameNumbers(aa.next,ba.next);
		auto at=av?null:a.isTupleTy(),bt=bv?null:b.isTupleTy();
		if(at&&bt){
			if(at.length!=bt.length) return "false";
			string r="true";
			foreach(i;0..at.length) r=both(r,sameNumbers(at[i],bt[i]));
			return r;
		}
		if(at&&bv||av&&bt){
			// (A tuple whose components come out the same is a vector.)
			auto tt=at?at:bt; auto vt=at?bv:av;
			auto n=numberCode(vt.num);
			string r=n?format("(%s==%s)",n,bigLiteral(BigInt(tt.length))):null;
			foreach(i;0..tt.length) r=both(r,sameNumbers(tt[i],vt.next));
			return r;
		}
		return "false";
	}
	// (`ta` and `tb`: how the values are laid out.)
	string sameType(Expression a,CTy ta,string va,Expression b,CTy tb,string vb){
		void member(ref Expression t,ref CTy lt,ref string v){
			for(;;){
				if(auto ct=cast(ClassicalTy)t) t=ct.inner;
				else if(auto ut=cast(UnionTy)t){ if(lt.pair){ v="("~v~").f0"; lt=lt.elems[0]; } t=ut.cod; }
				else break;
			}
		}
		if(numbersHere){
			try if(auto r=sameNumbers(a,b)) return r; catch(Unsupported){}
		}
		member(a,ta,va); member(b,tb,vb);
		if(pkey(a)==pkey(b)) return "true";
		// (Types that a value picks: the values say which they are.)
		if(ta.kind==K.sum||tb.kind==K.sum){
			static struct Of{ Expression type; CTy t; string v, tag; }
			Of[] each(Expression t,CTy lt,string v){
				if(lt.kind!=K.sum) return [Of(t,lt,v)];
				Of[] r;
				foreach(k,x;distinct(optionsOf(t))) r~=Of(x,lt.elems[k],format("(%s).f%s",v,k),format("(%s).tag==%s",v,k));
				return r;
			}
			string[] cs;
			foreach(x;each(a,ta,va)) foreach(y;each(b,tb,vb)){
				auto c=sameType(x.type,x.t,x.v,y.type,y.t,y.v);
				if(c=="false") continue;
				cs~="("~[x.tag,y.tag,c].filter!(z=>z.length&&z!="true").join("&&")~")";
			}
			return cs.length?"("~cs.join("||")~")":"false";
		}
		if(isFunTy(a)||isFunTy(b)) return "false";
		// (Integers of widths that are computed.)
		if(auto ia=isFixedIntTy(a)) if(auto ib=isFixedIntTy(b)){
			if(ia.isSigned!=ib.isSigned) return "false";
			auto x=numberCode(ia.bits), y=numberCode(ib.bits);
			return x&&y?format("(%s==%s)",x,y):"false";
		}
		if(auto za=isℤmodTy(a)) if(auto zb=isℤmodTy(b)){
			auto x=numberCode(za.N), y=numberCode(zb.N);
			return za.isStar==zb.isStar&&x&&y?format("(%s==%s)",x,y):"false";
		}
		static string count(CTy t,string v){ return t.kind==K.array?"("~v~").length":t.kind==K.bits?text(t.bits):t.kind==K.tuple?text(t.elems.length):null; }
		static string first(CTy t,string v){ return t.kind==K.array?"("~v~")[0]":t.kind==K.tuple&&t.elems.length?"("~v~").f0":null; }
		auto av=cast(VectorTy)a,bv=cast(VectorTy)b;
		if(av&&bv){
			// (In the type of a value, a length is a number.)
			auto la=count(ta,va),lb=count(tb,vb);
			if(!la||!lb) return "false";
			string inner="true";
			if(pkey(av.next)!=pkey(bv.next)){
				// The types of the components, asked of the first ones if there are any.
				auto fa=first(ta,va),fb=first(tb,vb);
				if(!fa||!fb) return "false";
				inner=sameType(av.next,ta.elems[0],fa,bv.next,tb.elems[0],fb);
				if(inner=="false") return "false";
				if(inner!="true") inner=format("(%s==0||%s)",la,inner);
			}
			if(ta.kind!=K.array&&tb.kind!=K.array) return la==lb?inner:"false";
			return allOf([format("%s==%s",la,lb),inner]);
		}
		auto aa=cast(ArrayTy)a,ba=cast(ArrayTy)b;
		if(aa&&ba&&ta.kind==K.array&&tb.kind==K.array){
			auto inner=sameType(aa.next,ta.elems[0],first(ta,va),ba.next,tb.elems[0],first(tb,vb));
			if(inner=="true"||inner=="false") return inner;
			return format("((%s).length==0||(%s).length==0||%s)",va,vb,inner);
		}
		auto at=av?null:a.isTupleTy(),bt=bv?null:b.isTupleTy();
		if(at&&bt&&at.length==bt.length&&ta.kind==K.tuple&&tb.kind==K.tuple){
			string[] cs;
			foreach(i;0..at.length) cs~=sameType(at[i],ta.elems[i],format("%s.f%s",va,i),bt[i],tb.elems[i],format("%s.f%s",vb,i));
			return allOf(cs);
		}
		return "false";
	}
}

// What every generated program needs. A program that is run is compiled
// against it as a module of its own, built once per compiler and flags;
// `--emit-d` writes one self-contained file.
immutable string runtime=q"EOD
import core.stdc.stdio : cprintf=printf, cputchar=putchar, fprintf, stderr, snprintf, fwrite, stdout;
import core.stdc.math : cos, sin, sqrt, atan2, floor, log10, pow, fabs;
import core.checkedint : adds, subs, muls;
import std.bigint : BigInt;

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

// A run-time error of the Silq program. `rendered` is the complete text for
// an error whose place in the source is known.
class SlqError: Exception{
	uint at;        // where: see `slqPlaces`
	uint[] calls;   // the calls that it happened in, the innermost first
	string said;    // what is said before it
	bool classical; // what failed has nothing to do with the basis state that it failed in: the highest bit of the place says so
	void*[] frames; // where the functions that were running go on
	bool worker;    // it happened in a thread that takes rows
	this(string msg,uint at=0){ super(msg); this.at=at&0x7fff_ffff; classical=at>>31!=0; frames=slqFramesNow(); worker=slqIsWorker; }
	// All that is told of it: the message with its place, and the calls that it
	// happened in. (A program around the module that `--emit-d` writes can ask for it.)
	string rendered(bool coloured=false){
		slqFindCalls(this);
		auto r=said~slqSays("error: ",msg,at,coloured);
		foreach(c;calls) r~=slqSays("note: ","called from here",c,coloured);
		return r;
	}
}
bool slqIsWorker;
void*[] slqFramesNow(){
	version(linux){
		for(size_t n=256;;n*=4){
			auto b=new void*[n];
			immutable k=backtrace(b.ptr,cast(int)n);
			if(k<n||n>=1<<24) return b[0..k];
		}
	}else return null;
}
version(linux) extern(C) nothrow @nogc int backtrace(void**,int);
// A function that has a frame of its own whatever it ends with: it is one of
// the functions that were running when what it calls last fails.
version(LDC){
	import ldc.attributes : llvmAttr;
	enum slqOwnFrame=llvmAttr("disable-tail-calls","true");
}else enum slqOwnFrame=0;
// The calls of Silq functions in the program, one per line: the line of the D
// program that has it, its place (see `slqPlaces`), with `!` if what it calls
// is of the library, and what it calls. And from which line on the program is
// in which function (`-`: none of these).
__gshared string slqCalls, slqFunctions, slqModule;
// Finds out which calls an error happened in: the addresses that they return
// to, put through the compiler's table of lines. (`addr2line` comes with the
// linker. Without it the calls are not told.)
void slqFindCalls(SlqError e){
	version(linux){
		import core.sys.linux.link : dl_iterate_phdr, dl_phdr_info;
		import core.sys.posix.stdio : popen, pclose;
		import core.sys.posix.unistd : getpid;
		import core.stdc.stdio : fgets;
		import std.array : split;
		import std.conv : to;
		import std.format : format;
		import std.string : fromStringz, lastIndexOf, strip, endsWith, startsWith;
		if(!slqCalls.length||!e.frames.length) return;
		string[string] calls; // the place of the call, by its line and by what is called
		foreach(l;slqCalls.split('\n')) if(l.length){ auto w=l.split(' '); calls[w[0]~" "~w[2]]=w[1]; }
		size_t[] starts; string[] names;
		foreach(l;slqFunctions.split('\n')) if(l.length){ auto w=l.split(' '); starts~=to!size_t(w[0]); names~=w[1]; }
		string functionAt(size_t line){
			size_t lo=0, hi=starts.length; // of those before `lo` the lines are not after it
			while(lo<hi){ immutable m=(lo+hi)/2; if(starts[m]<=line) lo=m+1; else hi=m; }
			return lo?names[lo-1]:"-";
		}
		static size_t base;
		extern(C) static int first(dl_phdr_info* i,size_t,void*) nothrow @nogc{ base=cast(size_t)i.dlpi_addr; return 1; }
		dl_iterate_phdr(&first,null);
		// The lines of the program that an address is in, the innermost first (0: not of the program).
		size_t[][size_t] found;
		size_t[] ask;
		foreach(f;e.frames){
			immutable a=cast(size_t)f-base-1;
			if(cast(size_t)f>base&&a !in found){ found[a]=null; ask~=a; }
		}
		foreach(k;0..(ask.length+999)/1000){
			auto command=format("addr2line -a -i -e /proc/%s/exe",getpid());
			foreach(a;ask[k*1000..k*1000+1000<ask.length?k*1000+1000:ask.length]) command~=format(" 0x%x",a);
			auto pipe=popen((command~" 2>/dev/null\0").ptr,"r");
			if(pipe is null) return;
			scope(exit) pclose(pipe);
			char[8192] buf;
			size_t now=0;
			while(fgets(buf.ptr,buf.length,pipe) !is null){
				auto l=buf.ptr.fromStringz.strip;
				if(l.startsWith("0x")){ now=to!size_t(l[2..$],16); continue; }
				size_t line=0;
				immutable colon=l.lastIndexOf(':');
				if(colon>=0&&l[0..colon].endsWith(slqModule)) foreach(c;l[colon+1..$]){ if(c<'0'||c>'9') break; line=line*10+(c-'0'); }
				found[now]~=line;
			}
		}
		string inner="-"; // the function that what is around it called
		foreach(f;e.frames) if(auto lines=cast(size_t)f-base-1 in found) foreach(line;*lines){
			if(inner!="-") if(auto c=to!string(line)~" "~inner in calls){
				immutable library=(*c)[$-1]=='!';
				immutable at=to!uint(library?(*c)[0..$-1]:*c);
				if(library&&!e.calls.length) e.at=at;
				else if(at) e.calls~=at;
			}
			inner=line?functionAt(line):"-";
		}
	}
}
noreturn slqFail(string msg,uint at=0){ throw new SlqError(msg,at); }
// The places in the Silq files that a message may have to name, one per line:
// the file, the line and the column, which of the lines of `slqLines` that is,
// and what goes under it to mark the place. Looked at only if something fails.
__gshared string slqPlaces, slqLines;
string slqSays(string kind,string msg,uint at,bool coloured){
	import std.array : split;
	import std.string : indexOf;
	import std.conv : to;
	static string[] places, lines;
	if(places is null){ places=slqPlaces.split('\n'); lines=slqLines.split('\n'); }
	if(!at||at>places.length) return "(location missing): "~kind~msg~"\n";
	auto p=places[at-1].split('\t'), line=lines[to!size_t(p[1])];
	auto marks=places[at-1][p[0].length+p[1].length+2..$];
	if(!coloured) return p[0]~": "~kind~msg~"\n"~line~"\n"~marks~"\n";
	// (As the simulator writes to a terminal.)
	immutable k=marks.indexOf('^');
	return "\033[1m"~p[0]~": "~(kind=="error: "?"\033[31m":"\033[30m")~kind~"\033[0m\033[1m"~msg~"\033[0m\n"~line~"\n"~marks[0..k]~"\033[1m\033[32m"~marks[k..$]~"\n\033[0m\n";
}
void slqReport(SlqError e){
	import core.stdc.stdio : fflush;
	bool terminal=false;
	version(Posix){ import core.sys.posix.unistd : isatty; terminal=isatty(2)==1; }
	auto text=e.rendered(terminal);
	fwrite(text.ptr,1,text.length,stderr);
	fflush(stderr);
}
// The type ⊥ has no value. What is computed as one fails on the way, or
// here: an index that the types know to be out of range, a conversion to ⊥.
struct Never{ int opCmp(const Never o)const{ return 0; } }
T slqNever(T)(Never v){ assert(0,"slq: a value of the type ⊥"); }
Never slqNeverOf(A...)(bool index,uint at,A a){
	if(index) slqFail("index out of bounds",at);
	assert(0,"slq: a value of the type ⊥");
}
Never slqNoValue(V)(V v,string msg,uint at){ throw new SlqError(msg,at); }
noreturn slqFailAfter(string said,string msg,uint at){ auto e=new SlqError(msg,at); e.said=said; throw e; }
void slqBitWidth(long n,bool positive,uint at){
	if(n<0) slqFail("fixed-with integer width is negative",at);
	if(positive&&n==0) slqFail("conversion from 𝔹 to fixed-width integer requires positive width",at);
}
noreturn slqIndexFail(long i,size_t n,uint at=0){ throw new SlqError("index out of bounds",at); }
T slqAssertAs(T)(long c,uint at){ slqAssert(c,at); return T.init; }
void slqAssert(long c,uint at){ if(!c) throw new SlqError("assertion failure",at); }

// Functions that call themselves go deep: the simulator goes on with a new
// stack when one is full. Here the program, and each thread that takes rows,
// has one stack that is large to begin with; it is address space, of which
// only what is used costs memory. Where there is not that much to be had, a
// smaller one does.
size_t slqStackSize(){
	size_t memory=size_t(8)<<30;
	version(Posix){
		import core.sys.posix.unistd : sysconf, _SC_PAGESIZE, _SC_PHYS_PAGES;
		immutable pages=sysconf(_SC_PHYS_PAGES), page=sysconf(_SC_PAGESIZE);
		if(pages>0&&page>0) memory=cast(size_t)pages*page;
	}
	immutable size=memory/4;
	return (size<(size_t(16)<<30)?size:size_t(16)<<30)&~size_t(0xffff);
}
Thread slqDeepThread(void delegate() dg,size_t size){
	for(;;size/=4){
		auto thread=new Thread((){ slqGuardStack(); dg(); },size<(size_t(1)<<20)?0:size);
		try return thread.start();
		catch(Throwable t){ if(size<(size_t(1)<<20)) throw t; }
	}
}
// Where a stack does end, the program says so. (The system reports it as
// memory that is not there; the page below a stack never is.)
version(linux){
	import core.sys.posix.pthread : pthread_t, pthread_attr_t;
	extern(C) nothrow @nogc int pthread_getattr_np(pthread_t,pthread_attr_t*);
}
version(linux) void slqGuardStack(){
	import core.sys.posix.signal;
	import core.sys.posix.pthread;
	import core.stdc.stdlib : malloc;
	static size_t low; // the end of the stack of this thread
	extern(C) static nothrow void handler(int,siginfo_t* info,void*){
		import core.sys.posix.unistd : write, _exit;
		import core.stdc.stdio : fflush;
		immutable at=cast(size_t)info.si_addr;
		if(low&&at+(size_t(1)<<20)>=low&&at<low+(size_t(1)<<16)){
			fflush(stdout);
			static immutable text="error: stack overflow\n";
			write(2,text.ptr,text.length);
			_exit(1);
		}
		signal(SIGSEGV,SIG_DFL); // (again, for what it is)
	}
	pthread_attr_t attr;
	void* base;
	size_t size;
	if(pthread_getattr_np(pthread_self(),&attr)!=0) return;
	pthread_attr_getstack(&attr,&base,&size);
	pthread_attr_destroy(&attr);
	low=cast(size_t)base;
	stack_t alt;
	alt.ss_size=65536; alt.ss_sp=malloc(alt.ss_size);
	if(alt.ss_sp is null||sigaltstack(&alt,null)!=0) return;
	sigaction_t action;
	action.sa_sigaction=&handler;
	action.sa_flags=SA_SIGINFO|SA_ONSTACK;
	sigemptyset(&action.sa_mask);
	sigaction(SIGSEGV,&action,null);
}else void slqGuardStack(){}
int slqMain(string[] args,void function()[] entries){
	int status=1;
	slqDeepThread((){
		try status=slqProgram(args,entries);
		catch(Throwable t){
			import core.exception : OutOfMemoryError;
			import core.stdc.stdio : fflush;
			fflush(stdout);
			auto text=cast(OutOfMemoryError)t?"error: out of memory\n":t.toString()~"\n";
			fwrite(text.ptr,1,text.length,stderr);
		}
	},slqStackSize()).join();
	return status;
}
__gshared bool slqJsonStream; // built for `--print-format=json-stream`
string slqQuoted(string s){
	string r="\"";
	foreach(c;s){ if(c=='"'||c=='\\') r~='\\'; r~=c; }
	return r~"\"";
}
// Options of the generated program; slq2d passes its own on.
int slqProgram(string[] args,void function()[] entries){
	import std.random : rndGen;
	import std.conv : to;
	import std.algorithm : startsWith;
	import std.array : split;
	ulong repeat=1;
	qConfigure();
	foreach(a;args[1..$]){
		try{
			if(a.startsWith("--repeat=")) repeat=to!ulong(a[9..$]);
			else if(a.startsWith("--seed=")) rndGen.seed(to!uint(a[7..$]));
			else if(a.startsWith("--threads=")) qWanted=to!size_t(a[10..$]);
			else if(a=="--style=compact"||a=="--style=pretty") qFmtCompact=a=="--style=compact";
			else if(a=="--coords=cartesian"||a=="--coords=polar") qFmtCartesian=a=="--coords=cartesian";
			else if(a=="--top"){ qFmtTop=true; qFmtTerms=size_t.max; }
			else if(a.startsWith("--top=")){ qFmtTop=true; qFmtTerms=to!size_t(a[6..$]); }
			else if(a.startsWith("--parallel-rows=")) qParallelRows=to!size_t(a[16..$]);
			else{ fprintf(stderr,"error: unknown option %.*s\n",cast(int)a.length,a.ptr); return 1; }
		}catch(Exception){ fprintf(stderr,"error: bad value in %.*s\n",cast(int)a.length,a.ptr); return 1; }
	}
	int errors=0;
	foreach(_;0..repeat) foreach(entry;entries){
		try{ entry(); if(qProjecting&&!slqJsonStream) qPrintError(); }
		catch(SlqError e){
			import core.stdc.stdio : fflush;
			fflush(stdout);
			slqReport(e);
			if(slqJsonStream) slqPut(`{"event":"error","message":`~slqQuoted(e.msg)~"}\n");
			errors++;
		}
	}
	qReport();
	return errors?1:0;
}
Z slqCount(T)(T v,long n){ return Z(n); }
// Where a loop from `lo` to `hi` ends: the numbers of the rounds are taken to
// be small, which they are for 2^56 rounds, or longer than anything runs.
enum slqMostRounds=1L<<56;
pragma(inline,true) long slqEnd(Z hi){ return hi.small?hi.val:slqFarEnd(hi); }
// A loop whose first number may be a large one: then the counter goes on from
// there, and else from 0.
pragma(inline,true) long slqStart(ref Z from){ if(!from.small) return 0; immutable i=from.val; from=Z(0L); return i; }
pragma(inline,true) long slqEnd(Z hi,Z from){ return slqEnd(from.raw==0?hi:slqSub(hi,from)); }
pragma(inline,true) Z slqFrom(Z from,long i){ return from.raw==0?Z(i):slqAdd(from,Z(i)); }
long slqFarEnd(Z hi){ return hi<Z(long.min)?long.min:hi>Z(long.max)?long.max:hi.big.toLong(); }
pragma(inline,true) long slqRounds(long lo,long hi){ return hi>lo&&cast(ulong)hi-cast(ulong)lo>slqMostRounds?lo+slqMostRounds:hi; }
pragma(inline,true) void slqRoundsEnd(long hi,long end){ if(hi!=end) slqFail("too many rounds of a loop"); }
// Which of two values of one type comes first: -1, 0 or 1.
int slqOrd(T)(T a,T b){
	static if(is(T==E[],E)){
		foreach(i;0..(a.length<b.length?a.length:b.length)) if(auto c=slqOrd(a[i],b[i])) return c;
		return a.length<b.length?-1:a.length>b.length;
	}else static if(__traits(hasMember,T,"opCmp")){
		auto c=a.opCmp(b);
		return c<0?-1:c>0;
	}else static if(is(T==struct)){
		foreach(i,_;a.tupleof) if(auto c=slqOrd(a.tupleof[i],b.tupleof[i])) return c;
		return 0;
	}else return a<b?-1:a>b;
}
pragma(inline,true){
	long slqAdd(long a,long b){ return cast(long)(cast(ulong)a+cast(ulong)b); }
	long slqSub(long a,long b){ return cast(long)(cast(ulong)a-cast(ulong)b); }
	long slqMul(long a,long b){ return cast(long)(cast(ulong)a*cast(ulong)b); }
	long slqAnd(long a,long b){ return a&b; }
	long slqOr(long a,long b){ return a|b; }
	long slqXor(long a,long b){ return a^b; }
	long slqZx(long v,int n){ return cast(long)(cast(ulong)v&((1UL<<n)-1)); }
	long slqSx(long v,int n){ return cast(long)(cast(ulong)v<<(64-n))>>(64-n); }
	// An index or a count as a machine integer; what does not fit is out of every range.
	long slqIdx(long i){ return i; }
	long slqIdx(Z i){ return i.small?i.val:(i<Z(0)?long.min:long.max); }
}
// An element type without `const`, at any depth.
template slqPlain(T){
	import std.traits : Unqual;
	static if(is(T==E[],E)) alias slqPlain=slqPlain!E[];
	else alias slqPlain=Unqual!T;
}
slqPlain!T slqAt(T,I)(const(T)[] a,I index,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=a.length) slqIndexFail(i,a.length,at);
	return cast(slqPlain!T)a[cast(size_t)i];
}
// (For an index that is quantum, the simulator looks first whether there is anything at all.)
slqPlain!T slqAtAny(T,I)(const(T)[] a,I index,uint at=0){
	if(!a.length) slqFail("array index out of bounds",at);
	return slqAt(a,index,at);
}
void slqSet(T,I)(T[] a,I index,T v,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=a.length) slqIndexFail(i,a.length,at);
	a[cast(size_t)i]=v;
}
// Where a component lies, to be read and written.
ref T slqRef(T,I)(T[] a,I index,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=a.length) slqIndexFail(i,a.length,at);
	return a[cast(size_t)i];
}
// A value that was taken out of a quantum variable leaves zeros behind, in
// the same layout.
void slqSwap(T)(ref T a,ref T b){ auto t=a; a=b; b=t; }
Mod slqDummyMod(Z n,bool star,uint at=0){
	if(star&&n==Z(0)) slqFail("argument of `ℤstar` cannot be `0`",at);
	return Mod(n,Z(0));
}
Z slqBitNot(Z a){ return -a-Z(1); }
long slqSwapBits(I,J)(long v,I index,J jndex,long n,uint at=0){
	immutable i=slqIdx(index), j=slqIdx(jndex);
	if(i<0||i>=n) slqIndexFail(i,cast(size_t)n,at);
	if(j<0||j>=n) slqIndexFail(j,cast(size_t)n,at);
	immutable a=(cast(ulong)v>>i)&1, b=(cast(ulong)v>>j)&1;
	if(a==b) return v;
	return cast(long)(cast(ulong)v^(1UL<<i)^(1UL<<j));
}
Z slqSwapBitsZ(I,J)(Z v,I index,J jndex,long n,bool signed,uint at=0){
	immutable i=slqIdx(index), j=slqIdx(jndex);
	if(i<0||i>=n) slqIndexFail(i,cast(size_t)n,at);
	if(j<0||j>=n) slqIndexFail(j,cast(size_t)n,at);
	immutable a=slqBitZ(v,i,n,at), b=slqBitZ(v,j,n,at);
	if(a==b) return v;
	return slqSetBitZ(slqSetBitZ(v,i,b,n,signed,at),j,a,n,signed,at);
}
void slqZeroOut(T)(ref T v){
	static if(is(T==long)) v=0;
	else static if(is(T==Z)) v=Z(0);
	else static if(is(T==Mod)) v.v=Z(0);
	else static if(is(T==E[],E)){ foreach(ref x;v) slqZeroOut(x); }
	else static if(is(T==struct)&&!is(T==Q)&&!is(T==R)&&!is(T==X)){ foreach(ref x;v.tupleof) slqZeroOut(x); }
}
// Zeros of the shape of a value, each of the kind of number that is there.
T slqDummyLike(T)(T v){
	static if(is(T==long)) return 0;
	else static if(is(T==Z)) return Z(0);
	else static if(is(T==Q)) return Q(Z(0));
	else static if(is(T==R)) return v.flt?R.of(0.0):R(Q(Z(0)));
	else static if(is(T==X)) return v.cx?X.of(0.0,0.0):X(slqDummyLike(v.r));
	else static if(is(T==Mod)){ Mod r=v; r.v=Z(0); return r; }
	else static if(is(T==E[],E)){ auto r=new E[v.length]; foreach(i,ref x;v) r[i]=slqDummyLike(cast(E)x); return r; }
	else static if(is(T==struct)){ T r; foreach(i,ref x;v.tupleof) r.tupleof[i]=slqDummyLike(x); return r; }
	else static assert(0,"no zeros of "~T.stringof);
}
// Components side by side are replaced by the components of a value.
void slqSetSlice(T)(T[] a,Z lo,Z hi,T[] v,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	if(l<0||l>r||r>a.length) slqFail("slice out of bounds",at);
	if(v.length!=r-l) slqFail("length mismatch in slice assignment",at);
	auto src=v.dup;
	foreach(k,ref x;a[cast(size_t)l..cast(size_t)r]) x=src[k];
}
long slqWidth(Z lo,Z hi){ return slqIdx(hi)-slqIdx(lo); }
void slqSliceCheck(long l,long r,size_t n,uint at=0){
	if(r>cast(long)n) slqFail("slice upper bound exceeds array length",at);
	if(l>r) slqFail("slice lower bound exceeds slice upper bound",at);
	if(l<0) slqFail("slice lower bound is negative",at);
}
long slqBitsOf(long w,Z lo,Z hi,long n,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	slqSliceCheck(l,r,cast(size_t)n,at);
	immutable m=r-l;
	if(m==0) return 0;
	return m>=64?w:cast(long)((cast(ulong)w>>l)&((1UL<<m)-1));
}
// The same as an array, and as a word of `want` bits (`first`: the place of the slice, if it has one of its own).
long[] slqBitsSlice(long w,Z lo,Z hi,long n,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	slqSliceCheck(l,r,cast(size_t)n,at);
	auto a=new long[cast(size_t)(r-l)];
	foreach(i,ref x;a) x=cast(long)(cast(ulong)w>>(l+i)&1);
	return a;
}
long slqBitsJoined(int want,long w,Z lo,Z hi,long n,uint first=0,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	slqSliceCheck(l,r,cast(size_t)n,first?first:at);
	if(r-l!=want) slqFail("length mismatch for conversion to vector",at);
	return want>=64?w:want==0?0:cast(long)((cast(ulong)w>>l)&((1UL<<want)-1));
}
long slqSetBits(long w,Z lo,Z hi,long v,long n,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	if(l<0||l>r||r>n) slqFail("slice out of bounds",at);
	immutable m=r-l;
	if(m==0) return w;
	immutable mask=m>=64?ulong.max:((1UL<<m)-1);
	return cast(long)((cast(ulong)w&~(mask<<l))|((cast(ulong)v&mask)<<l));
}
T[] slqSlice(T)(T[] a,Z lo,Z hi,uint at=0){
	immutable l=slqIdx(lo), r=slqIdx(hi);
	slqSliceCheck(l,r,a.length,at);
	return a[cast(size_t)l..cast(size_t)r];
}
// Where `h ~ t := a` splits an array of n elements; -1 for a part of unknown length.
size_t slqSplit(size_t n,long first,long second,uint at=0){
	import std.format : format;
	if(first>=0&&second>=0){ if(first+second!=n) slqFail(format("incompatible lengths for split: %s + %s ≠ %s",first,second,n),at); return cast(size_t)first; }
	immutable need=first>=0?first:second;
	if(need>n) slqFail(format("need at least %s elements to split, only got %s",need,n),at);
	return cast(size_t)(first>=0?first:n-second);
}
void slqCheckLength(T)(const(T)[] a,long n,bool vector=false,uint at=0){ if(a.length!=n) slqFail(vector?"length mismatch for conversion to vector":"length mismatch for conversion to tuple",at); }
void slqSameLengths(T)(ref T a,ref T b,uint at){
	static if(is(T==E[],E)){
		if(a.length!=b.length) slqFail("inconsistent array lengths for forget",at);
		static if(is(E==F[],F)||is(E==struct)) foreach(i,ref x;a) slqSameLengths(x,b[i],at);
	}else static if(is(T==struct)&&__traits(hasMember,T,"f0")) foreach(i,ref x;a.tupleof) slqSameLengths(x,b.tupleof[i],at);
}
Z slqBitsOfWidth(Z v,long have,long want,uint at=0){ if(have!=want) slqFail("length mismatch for conversion to fixed-size integer",at); return v; }
T[] slqCheckVector(T)(T[] a,Z n,uint at=0){ if(Z(cast(long)a.length)!=n) slqFail("length mismatch for conversion to vector",at); return a; }
void slqCheckPattern(size_t have,size_t want,uint at=0){ if(have!=want) slqFail("length mismatch for pattern matching against array",at); }
long slqArrToBits(const(long)[] a,int n,uint at=0){
	if(a.length!=n) slqFail("length mismatch for conversion to vector",at);
	long r=0;
	foreach(i,x;a) r|=cast(long)((cast(ulong)x&1)<<i);
	return r;
}
bool slqSameU64(long u,long s){ return s>=0&&u==s; }
long slqNSub(long a,long b,uint at=0){ if(a<b) slqFail("result of sub is negative",at); return a-b; }
long slqNSubU(long a,long b,uint at=0){ if(cast(ulong)a<cast(ulong)b) slqFail("result of sub is negative",at); return a-b; }
// A copy that shares nothing with the original, where Silq duplicates a value.
// A type as a value: the text that the simulator prints for it.
struct SlqType{ string text; }
// A number in the text of a type that could be one for which the frontend writes the type another way.
Z slqTypeNumber(Z v,uint at=0){
	if(v<Z(2)) slqFail("slq2d: unsupported: the text of a type with a number in it that is computed and less than 2",at);
	return v;
}
// A call of a function that is not there: what would have given the function has failed before.
T slqNoFunction(T)(uint at=0){ slqFail("call of a function that is not there",at); assert(0); }
// A type without `const`, also for the arrays inside an array.
template SlqPlain(T){
	import std.traits : Unqual;
	static if(is(Unqual!T==string)) alias SlqPlain=string;
	else static if(is(Unqual!T==E[],E)) alias SlqPlain=SlqPlain!E[];
	else alias SlqPlain=Unqual!T;
}
// (See `sameParts`.)
bool slqAllSame(alias same,T)(T a,T b){
	if(a.length!=b.length) return false;
	foreach(i;0..a.length) if(!same(a[i],b[i])) return false;
	return true;
}
auto slqDup(T)(T v){
	import std.traits : Unqual;
	static if(is(T==string)) return v;
	else static if(is(T==E[],E)){
		alias U=SlqPlain!E;
		static if(is(U==long)||is(U==Z)||is(U==Q)||is(U==R)||is(U==Mod)) return cast(U[])v.dup;
		else{ auto r=new U[v.length]; foreach(i,ref x;v) r[i]=slqDup(cast(U)x); return r; }
	}else static if(is(T==struct)&&!is(T==Z)&&!is(T==Q)&&!is(T==R)&&!is(T==Mod)){
		Unqual!T r;
		foreach(i,ref x;v.tupleof) r.tupleof[i]=slqDup(x);
		return r;
	}else return v;
}
// What is constant because it belongs to somebody else, as a part of something that is only read as well.
pragma(inline,true) T slqLent(T)(const T v){ return cast(T)v; }
// (Every one is a copy, so what is only lent can be given.)
auto slqFill(E)(Z count,E v,uint at=0){
	alias T=typeof(slqDup(v));
	immutable n=slqIdx(count);
	if(n<0) slqFail("negative array length",at);
	if(n==long.max) slqFail("value too large",at);
	import std.array : uninitializedArray;
	static if(is(T==long)||is(T==Z)) auto a=uninitializedArray!(T[])(cast(size_t)n);
	else auto a=new T[cast(size_t)n];
	foreach(ref x;a) x=slqDup(v);
	return a;
}
long slqBit(I)(long v,I index,int n,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=n) slqIndexFail(i,n,at);
	return cast(long)((cast(ulong)v>>cast(uint)i)&1);
}
long slqSetBit(I)(long v,I index,long b,int n,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=n) slqIndexFail(i,n,at);
	return cast(long)((cast(ulong)v&~(1UL<<cast(uint)i))|((cast(ulong)b&1)<<cast(uint)i));
}
// The same for a place that is known to be in the word.
pragma(inline,true) long slqBitIn(long v,long i,int n){
	debug(slqSmall) if(i<0||i>=n) slqFail("slq2d: an index that should be in range is not");
	return cast(long)((cast(ulong)v>>cast(uint)i)&1);
}
pragma(inline,true) long slqSetBitIn(long v,long i,long b,int n){
	debug(slqSmall) if(i<0||i>=n) slqFail("slq2d: an index that should be in range is not");
	return cast(long)((cast(ulong)v&~(1UL<<cast(uint)i))|((cast(ulong)b&1)<<cast(uint)i));
}
void slqPut(string s){
	if(slqCapture) slqBuf~=s;
	else fwrite(s.ptr,1,s.length,stdout);
}
void slqFlush(){ import core.stdc.stdio : fflush; fflush(stdout); }
// The functions that wait for a call which can get to a `dump`, the first one
// first: what prints the variables that each has. `slqFrameNow`: how many of
// them are around the one that is printing.
__gshared void delegate()[] slqFrames;
__gshared size_t slqFrameNow;
void slqFrameUp(){
	immutable saved=slqFrameNow;
	slqFrameNow=saved==size_t.max?slqFrames.length-1:saved-1;
	slqFrames[slqFrameNow]();
	slqFrameNow=saved;
}
// `slqUnframed(slqFrame(f),call)`: with `f` among them while the call runs. (The
// call is one of the function that makes it, for what is told of an error.)
size_t slqFrame(void delegate() frame){ slqFrames~=frame; return slqFrames.length-1; }
auto ref slqUnframed(T)(size_t before,auto ref T result){
	slqFrames.length=before; slqFrames.assumeSafeAppend();
	return result;
}
bool slqFrameParent(){
	if(!slqFrameNow) return false;
	slqPut("`parent ↦ "); slqFrameUp();
	return true;
}
void slqPrintBits(long v,int n,bool tuple=false){
	putchar(tuple?'(':'[');
	foreach(i;0..n){ if(i) putchar(','); putchar('0'+cast(int)((cast(ulong)v>>i)&1)); }
	putchar(tuple?')':']');
}
// (Inline, so that a divisor that is written out is divided by as the
// compiler divides by a constant.)
pragma(inline,true){
	long slqFdiv(long a,long b,uint at=0){
		if(b==0) slqFail("division by zero",at);
		if(b==-1) return slqSub(0,a);
		long q=a/b; if((a%b!=0)&&((a<0)!=(b<0))) q--; return q;
	}
	long slqFmod(long a,long b,uint at=0){
		if(b==0) slqFail("division by zero",at);
		if(b==-1) return 0;
		long r=a%b; if(r!=0&&((r<0)!=(b<0))) r+=b; return r;
	}
	// The same for operands that count from 0 to 2^64-1.
	long slqFdivU(long a,long b,uint at=0){
		if(b==0) slqFail("division by zero",at);
		return cast(long)(cast(ulong)a/cast(ulong)b);
	}
	long slqFmodU(long a,long b,uint at=0){
		if(b==0) slqFail("division by zero",at);
		return cast(long)(cast(ulong)a%cast(ulong)b);
	}
}

// ---- Numbers ----
// Silq's ℕ and ℤ are unbounded. A Z holds a value of up to 63 bits in place
// and anything larger as a pointer to a big integer, so that the common case
// costs one test more than machine arithmetic.
struct Z{
	union{ size_t raw; void* ptr; } // an even word is twice the value; an odd one points to a BigInt
	pragma(inline,true) this(long v){
		if(v>=-(1L<<62)&&v<(1L<<62)) raw=cast(size_t)(v<<1);
		else ptr=box(BigInt(v));
	}
	this(BigInt b){
		if(b>=-(1L<<62)&&b<(1L<<62)) raw=cast(size_t)(b.toLong()<<1);
		else ptr=box(b);
	}
	static void* box(BigInt b){
		auto p=new BigInt;
		*p=b;
		return cast(void*)(cast(size_t)cast(void*)p|1);
	}
	static Z fromU(ulong v){ return v<(1UL<<62)?Z(cast(long)v):Z(BigInt(v)); }
	pragma(inline,true) bool small()const{ return (raw&1)==0; }
	// Of a number that is known to be small, and such a number, without looking.
	pragma(inline,true) static Z tiny(long v){
		debug(slqSmall) if(v<-(1L<<62)||v>=(1L<<62)) slqFail("slq2d: a number that should be small is not");
		Z z;
		z.raw=cast(size_t)(v<<1);
		return z;
	}
	// Of a number that a word holds.
	pragma(inline,true) long exact()const{ return small?val:big.toLong(); }
	pragma(inline,true) long tinyVal()const{
		debug(slqSmall) if(!small) slqFail("slq2d: a number that should be small is not");
		return cast(long)raw>>1;
	}
	pragma(inline,true) long val()const{ return cast(long)raw>>1; }
	BigInt big()const{ return small?BigInt(val):*cast(BigInt*)(raw&~cast(size_t)1); }
	pragma(inline,true) bool opEquals(const Z b)const{ return raw==b.raw||(!small&&!b.small&&big==b.big); }
	pragma(inline,true) int opCmp(const Z b)const{
		if(small&&b.small) return (cast(long)raw>cast(long)b.raw)-(cast(long)raw<cast(long)b.raw);
		return big.opCmp(b.big);
	}
	size_t toHash()const nothrow @trusted{
		if((raw&1)==0) return raw*0x9E3779B97F4A7C15UL;
		try{ return (cast(BigInt*)(raw&~cast(size_t)1)).toHash(); }catch(Exception){ return 0; }
	}
	pragma(inline,true) Z opBinary(string op)(const Z b)const if(op=="+"||op=="-"||op=="*"){
		if(small&&b.small){
			bool o;
			static if(op=="+") immutable r=adds(cast(long)raw,cast(long)b.raw,o);
			else static if(op=="-") immutable r=subs(cast(long)raw,cast(long)b.raw,o);
			else immutable r=muls(val,cast(long)b.raw,o);
			if(!o){ Z z; z.raw=cast(size_t)r; return z; }
		}
		return Z(mixin("big"~op~"b.big"));
	}
	pragma(inline,true) Z opUnary(string op:"-")()const{ return Z(0)-this; }
	// Truncating towards minus infinity, as Silq's `div` and `%`.
	Z fdiv(const Z b,uint at=0)const{
		if(b.raw==0) slqFail("division by zero",at);
		if(small&&b.small){
			immutable x=val, y=b.val;
			long q=x/y;
			if(x%y!=0&&((x<0)!=(y<0))) q--;
			return Z(q);
		}
		auto x=big, y=b.big;
		auto q=x/y;
		if(x%y!=0&&((x<0)!=(y<0))) q-=1;
		return Z(q);
	}
	Z fmod(const Z b,uint at=0)const{
		if(b.raw==0) slqFail("division by zero",at);
		if(small&&b.small){
			immutable y=b.val;
			long r=val%y;
			if(r!=0&&((r<0)!=(y<0))) r+=y;
			return Z(r);
		}
		auto y=b.big;
		auto r=big%y;
		if(r!=0&&((r<0)!=(y<0))) r+=y;
		return Z(r);
	}
	Z pow(const Z e,uint at=0)const{
		if(e<Z(0)) slqFail("negative exponent",at);
		if(!e.small) slqFail("exponent too large",at);
		Z r=Z(1), b=this;
		for(ulong k=cast(ulong)e.val;k;k>>=1){
			if(k&1) r=r*b;
			if(k>1) b=b*b;
		}
		return r;
	}
	// The value as a machine integer where one is needed: an index, a count, a width.
	pragma(inline,true) long toLong(string what="integer")()const{
		if(!small) slqFail(what~" out of range");
		return val;
	}
	// The low 64 bits, for the conversion to a fixed-width integer.
	pragma(inline,true) long low()const{
		if(small) return val;
		auto b=big;
		auto m=b%(BigInt(1)<<64);
		if(m<0) m+=BigInt(1)<<64;
		return cast(long)(m>=(BigInt(1)<<63)?cast(ulong)((m-(BigInt(1)<<63)).toLong())|(1UL<<63):cast(ulong)m.toLong());
	}
	// The nearest double, of two that are as near the even one.
	double toDouble()const{ return small?cast(double)val:slqNearest(big,BigInt(1)); }
	string toString()const{
		import std.conv : to;
		return small?val.to!string:slqDecimal(big);
	}
}
string slqDecimal(const BigInt b){
	import std.format : format;
	return format("%d",b);
}
Z slqGcd(Z a,Z b){
	if(a<Z(0)) a=-a;
	if(b<Z(0)) b=-b;
	while(b.raw!=0){ auto r=a.fmod(b); a=b; b=r; }
	return a;
}
// The bits of big integers, of which a negative one has infinitely many: by
// those of numbers that are not negative (`~x` is `-x-1`). Phobos gives 0
// where the result is -2^32 or another such power.
Z slqBits(string op)(BigInt a,BigInt b){
	static BigInt not(BigInt x){ return -x-1; }
	immutable x=a<0, y=b<0;
	if(!x&&!y) return Z(mixin("a"~op~"b"));
	if(x) a=not(a);
	if(y) b=not(b);
	static if(op=="^") return Z(x!=y?not(a^b):a^b);
	else static if(op=="&") return Z(x&&y?not(a|b):x?b^(b&a):a^(a&b));
	else return Z(x&&y?not(a&b):x?not(a^(a&b)):not(b^(b&a)));
}
pragma(inline,true){
	Z slqAdd(Z a,Z b){ return a+b; }
	Z slqSub(Z a,Z b){ return a-b; }
	Z slqMul(Z a,Z b){ return a*b; }
	Z slqFdiv(Z a,Z b,uint at=0){ return a.fdiv(b,at); }
	Z slqFmod(Z a,Z b,uint at=0){ return a.fmod(b,at); }
	Z slqNSub(Z a,Z b,uint at=0){ if(a<b) slqFail("result of sub is negative",at); return a-b; }
	Z slqPow(Z a,Z b,uint at=0){ return a.pow(b,at); }
	Z slqNeg(Z a){ return -a; }
	Z slqAnd(Z a,Z b){ if(a.small&&b.small){ Z z; z.raw=a.raw&b.raw; return z; } return slqBits!"&"(a.big,b.big); }
	Z slqOr(Z a,Z b){ if(a.small&&b.small){ Z z; z.raw=a.raw|b.raw; return z; } return slqBits!"|"(a.big,b.big); }
	Z slqXor(Z a,Z b){ if(a.small&&b.small){ Z z; z.raw=a.raw^b.raw; return z; } return slqBits!"^"(a.big,b.big); }
	long slqLt(Z a,Z b){ return a<b; }
	long slqLe(Z a,Z b){ return a<=b; }
	long slqEq(Z a,Z b){ return a==b; }
}
// A rational number in lowest terms with a positive denominator.
struct Q{
	Z num, den=Z(1);
	this(Z n){ num=n; den=Z(1); }
	this(Z n,Z d){
		if(d.raw==0) slqFail("division by zero");
		if(d<Z(0)){ n=-n; d=-d; }
		auto g=slqGcd(n,d);
		if(g!=Z(1)){ n=n.fdiv(g); d=d.fdiv(g); }
		num=n; den=d;
	}
	Q opBinary(string op)(const Q b)const if(op=="+"||op=="-"){ return Q(mixin("num*b.den"~op~"b.num*den"),den*b.den); }
	Q opBinary(string op:"*")(const Q b)const{ return Q(num*b.num,den*b.den); }
	Q opBinary(string op:"/")(const Q b)const{ return Q(num*b.den,den*b.num); }
	bool opEquals(const Q b)const{ return num==b.num&&den==b.den; }
	int opCmp(const Q b)const{ return (num*b.den).opCmp(b.num*den); }
	size_t toHash()const nothrow @trusted{ return num.toHash()*31+den.toHash(); }
	Z floor()const{ return num.fdiv(den); }
	Z ceil()const{ return -((-num).fdiv(den)); }
	double toDouble()const{
		enum exact=1L<<53; // (up to here the quotient of the two is the nearest one)
		if(num.small&&den.small&&num.val>=-exact&&num.val<=exact&&den.val<=exact) return cast(double)num.val/cast(double)den.val;
		return slqNearest(num.big,den.big);
	}
	Q pow(Z e,uint at=0)const{
		if(e<Z(0)){ if(num.raw==0) slqFail("division by zero",at); return Q(den,num).pow(-e,at); }
		Q r; r.num=num.pow(e,at); r.den=den.pow(e,at); return r;
	}
	string toString()const{ return den==Z(1)?num.toString():num.toString()~"/"~den.toString(); }
}
pragma(inline,true){
	Q slqAdd(Q a,Q b){ return a+b; }
	Q slqSub(Q a,Q b){ return a-b; }
	Q slqMul(Q a,Q b){ return a*b; }
	Q slqDiv(Q a,Q b,uint at=0){ if(b.num.raw==0) slqFail("division by zero",at); return a/b; }
	Q slqNeg(Q a){ return Q(Z(0))-a; }
	Q slqPow(Q a,Z b,uint at=0){ return a.pow(b,at); }
	Z slqFdiv(Q a,Q b,uint at=0){ return slqDiv(a,b,at).floor(); }
	Q slqFmod(Q a,Q b,uint at=0){ return a-Q(slqDiv(a,b,at).floor())*b; }
	long slqLt(Q a,Q b){ return a<b; }
	long slqLe(Q a,Q b){ return a<=b; }
	long slqEq(Q a,Q b){ return a==b; }
	double slqAdd(double a,double b){ return a+b; }
	double slqSub(double a,double b){ return a-b; }
	double slqMul(double a,double b){ return a*b; }
	double slqDiv(double a,double b,uint at=0){ return a/b; }
	double slqNeg(double a){ return -a; }
	long slqLt(double a,double b){ return a<b; }
	long slqLe(double a,double b){ return a<=b; }
	long slqEq(double a,double b){ return a==b; }
	long slqLt(long a,long b){ return a<b; }
	long slqLe(long a,long b){ return a<=b; }
	long slqEq(long a,long b){ return a==b; }
}
double slqPow(double a,double b,uint at=0){ import core.stdc.math : cpow=pow; return cpow(a,b); }
Z slqFdiv(double a,double b,uint at=0){ if(b==0) slqFail("division by zero",at); return slqFloor(a/b,at); }
double slqFmod(double a,double b,uint at=0){ if(b==0) slqFail("division by zero",at); return a-b*floor(a/b); }
// The exact value of a double, as the simulator sees it.
Q slqExact(double x,uint at=0){
	import core.stdc.math : frexp, ldexp;
	if(x!=x||x-x!=0) slqFail("not a finite number",at);
	int e;
	immutable m=frexp(fabs(x),&e);
	auto num=Z.fromU(cast(ulong)ldexp(m,64));
	if(x<0) num=-num;
	e-=64;
	return e>=0?Q(num*Z(2).pow(Z(e),at)):Q(num,Z(2).pow(Z(-e),at));
}
Z slqFloor(double x,uint at=0){ return slqExact(x,at).floor(); }
// The simulator's fixed-point functions (`primitive.qfixed.…`): an integer of
// `m` bits is a point of the function's range of arguments, the function is
// computed on doubles, and the result is the nearest point of the range of
// results in `size` bits. A range of angles is [0,2π) and goes around; the
// other ranges have both ends. The steps are the simulator's, operation by
// operation, so that the same double comes out.
Z slqFixed(string f)(Z val,long m,bool signedIn,Z size,bool signedOut,R extra=R.init,uint at=0){
	import std.math, std.conv : to;
	enum angleIn=f=="sin"||f=="cos", angleOut=f=="asin"||f=="acos";
	enum double a=angleIn||f=="inv"?0.0:-1.0, b=angleIn?2*PI:1.0;
	enum double c=angleOut||f=="inv"?0.0:-1.0, d=angleOut?2*PI:1.0;
	static if(f=="inv"){
		immutable what=extra.toDouble();
		if(!(0<=what)) slqFail("`invQ` argument negative",at);
	}
	if(signedIn&&!angleIn) slqFail("signed non-circular fixed-point functions are not yet supported",at);
	if(size<Z(0)) slqFail("number of bits is too large",at);
	immutable size_t bits=cast(size_t)m;
	double x=a+val.toDouble()/(2.0^^bits-!angleIn)*(b-a);
	static if(angleIn){
		while(x<a) x+=b-a;
		while(x>b) x-=b-a;
	}
	if(x<a) x=a;
	if(x>b) x=b;
	if(signedOut&&!angleOut) slqFail("output ranges other than circular [0,2π) are not yet supported for signed fixed-point functions ",at);
	static if(f=="inv") immutable double y=x<=what?1.0:what/x;
	else immutable double y=mixin(f~"(x)");
	return slqWrapZ(slqRound(slqExact((y-c)/(d-c),at)*Q(Z(2).pow(size,at)-Z(angleOut?0L:1L)),at),size.low(),signedOut,at);
}
Z slqCeil(double x,uint at=0){ return slqExact(x,at).ceil(); }
Z slqRound(Q x,uint at=0){ return (x+Q(Z(1),Z(2))).floor(); } // conversion to an integer rounds half up
// An element of ℤmod[n] or ℤstar[n]: the modulus travels with the value.
struct Mod{
	Z n, v;
	this(Z n,Z v){ if(n.raw==0) slqFail("cannot convert to ℤmod[0]"); this.n=n; this.v=v.fmod(n); }
	bool opEquals(const Mod b)const{ return v==b.v; }
	int opCmp(const Mod b)const{ return v.opCmp(b.v); }
	size_t toHash()const nothrow @trusted{ return v.toHash(); }
	Mod inv(uint at=0)const{
		// Extended Euclid on (v, n).
		Z a=v, b=n, x=Z(1), y=Z(0);
		while(b.raw!=0){ auto q=a.fdiv(b); auto t=a-q*b; a=b; b=t; t=x-q*y; x=y; y=t; }
		if(a!=Z(1)) slqFail("`"~v.toString()~"` is not a unit modulo `"~n.toString()~"`",at);
		return Mod(n,x);
	}
	Mod pow(Z e,uint at=0)const{
		Mod b=this;
		if(e<Z(0)){ b=inv(at); e=-e; }
		auto r=Mod(n,Z(1));
		if(!e.small){ for(auto k=e.big;k!=0;k>>=1){ if(k%2!=0) r=slqMul(r,b); b=slqMul(b,b); } return r; }
		for(ulong k=cast(ulong)e.val;k;k>>=1){ if(k&1) r=slqMul(r,b); if(k>1) b=slqMul(b,b); }
		return r;
	}
}
Mod slqResidue(Z n,Z v,uint at=0){ if(n.raw==0) slqFail("cannot convert to ℤmod[0]",at); return Mod(n,v); }
// An integer of a width and a residue, read as one another: the simulator's rules.
long slqModBits(Z n){
	long bits=0;
	for(Z k=Z(1);k<n;k=k+k) bits++;
	return bits;
}
Mod slqWordToMod(Z v,long bits,Z n,uint at=0){
	if(n.raw==0) slqFail("cannot convert to ℤmod[0]",at);
	if(v<Z(0)||!(v<n)) slqFail("`"~v.toString()~"` is not a canonical representative modulo `"~n.toString()~"`",at);
	immutable need=slqModBits(n);
	if(bits!=need) slqFail("incompatible number of bits for `pun`: `"~Z(bits).toString()~"` vs `"~Z(need).toString()~"`",at);
	return Mod(n,v);
}
Z slqModToWord(Mod m,long bits,uint at=0){
	immutable need=slqModBits(m.n);
	if(need!=bits) slqFail("incompatible number of bits for `pun`: `"~Z(need).toString()~"` vs `"~Z(bits).toString()~"`",at);
	return m.v;
}
Mod slqSameModulus(Mod a,Z n,int stars,uint at=0){
	static string type(Z n,bool star){ return (star?"`!ℤstar[":"`!ℤmod[")~n.toString()~"]`"; }
	if(a.n!=n) slqFail("inconsistent moduli in conversion: "~type(a.n,(stars&1)!=0)~" vs "~type(n,(stars&2)!=0),at);
	return a;
}
Mod slqUnit(Mod a,uint at=0){
	if(slqGcd(a.v,a.n)!=Z(1)) slqFail("`"~a.v.toString()~"` is not a unit modulo `"~a.n.toString()~"`",at);
	return a;
}
pragma(inline,true){
	Mod slqAdd(Mod a,Mod b){ return Mod(a.n,a.v+b.v); }
	Mod slqSub(Mod a,Mod b){ return Mod(a.n,a.v-b.v); }
	Mod slqMul(Mod a,Mod b){
		if(a.n.small&&a.v.small&&b.v.small){ Mod r; r.n=a.n; r.v=Z(cast(long)slqMulMod(cast(ulong)a.v.val,cast(ulong)b.v.val,cast(ulong)a.n.val)); return r; }
		return Mod(a.n,a.v*b.v);
	}
	Mod slqDiv(Mod a,Mod b,uint at=0){ return slqMul(a,b.inv(at)); }
	Mod slqNeg(Mod a){ return Mod(a.n,-a.v); }
	Mod slqPow(Mod a,Z b,uint at=0){ return a.pow(b,at); }
	long slqLt(Mod a,Mod b){ return a.v<b.v; }
	long slqLe(Mod a,Mod b){ return a.v<=b.v; }
	long slqEq(Mod a,Mod b){ return a.v==b.v; }
}
// 128-bit steps of modular arithmetic, as LLVM instructions.
pragma(LDC_inline_ir) R slqIR(string s,R,P...)(P);
pragma(inline,true){
	// a·b mod n
	ulong slqMulMod(ulong a,ulong b,ulong n){
		return slqIR!(`%a = zext i64 %0 to i128
%b = zext i64 %1 to i128
%n = zext i64 %2 to i128
%m = mul i128 %a, %b
%r = urem i128 %m, %n
%t = trunc i128 %r to i64
ret i64 %t`,ulong,ulong,ulong,ulong)(a,b,n);
	}
	// The high word of a·b.
	ulong slqMulHi(ulong a,ulong b){
		return slqIR!(`%a = zext i64 %0 to i128
%b = zext i64 %1 to i128
%m = mul i128 %a, %b
%h = lshr i128 %m, 64
%t = trunc i128 %h to i64
ret i64 %t`,ulong,ulong,ulong)(a,b);
	}
	// floor(c·2^64/n) for c below n: with it, x·c mod n costs two multiplications.
	ulong slqShoup(ulong c,ulong n){
		return slqIR!(`%c = zext i64 %0 to i128
%n = zext i64 %1 to i128
%s = shl i128 %c, 64
%q = udiv i128 %s, %n
%t = trunc i128 %q to i64
ret i64 %t`,ulong,ulong,ulong)(c,n);
	}
	ulong slqMulShoup(ulong x,ulong c,ulong cp,ulong n){
		immutable r=x*c-slqMulHi(x,cp)*n;
		return r>=n?r-n:r;
	}
}
// The double nearest to num/den for a positive den, of two that are as near
// the even one: by whole numbers, with two bits more than it has and what is
// left of the division.
double slqNearest(BigInt num,BigInt den){
	import core.bitop : bsr;
	import std.math : ldexp;
	if(num==0) return 0;
	immutable neg=num<0;
	if(neg) num=-num;
	static long bits(const BigInt x){ immutable n=x.ulongLength; return cast(long)(n-1)*64+bsr(x.getDigit!ulong(n-1))+1; }
	enum long p=double.mant_dig, least=double.min_exp-1;
	immutable s=p+2-(bits(num)-bits(den));
	BigInt q,r;
	if(s>=0){ auto n=num<<s; q=n/den; r=n%den; }
	else{ auto d=den<<-s; q=num/d; r=num%d; }
	immutable b=bits(q), e=b-1-s;
	long drop=b-p;
	if(e<least) drop+=least-e;
	BigInt m, rest;
	if(drop<=b){ m=q>>drop; rest=q-(m<<drop); }
	else{ m=0; rest=q; }
	auto half=BigInt(1)<<(drop-1);
	if(rest>half||rest==half&&(r!=0||m%2==1)) m+=1;
	if(m!=0&&bits(m)>p){ m>>=1; drop+=1; }
	immutable x=ldexp(cast(double)m.getDigit!ulong(0),cast(int)(drop-s));
	return neg?-x:x;
}
// The shortest decimal text that reads back as the same double, as the
// simulator prints a real: at least one digit after the point.
bool slqReadsAs(string s,double x){
	import core.stdc.stdlib : strtod;
	char[80] text=void;
	if(s.length>=text.length) return false;
	text[0..s.length]=s[]; text[s.length]=0;
	char* end;
	immutable r=strtod(text.ptr,&end);
	return end !is text.ptr&&*end==0&&r==x;
}
string slqReal(double x,bool pointed=true){
	if(x!=x) return "nan";
	if(x-x!=0) return x<0?"-inf":"inf";
	if(x==0) return (1/x<0?"-0":"0")~(pointed?".0":"");
	char[64] buf;
	foreach(p;1..23){
		auto n=snprintf(buf.ptr,buf.length,"%.*g",p,x);
		auto s=buf[0..n].idup;
		// The exponent without sign padding: 1e+20 is 1e20, 1e-05 is 1e-5.
		size_t epos=size_t.max;
		foreach(i,ch;s) if(ch=='e'||ch=='E'){ epos=i; break; }
		bool dotted=epos!=size_t.max;
		foreach(ch;s) if(ch=='.') dotted=true;
		if(epos!=size_t.max){
			auto mant=s[0..epos], ex=s[epos+1..$];
			bool neg=false;
			size_t j=0;
			if(ex.length&&(ex[0]=='+'||ex[0]=='-')){ neg=ex[0]=='-'; j=1; }
			while(j<ex.length&&ex[j]=='0') j++;
			auto cand=mant~(neg?"e-":"e")~(j<ex.length?ex[j..$]:"0");
			if(slqReadsAs(cand,x)) s=cand;
		}else if(!dotted&&pointed){
			auto cand=s~".0";
			if(slqReadsAs(cand,x)) s=cand;
		}
		if(slqReadsAs(s,x)) return s;
	}
	auto n=snprintf(buf.ptr,buf.length,"%a",x);
	return buf[0..n].idup;
}
Z slqBig(string digits){ return Z(BigInt(digits)); }
// A number that the program has in it: made once (by each thread). (Not with
// `pragma(inline,true)`: LDC leaves the variable out then.)
Z slqLiteral(string digits)(){
	static Z v;
	if(v.raw==0) v=slqBig(digits);
	return v;
}
Z slqNat(Z a,uint at=0){ if(a<Z(0)) slqFail("negative value not representable as a natural number",at); return a; }
long slqNat(long a,uint at=0){ if(a<0) slqFail("negative value not representable as a natural number",at); return a; }
Q slqNat(Q a,uint at=0){ if(a.num<Z(0)) slqFail("negative value not representable as a natural number",at); return a; }
R slqNat(R a,uint at=0){ if(a.flt?a.f<0:a.q.num<Z(0)) slqFail("negative value not representable as a natural number",at); return a; }
X slqNat(X a,uint at=0){ if(a.cx) slqFail("`>=` for types !ℂ !ℤ is not yet supported",at); slqNat(a.r,at); return a; }
// A value of (u)int[n] for a width that is not a literal of at most 64: reduced
// modulo 2^n, and for int[n] taken from the half below zero where the top bit is set.
Z slqWrapZ(Z a,long n,bool signed,uint at=0){
	if(n<0) slqFail("fixed-with integer width is negative",at);
	if(n==0) return Z(0);
	if(n<=61&&a.small){
		immutable m=(1L<<n)-1;
		long v=a.val&m;
		if(signed&&(v>>(n-1))) v-=m+1;
		return Z(v);
	}
	auto m=BigInt(1)<<cast(size_t)n;
	auto v=a.big%m;
	if(v<0) v+=m;
	if(signed&&v>=m/2) v-=m;
	return Z(v);
}
long[] slqZToBits(Z v,long n,uint at=0){
	if(n<0) slqFail("fixed-with integer width is negative",at);
	auto r=new long[cast(size_t)n];
	auto m=BigInt(1)<<cast(size_t)n;
	auto x=v.big%m;
	if(x<0) x+=m;
	foreach(i;0..cast(size_t)n) r[i]=(x>>i)%2;
	return r;
}
Z slqBitsToZ(const(long)[] bits,long n,bool signed,uint at=0){
	if(bits.length!=n) slqFail("length mismatch for conversion to fixed-size integer",at);
	auto r=BigInt(0);
	foreach_reverse(b;bits) r=r*2+(b&1);
	return slqWrapZ(Z(r),n,signed,at);
}
// The integer with bit `index` of its n bits set to b.
Z slqSetBitZ(I)(Z a,I index,long b,long n,bool signed,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=n) slqIndexFail(i,cast(size_t)n,at);
	immutable has=slqBitZ(a,i,n,at);
	if(has==(b&1)) return a;
	auto p=Z(2).pow(Z(i),at);
	return slqWrapZ(has?a-p:a+p,n,signed,at);
}
long slqBitZ(I)(Z a,I index,long n,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=n) slqIndexFail(i,cast(size_t)n,at);
	return (a.fdiv(Z(2).pow(Z(i),at),at).fmod(Z(2),at)).val;
}
// A number of type ℝ. As in the simulator, a value keeps the kind it was made
// with: an integer or a rational stays exact through arithmetic, and only a
// conversion to ℝ or an operation with a float gives a float.
struct R{
	Q q;
	double f=0;
	bool flt;
	this(Q q){ this.q=q; }
	static R of(real given,uint at=0){
		immutable x=cast(double)given; // (which can be too large for that)
		if(x!=x) slqFail("invalid argument",at);
		if(x>=double.infinity) slqFail("positive floating point overflow",at);
		if(x<=-double.infinity) slqFail("negative floating point overflow",at);
		R r;
		r.f=x; r.flt=true;
		return r;
	}
	double toDouble()const{ return flt?f:q.toDouble(); }
	bool isZero()const{ return flt?f==0:q.num.raw==0; }
	bool opEquals(const R b)const{
		if(!flt&&!b.flt) return q==b.q;
		if(flt&&b.flt) return f==b.f;
		return toDouble()==b.toDouble();
	}
	int opCmp(const R b)const{
		if(!flt&&!b.flt) return q.opCmp(b.q);
		immutable x=toDouble(), y=b.toDouble();
		return (x>y)-(x<y);
	}
	size_t toHash()const nothrow @trusted{ return flt?cast(size_t)f:q.toHash(); }
	string toString()const{ return flt?slqReal(f):q.toString(); }
}
// A complex number, as the simulator has one. A value of type ℂ is what it was
// made as, a complex number or something real that is still exact or a
// float, until an operation with a complex number or a conversion makes it
// complex; so `0` in a vector of complex numbers prints as `0`. The
// arithmetic is that of std.complex on doubles, which the simulator uses.
struct X{
	R r;             // what it is while it is not complex
	double re=0, im=0;
	bool cx;
	this(R r){ this.r=r; }
	static X of(double re,double im,uint at=0){
		if(!(fabs(re)<=double.max&&fabs(im)<=double.max)) overflow(re,im,at);
		X x;
		x.re=re; x.im=im; x.cx=true;
		return x;
	}
	private static void overflow(double re,double im,uint at){
		slqFail(re!=re||im!=im?"invalid argument":re>double.max||im>double.max?"positive floating point overflow":"negative floating point overflow",at);
	}
	auto c()const{ import std.complex : Complex; return cx?Complex!double(re,im):Complex!double(r.toDouble(),0); }
	bool isZero()const{ return cx?re==0&&im==0:r.isZero(); }
	bool opEquals(const X b)const{
		if(!cx&&!b.cx) return r==b.r;
		immutable x=c(), y=b.c();
		return x.re==y.re&&x.im==y.im;
	}
	size_t toHash()const nothrow @trusted{ return cx?cast(size_t)re^(cast(size_t)im<<1):r.toHash(); }
	string toString()const{
		if(!cx) return r.toString();
		// As util.float_.toStringRT prints a complex number: no real part that is zero, no `.0`.
		immutable i=slqReal(im,false)~"i";
		import std.math : signbit;
		return re!=0?slqReal(re,false)~(signbit(im)?"":"+")~i:i;
	}
}
// An argument, and the number of the type that its value has.
pragma(inline,true) auto ref T slqSay(T)(ref int of,int number,auto ref T v){ of=number; return v; }
// The components of an aggregate, each as what its type says it is.
R slqOwnKind(R a){ return slqFloat(a); }
X slqOwnKind(X a){ return slqComplex(a); }
T[] slqOwnKinds(T)(const(T)[] a){
	auto r=new T[a.length];
	foreach(i,x;a) r[i]=slqOwnKind(x);
	return r;
}
T slqOwnKinds(T)(T v) if(is(T==struct)){
	foreach(ref f;v.tupleof){
		static if(is(typeof(f)==R)||is(typeof(f)==X)) f=slqOwnKind(f);
	}
	return v;
}
// The complex number that a value is made by a conversion.
X slqComplex(X a){ return a.cx?a:X.of(a.r.toDouble(),0); }
// The real number that a complex one is, where one is asked for.
R slqRealPart(X a,string to,uint at=0){
	import std.conv : text;
	if(!a.cx) return a.r;
	if(a.im!=0) slqFail("cannot convert `"~text(a.c())~"` to `!"~to~"`",at);
	return R.of(a.re,at);
}
// `num/den·base^exp·i`, computed as the simulator computes an imaginary literal.
X slqImaginary(Z num,Z den,int base,int exp){
	auto power=Z(base).pow(Z(exp<0?-exp:exp));
	return X.of(0,(exp<0?Q(num,den*power):Q(num*power,den)).toDouble());
}
pragma(inline,true) X slqArithX(string op)(X a,X b,uint at){
	if(!a.cx&&!b.cx) return X(mixin("slq"~op~"(a.r,b.r,at)"));
	immutable x=a.c(), y=b.c();
	static if(op=="Add") immutable z=x+y;
	else static if(op=="Sub") immutable z=x-y;
	else static if(op=="Mul") immutable z=x*y;
	else immutable z=x/y;
	return X.of(z.re,z.im,at);
}
X slqAdd(X a,X b,uint at=0){ return slqArithX!"Add"(a,b,at); }
X slqSub(X a,X b,uint at=0){ return slqArithX!"Sub"(a,b,at); }
X slqMul(X a,X b,uint at=0){ return slqArithX!"Mul"(a,b,at); }
X slqDiv(X a,X b,uint at=0){ if(b.isZero()) slqFail("division by zero",at); return slqArithX!"Div"(a,b,at); }
long slqNoOrder(X a,X b,string message,uint at){ slqFail(message,at); return 0; }
X slqFmod(X a,X b,uint at=0){ // (as in the simulator, which has none)
	slqFail(b.isZero()?"division by zero":"`%` for types !ℂ and !ℂ is not yet supported",at);
	return a;
}
X slqNeg(X a){ if(!a.cx) return X(slqNeg(a.r)); immutable z=-a.c(); return X.of(z.re,z.im); }
X slqPow(X a,Z e,uint at=0){
	import std.complex : Complex;
	if(!a.cx) return X(slqPow(a.r,e,at));
	// As the simulator takes a complex number to an integer power.
	auto res=Complex!double(1), cur=a.c();
	if(e<Z(0)){
		if(a.isZero()) slqFail("division by zero",at);
		cur=Complex!double(1)/cur;
		e=slqNeg(e);
	}
	for(Z i=e;i!=Z(0);i=i.fdiv(Z(2),at),cur*=cur) if(i.low()&1) res*=cur;
	return X.of(res.re,res.im,at);
}
R slqPi(){ return R.of(PI); }
R slqFloat(R a,uint at=0){ return a.flt?a:R.of(a.q.toDouble(),at); }
R slqFloat(Q a,uint at=0){ return R.of(a.toDouble(),at); }
Q slqToQ(R a){ return a.flt?slqExact(a.f):a.q; }
Z slqFloor(R a,uint at=0){ return a.flt?slqExact(a.f,at).floor():a.q.floor(); }
Z slqCeil(R a,uint at=0){ return a.flt?slqExact(a.f,at).ceil():a.q.ceil(); }
Z slqRound(R a,uint at=0){ return slqRound(slqToQ(a),at); }
pragma(inline,true) R slqArith(string op)(R a,R b,uint at){
	if(!a.flt&&!b.flt) return R(mixin("a.q"~op~"b.q"));
	return R.of(mixin("a.toDouble()"~op~"b.toDouble()"),at);
}
R slqAdd(R a,R b,uint at=0){ return slqArith!"+"(a,b,at); }
R slqSub(R a,R b,uint at=0){ return slqArith!"-"(a,b,at); }
R slqMul(R a,R b,uint at=0){ return slqArith!"*"(a,b,at); }
R slqDiv(R a,R b,uint at=0){ if(b.isZero()) slqFail("division by zero",at); return slqArith!"/"(a,b,at); }
R slqNeg(R a){ return a.flt?R.of(-a.f):R(slqNeg(a.q)); }
Z slqFdiv(R a,R b,uint at=0){
	if(b.isZero()) slqFail("division by zero",at);
	if(!a.flt&&!b.flt) return (a.q/b.q).floor();
	return slqExact(floor(a.toDouble()/b.toDouble()),at).floor();
}
R slqFmod(R a,R b,uint at=0){
	if(b.isZero()) slqFail("division by zero",at);
	if(!a.flt&&!b.flt) return R(slqFmod(a.q,b.q,at));
	immutable x=a.toDouble(), y=b.toDouble();
	return R.of(((x%y)+y)%y,at);
}
R slqPow(R a,R b,uint at=0){
	import std.math : pow;
	import std.conv : text;
	immutable x=a.toDouble(), y=b.toDouble();
	immutable r=pow(x,y);
	if(r!=r) slqFail(text("cannot take `",x,"` to the power of `",y,"`"),at);
	return R.of(r,at);
}
R slqPowBit(long a,R b,uint at=0){ return a?R(Q(Z(1L))):slqPow(R(Q(Z(0L))),b,at); }
R slqPow(R a,Z e,uint at=0){ return a.flt?slqPow(a,R(Q(e)),at):R(a.q.pow(e,at)); }
// The real functions of the prelude, computed like the simulator computes them.
// (Those of Phobos, by their full names: the runtime imports some of the C
// library's under the same names, which can differ in the last digit.)
R slqReal1(string name)(R a,uint at=0){
	static import std.math, std.mathspecial;
	static if(name=="tgamma") alias f=std.mathspecial.gamma;
	else static if(name=="lgamma") alias f=std.mathspecial.logGamma;
	else static if(name=="erf") alias f=std.mathspecial.erf;
	else static if(name=="erfc") alias f=std.mathspecial.erfc;
	else alias f=__traits(getMember,std.math,name);
	return R.of(f(a.toDouble()),at);
}
R slqReal2(string name)(R a,R b,uint at=0){
	static import std.math;
	return R.of(__traits(getMember,std.math,name)(a.toDouble(),b.toDouble()),at);
}
// Where a range with a step starts, as the simulator has it: at the bound
// that belongs to the range, or in the middle of a range with both bounds or
// neither, moved up to the next value that the step reaches from the left
// bound.
long slqRangeStart(long lo,long hi,long step,bool leftExclusive,bool rightExclusive){
	immutable mid=leftExclusive==rightExclusive?(lo+hi)>>1:leftExclusive?hi:lo;
	auto adj=step?(mid-lo)%step:mid-lo; // (a step of 0 stays there for good)
	if(step&&adj!=0&&((adj<0)!=(step<0))) adj+=step;
	if(leftExclusive&&adj==0) adj=step;
	return lo+adj;
}
// The counter of a loop with a step: from `i` by `by` to `n`. Where one of the
// numbers is large, it counts rounds; the number is then `from+i*scale`.
void slqRange(ref long i,ref long n,ref long by,ref Z from,ref Z scale,Z to,bool leftExclusive,bool rightExclusive){
	static bool fits(Z x){ return x.small&&x.val<1L<<60&&x.val>-(1L<<60); }
	if(fits(from)&&fits(scale)&&fits(to)){
		by=scale.val; n=to.val;
		i=slqRangeStart(from.val,n,by,leftExclusive,rightExclusive);
		from=Z(0L); scale=Z(0L);
		return;
	}
	auto lo=from.big, hi=to.big, step=scale.big;
	auto adj=(leftExclusive==rightExclusive?(lo+hi)>>1:leftExclusive?hi:lo)-lo;
	if(step!=0){ adj%=step; if(adj!=0&&((adj<0)!=(step<0))) adj+=step; }
	if(leftExclusive&&adj==0) adj=step;
	lo+=adj;
	from=Z(lo);
	immutable off=rightExclusive?1:0;
	auto left=step<0?lo-off-hi:hi-off-lo; // how far it can go
	by=step!=0; i=0;
	if(left<0) n=-1;
	else{
		auto more=step!=0?left/(step<0?-step:step):BigInt(0);
		n=more>=slqMostRounds?slqMostRounds:more.toLong()+off;
	}
}
pragma(inline,true) Z slqNumber(long i,Z from,Z scale){ return from.raw==0&&scale.raw==0?Z(i):slqAdd(from,slqMul(Z(i),scale)); }
R slqHypot3(R a,R b,R c,uint at=0){
	import std.math : hypot;
	return R.of(hypot(a.toDouble(),b.toDouble(),c.toDouble()),at);
}
// Arrays in the order of their first components that differ, `less` being the order of these.
bool slqLessBy(alias less,T)(const(T)[] a,const(T)[] b){
	foreach(i;0..(a.length<b.length?a.length:b.length)) if(a[i]!=b[i]) return less((cast(T[])a)[i],(cast(T[])b)[i]);
	return a.length<b.length;
}
// (Of values with functions in them, which can be alike and not equal.)
bool slqLessIn(alias less,T)(const(T)[] a,const(T)[] b){
	foreach(i;0..(a.length<b.length?a.length:b.length)){
		if(less((cast(T[])a)[i],(cast(T[])b)[i])) return true;
		if(less((cast(T[])b)[i],(cast(T[])a)[i])) return false;
	}
	return a.length<b.length;
}

// ---- Superposition ----
// The state is a list of rows: basis states with complex amplitudes. A quantum
// variable of a function that works on a superposition is a column: a place in
// every row. The layout and the way gates work are those of the simulator
// qblaze, with a variable where that has a qubit:
//
// - A row is one record: its columns, then its amplitude. A step that changes
//   which rows there are reads the rows in order and writes the new ones, in
//   order, into a second block; nothing is looked up by its value.
// - The rows are kept in two runs, each in the order of the live columns
//   (compared as unsigned numbers, the column that became live first counting
//   most). After a gate on a qubit the runs are the rows where it is 0 and
//   the rows where it is 1.
// - A gate on that qubit is a merge of the two runs: rows that agree on
//   everything else meet there. A gate on another qubit first deals the rows
//   out again by that one, which is a merge too.
// - A statement that computes new values for a live column leaves the rows it
//   touched out of order; they are sorted again when the order is next needed.
//   If all it changed is the qubit that the rows are dealt out by, a merge
//   puts them right. A new column counts least, so computing one disturbs
//   nothing.
//
// Everything that touches every row is split over threads once a state is
// large, and nothing depends on how: sums are taken over fixed pieces of the
// rows in their order, so a seed gives the same run on any number of threads.
enum double PI=3.14159265358979323846264338327950288;
struct Amp{ double re, im; }
// The values of a column, one per row.
struct View{
	long* p; size_t stride;
	pragma(inline,true) ref long opIndex(size_t i){ return p[i*stride]; }
}
final class Col{
	size_t slot=size_t.max; // its place in a row, once it has values
	Col into;               // while two states are joined: the column that holds, in the other state, what this one holds here
	bool mark;              // while a variable changes what it is held in: the column is part of what holds it next
	bool isLive;            // holds a variable: is among what tells rows apart
	bool bit;               // has had a gate: is 0 or 1 in every row
	bool asked;             // what a condition asks, while its blocks run: no part of the state that a dump shows
	Z n;                    // the modulus, for a column of residues
	pragma(inline,true) @property View v(){ return slot==size_t.max?View(&qRunBit,0):View(qBuf+slot,qStride); }
	pragma(inline,true) @property bool live(){ return isLive; }
	@property void live(bool on){ qSetLive(this,on); }
}
// An integer of 64 bits.
pragma(inline,true) Z slqWide(long w,bool signed){ return signed?Z(w):Z.fromU(cast(ulong)w); }
// A quantum integer of a width that only the running program knows, or of more than 64 bits, and a residue are a word in
// their column as well: the number itself if it is small. A larger one is kept beside the state, once, and its word is the
// place where it is kept. So equal numbers have equal words, which is all that the rows need to be told apart and to meet.
enum long qBigFirst=1L<<62;
__gshared Z*[1<<16] qBigs;     // 1024 each, and they stay where they are: a thread can read while another one adds a number
__gshared size_t qBigCount;
__gshared size_t[Z] qBigOf;
long qBigWord(Z v){
	synchronized{
		if(auto k=v in qBigOf) return qBigFirst+cast(long)*k;
		immutable k=qBigCount;
		if((k>>10)>=qBigs.length) slqFail("too many integers of more than 62 bits in a superposition");
		if((k&1023)==0) qBigs[k>>10]=(new Z[1024]).ptr;
		qBigs[k>>10][k&1023]=v;
		qBigOf[v]=k;
		qBigCount=k+1;
		return qBigFirst+cast(long)k;
	}
}
pragma(inline,true) Z slqWideOf(long w){ return w<qBigFirst?Z.tiny(w):qBigs[(w-qBigFirst)>>10][(w-qBigFirst)&1023]; }
pragma(inline,true) Z slqWideAt(Col c,size_t i,bool signed){ return slqWideOf(c.v[i]); }
pragma(inline,true) Mod slqModAt(Col c,size_t i){ Mod m; m.n=c.n; m.v=slqWideOf(c.v[i]); return m; }
pragma(inline,true) long slqWideRaw(Z v,bool signed,uint at=0){ return v.small?v.val:qBigWord(v); }
pragma(inline,true) long slqModRaw(Col c,Mod m,uint at=0){ return m.v.small?m.v.val:qBigWord(m.v); }
__gshared long* qBuf, qOld;         // the rows, and the block that the next rewrite of them fills
__gshared size_t qBytes, qOldBytes; // bytes that each has room for
__gshared size_t qSlots, qStride=2; // columns per row, and words per row: the amplitude is the last two
__gshared size_t qN=1, qN0=1;       // rows, and rows of the first run
__gshared Col[] qOwner;             // which column has which place
__gshared Col[] qKey;               // the live columns, the one that counts most first
__gshared Col qPart;                // the 0/1 column that is 0 in the first run and 1 in the second, if any
// That column need not have a place in the rows: which run a row is in says
// what it holds, and a row is a word shorter. It gets a place when a
// statement writes it or the rows are dealt out by another qubit (qStore).
// A statement per row reads it through qRunBit, which is set for the run
// that a thread is at; loops that walk both runs read it through qRead.
long qRunBit; // per thread
struct Read{
	long* p; size_t stride, n0;
	pragma(inline,true) long opIndex(size_t i){ return stride?p[i*stride]:i>=n0; }
}
Read qRead(Col c){ return c.slot==size_t.max?Read(null,0,qN0):Read(qBuf+c.slot,qStride,qN0); }
void qStore(Col c){
	qReal();
	qPlace(c);
	immutable st=qStride, slot=c.slot, n0=qN0;
	auto base=qBuf;
	qCount(0,qN);
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) base[i*st+slot]=i>=n0; });
}
pragma(inline,true) bool qPlaceless(Col c){ return c !is null&&c.slot==size_t.max&&c is qPart; }
__gshared Col qFix;                 // or the one that was, until a statement changed it: see qTouch
__gshared Col qConst;               // a column that has the same value in every row, if one is known
__gshared long qConstValue;         // and that value
// Whether a run is out of order, and from which of the live columns on: rows
// that agree on those before it lie together, and in the order of these.
struct QOrder{
	size_t from=size_t.max; // (as it stands in `qKey`)
	pragma(inline,true) bool opCast(T:bool)() const{ return from!=size_t.max; }
	void lose(size_t at){ if(at<from) from=at; }
}
enum QOrder qLost=QOrder(0);
__gshared QOrder[2] qDirty;
__gshared bool qLoose;              // rows of a run may be alike in the live columns: one that told them apart went
// Two things are put off until something needs them. The amplitudes of a run
// are to be read times a factor that is kept once for the run: a phase on all
// rows, or on the rows of the second run, costs nothing, and neither does
// making the norm one again after a measurement. And the second run may not
// be written out at all: after a gate on a fresh qubit it is the first run
// again, with that qubit 1, until a statement changes it.
__gshared Amp[2] qScale=[Amp(1,0),Amp(1,0)];
__gshared bool qGhost;
struct QAmps{ pragma(inline,true) ref Amp opIndex(size_t i){ return *cast(Amp*)(qBuf+i*qStride+qSlots); } }
__gshared QAmps qA; // the amplitude of each row, as it is stored
pragma(inline,true) double qProb(size_t i){ auto a=&qA[i]; return a.re*a.re+a.im*a.im; }
pragma(inline,true) Amp qTimes(Amp a,Amp b){ return Amp(a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re); }
pragma(inline,true) double qNorm(Amp a){ return a.re*a.re+a.im*a.im; }
// What a gate makes of the amplitudes of a pair of rows, N/2 complex numbers at
// once: the two that it becomes, or only the one that is asked for. These are
// the operations that one would write for each number, in the same order, so
// no digit depends on their being written as vectors.
static if(is(__vector(double[2]))&&is(__vector(double[4]))) alias Lanes(int N)=__vector(double[N]);
else struct Lanes(int N){
	double[N] array;
	this(double x){ array[]=x; }
	pragma(inline,true) Lanes opBinary(string op)(const Lanes b) const{ Lanes r=void; foreach(i;0..N) mixin("r.array[i]=array[i]"~op~"b.array[i];"); return r; }
}
struct QMatrix(int N){
	alias V=Lanes!N;
	V ar, ai, br, bi; // a, of the first run, becomes a.re*ar+a.im*ai; b, of the second, b.re*br+b.im*bi
	this(const double[8] m,size_t outcome=0){
		foreach(t;0..N/2){
			immutable k=4*(outcome+t);
			ar.array[2*t]=m[k]; ar.array[2*t+1]=m[k+1]; ai.array[2*t]=-m[k+1]; ai.array[2*t+1]=m[k];
			br.array[2*t]=m[k+2]; br.array[2*t+1]=m[k+3]; bi.array[2*t]=-m[k+3]; bi.array[2*t+1]=m[k+2];
		}
	}
	pragma(inline,true) V of(Amp a,Amp b) const{ V x=a.re, y=a.im, z=b.re, w=b.im; return x*ar+y*ai+z*br+w*bi; }
	pragma(inline,true) V of(size_t side,Amp a) const{ V x=a.re, y=a.im; return side?x*br+y*bi:x*ar+y*ai; }
}
pragma(inline,true) Amp qAmp(size_t t,V)(V c){ return Amp(c.array[2*t],c.array[2*t+1]); }
pragma(inline,true) bool qUnit(Amp a){ return a.re==1&&a.im==0; }
// Copies a row. The sizes that most states have are spelled out, so that the
// copy is a few moves and no loop.
pragma(inline,true) void qPut(long* d,const(long)* s,size_t st){
	if(st==3){ d[0..3]=s[0..3]; return; }
	if(st==4){ d[0..4]=s[0..4]; return; }
	if(st==5){ d[0..5]=s[0..5]; return; }
	if(st==6){ d[0..6]=s[0..6]; return; }
	if(st==8){ d[0..8]=s[0..8]; return; }
	foreach(k;0..st) d[k]=s[k];
}
// Rows that are written one after the other, in a state too large to stay in
// the cache until it is read again, are written past the cache (with streaming
// stores, where the compiler and the processor have them): a store through the
// cache first reads the line that it is about to overwrite, which on many cores,
// where memory sets the pace, is a third of the traffic of a copy. A row is put
// together off the row's place first and then written whole. Two things are
// written so. The sort deals its rows into buckets that another thread then
// sorts: read from the cache of the thread that dealt them, they are slower to
// get than from memory, unless both threads share the cache that holds them:
// so a run that is larger than one last-level cache is dealt past the cache.
// And with SLQ_STREAM=n, both that and the rows that a pass writes one after
// the other go past the cache in a state of n MiB or more; the latter is off
// unless asked for, as a thread mostly reads what it wrote itself, from its
// own cache. SLQ_STREAM=0 turns both off.
version(LDC) version(X86_64) version=QStreams;
version(QStreams) import ldc.llvmasm : __asm;
__gshared size_t qStreamFrom=0, qDealFrom=size_t.max;
__gshared ulong qRowsPast;
pragma(inline,true) bool qPast(size_t rows){
	version(QStreams){
		immutable past=qStreamFrom&&rows*qStride*8>=qStreamFrom;
		if(past) qRowsPast+=rows;
		return past;
	}else return false;
}
pragma(inline,true) void qPutPast(long* d,const(long)* s,size_t st){
	version(QStreams){
		if(st==3){
			__asm("movnti $1, ($0)","r,r,~{memory}",d,s[0]); __asm("movnti $1, ($0)","r,r,~{memory}",d+1,s[1]);
			__asm("movnti $1, ($0)","r,r,~{memory}",d+2,s[2]);
			return;
		}
		foreach(k;0..st) __asm("movnti $1, ($0)","r,r,~{memory}",d+k,s[k]);
	}else qPut(d,s,st);
}
pragma(inline,true) void qFence(){ version(QStreams) __asm("sfence","~{memory}"); }
// Words that follow one another, written past the cache with nothing in between.
pragma(inline,true) void qStreamWords(long* d,const(long)* s,size_t words){
	version(QStreams){ foreach(k;0..words) __asm("movnti $1, ($0)","r,r,~{memory}",d+k,s[k]); }
	else d[0..words]=s[0..words];
}
// Where a loop puts the rows that it writes one after the other. Past the
// cache they are collected in a buffer of 4 KiB and written out in one go: a
// streaming store whose cache line is not completed before the processor needs
// the room for a load is written out as a fragment, and a loop that reads rows
// as it writes them made most of its lines fragments (on one thread of an
// EPYC 7702 it took more than twice as long as with ordinary stores).
struct QOut{
	long* at;        // where the next row belongs
	size_t st, held; // words per row, and words in the buffer
	bool past;
	long[512] buffer=void;
	pragma(inline,true) long* next(){ return past?buffer.ptr+held:at; }
	pragma(inline,true) void put(){
		if(!past){ at+=st; return; }
		held+=st;
		if(held+st>buffer.length) flush();
	}
	void flush(){
		if(!held) return;
		qStreamWords(at,buffer.ptr,held);
		at+=held; held=0;
	}
}
pragma(inline,true) void qCopyRow(long* d,const(long)* s,size_t st,bool past){
	if(past) qPutPast(d,s,st);
	else qPut(d,s,st);
}
// Writes at x the row `row` with the amplitude (re, im) and, if `slot` is a
// place, v in it.
pragma(inline,true) void qWrite(long* x,const(long)* row,size_t st,size_t as,size_t slot,long v,double re,double im,bool past){
	if(past&&st<=16){
		long[16] t=void;
		qPut(t.ptr,row,st);
		if(slot!=size_t.max) t[slot]=v;
		(cast(double*)(t.ptr+as))[0]=re; (cast(double*)(t.ptr+as))[1]=im;
		qPutPast(x,t.ptr,st);
		return;
	}
	qPut(x,row,st);
	if(slot!=size_t.max) x[slot]=v;
	(cast(double*)(x+as))[0]=re; (cast(double*)(x+as))[1]=im;
}
// Rows live outside the garbage collector, in memory straight from the
// system, handled as qblaze handles it: a block begins and ends on a 2 MiB
// boundary and huge pages are asked for, so that reads from many threads miss
// the TLB less; it grows by being mapped anew, which moves page tables and
// not rows; and it is kept when the state shrinks, as the next step tends to
// need it again. A page that was never written costs nothing.
version(linux) extern(C) nothrow @nogc{
	void* mremap(void*,size_t,size_t,int,...);
	int madvise(void*,size_t,int);
}
void qGrow(ref long* p,ref size_t have,size_t bytes){
	if(bytes<=have) return;
	version(linux){
		import core.sys.posix.sys.mman : mmap, munmap, MAP_PRIVATE, MAP_ANON, MAP_FAILED, PROT_NONE, PROT_READ, PROT_WRITE;
		import core.sys.linux.sys.mman : MREMAP_MAYMOVE, MREMAP_FIXED, MADV_HUGEPAGE;
		import core.sys.posix.unistd : sysconf, _SC_PAGESIZE;
		immutable huge=size_t(2)<<20, page=cast(size_t)sysconf(_SC_PAGESIZE);
		size_t len=((bytes+huge-1)&~(huge-1))+huge-page;
		auto q=cast(ubyte*)mmap(null,len,have?PROT_NONE:PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
		if(q is cast(ubyte*)MAP_FAILED) slqFail("out of memory");
		immutable left=(-cast(size_t)q)&(huge-1);
		if(left){ munmap(q,left); q+=left; len-=left; }
		immutable right=len&(huge-1);
		if(right){ len-=right; munmap(q+len,right); }
		if(have&&mremap(p,have,len,MREMAP_FIXED|MREMAP_MAYMOVE,q) !is q) slqFail("out of memory");
		// A small state stays in small pages: a program without much of a
		// superposition should not pay for a huge one.
		if(len>=(8UL<<20)) madvise(q,len,MADV_HUGEPAGE);
		p=cast(long*)q; have=len;
	}else{
		import core.stdc.stdlib : realloc;
		auto q=cast(long*)realloc(p,bytes);
		if(q is null) slqFail("out of memory");
		p=q; have=bytes;
	}
}
// Room in the second block for `rows` rows.
void qRoom(size_t rows){ qGrow(qOld,qOldBytes,(rows?rows:1)*qStride*8); }
// The second block is the state now: n0 rows in the first run, n1 in the second.
void qFlip(size_t n0,size_t n1){
	assert(!qLazy.on);
	qFullLost();
	auto p=qBuf; qBuf=qOld; qOld=p;
	auto c=qBytes; qBytes=qOldBytes; qOldBytes=c;
	qN0=n0; qN=n0+n1;
	qGhost=false;
}
void qReset(){
	qConfigure();
	qSlots=0; qStride=2;
	qGrow(qBuf,qBytes,16);
	qN=1; qN0=1; qA[0]=Amp(1.0,0.0);
	foreach(c;qOwner) if(c !is null){ c.slot=size_t.max; c.isLive=false; }
	qOwner=null; qKey=null; qPart=null; qFix=null; qConst=null; qDirty[]=QOrder.init; qLoose=false;
	qScale=[Amp(1,0),Amp(1,0)]; qGhost=false; qLazy.on=false; qPaired=false; qOwed=0; qFullLost();
	// States that a failure left waiting.
	foreach(ref f;qForks) qGive(f.other.buf,f.other.bytes);
	qForks=null; qWaits=0; qPhantom=false; qPoisoned=false;
	qProfile(null);
}
// A second run that is not written yet may also be owed a product: its rows
// are those of the first with a column of residues multiplied by a constant.
// A gate that is measured at once makes the products itself, in its sort.
struct QLazy{ bool on; Col c; ulong f, fp, n; }
__gshared QLazy qLazy;
// Writes the second run out with the product in it.
void qRealProduct(){
	auto outer=qCurrent;
	qProfile("multiplication of residues");
	auto c=qLazy.c;
	immutable n=qLazy.n, f=qLazy.f, fp=qLazy.fp;
	qLazy.on=false;
	immutable st=qStride, half=qN0, cs=c.slot, ps=qPart.slot;
	auto base=qBuf;
	auto key=qKeySlots(qPart);
	if(qFused&&c.isLive&&key.length&&half>=2){
		// And in order at once: the products are dealt into the buckets
		// of the sort as they are computed, which saves writing the run
		// and reading it again, and costs computing every product twice.
		qBucketInto(QProducts(base,st,cs,ps,f,fp,n),half,base+half*st,key);
		qDirty[1]=QOrder.init;
		qProfile(outer);
		return;
	}
	qCount(half,half);
	immutable past=st<=64&&qPast(half);
	const products=QProducts(base,st,cs,ps,f,fp,n);
	qShare(half,half,(a,b){
		const mk=products;
		QOut o=void;
		o.at=cast(long*)mk.base+(half+a)*mk.st; o.st=mk.st; o.held=0; o.past=past;
		foreach(i;a..b){
			cast(void)mk.row(i,o.next());
			o.put();
		}
		o.flush();
	});
	qDirty[1]=qDirty[0];
	if(c.isLive) qDirty[1].lose(qPlaceOf(c));
	qProfile(outer);
}
// Writes the second run out.
void qReal(){
	if(qOwed) qPay();
	if(!qGhost) return;
	qGhost=false;
	if(qLazy.on){ qRealProduct(); return; }
	immutable st=qStride, n=qN0, slot=qPart.slot;
	auto base=qBuf;
	qCount(n,n);
	immutable past=st<=64&&qPast(n);
	qShare(n,n,(lo,hi){
		QOut o=void;
		o.at=base+(n+lo)*st; o.st=st; o.held=0; o.past=past;
		foreach(i;lo..hi){
			auto d=o.next();
			qPut(d,base+i*st,st);
			if(slot!=size_t.max) d[slot]=1;
			o.put();
		}
		o.flush();
	});
	qDirty[1]=qDirty[0];
}
// And gives the amplitudes what was owed to them.
void qPlain(){
	qReal();
	foreach(r;0..2){
		immutable f=qScale[r];
		if(qUnit(f)) continue;
		immutable lo=r?qN0:0, n=(r?qN:qN0)-lo;
		qCount(n,n);
		qShare(n,n,(a,b){ foreach(i;lo+a..lo+b){ auto p=&qA[i]; *p=qTimes(*p,f); } });
		qScale[r]=Amp(1,0);
	}
}
// More columns: every row is copied into a wider one. Rows are of 3, 4, 5, 6
// or 8 words, and from there on a number of cache lines.
void qWiden(){
	immutable oldSlots=qSlots, oldStride=qStride, n=qGhost?qN0:qN;
	immutable slots=oldSlots<4?oldSlots+1:oldSlots==4?6:oldSlots<30?oldSlots+8:oldSlots+16;
	qGrow(qOld,qOldBytes,(qN?qN:1)*(slots+2)*8);
	auto old=qBuf, p=qOld;
	qCount(n,n);
	qShare(n,n,(lo,hi){
		foreach(i;lo..hi){
			auto s=old+i*oldStride, d=p+i*(slots+2);
			foreach(k;0..oldSlots) d[k]=s[k];
			foreach(k;oldSlots..slots) d[k]=0;
			d[slots]=s[oldSlots]; d[slots+1]=s[oldSlots+1];
		}
	});
	qBuf=p; qOld=old;
	auto c=qBytes; qBytes=qOldBytes; qOldBytes=c;
	qSlots=slots; qStride=slots+2;
	qOwner.length=slots;
}
// A column gets its place when it is first written: until then it costs nothing.
Col qNew(){ return new Col; }
void qPlace(Col c){
	foreach(s,o;qOwner) if(o is null){ qOwner[s]=c; c.slot=s; return; }
	qWiden();
	qPlace(c);
}
void qRelease(Col c){
	// A product that is still owed to it is written before its place goes.
	if(qLazy.on&&qLazy.c is c) qReal();
	if(c.isLive) qSetLive(c,false);
	if(c is qPart){ qReal(); qPart=null; }
	if(c is qFix) qFix=null;
	if(c is qConst) qConst=null;
	if(c.slot!=size_t.max){ qOwner[c.slot]=null; c.slot=size_t.max; }
}
// A column is about to be written, on the rows of a mask or on all rows.
__gshared bool qWrites;
void qNeed(Col c,Col mask){
	qReal();
	qFullLost();
	qGatesHere=0;
	qWrites=true;
	if(qPlaceless(c)) qStore(c);
	if(c.slot==size_t.max){
		qPlace(c);
		// Where the mask leaves a row out, the column is 0 and not what was there.
		if(mask !is null){ auto v=c.v; qCount(0,qN); qChunks(qN,(lo,hi){ foreach(i;lo..hi) v[i]=0; }); }
		return;
	}
	if(c is qConst) qConst=null;
	if(c.isLive) qTouch(c,mask);
	else{
		if(c is qPart) qPart=null;
		if(c is qFix) qFix=null;
	}
}
// The values of a live column change on the rows of a mask: those rows may
// no longer be in order, and are sorted when the order is next needed. Rows
// of the second run only, if that is the mask. A single qubit is cheaper, and
// handled as qblaze handles it: the rows are dealt out by it beforehand, so
// that each run is in the order of everything else; the statement leaves that
// order alone, and one merge of the runs, which deals the rows out by the new
// values, puts all right again.
void qTouch(Col c,Col mask){
	if(c is qFix) return;
	if(c is qPart){ qFix=c; qPart=null; return; }
	immutable second=mask !is null&&mask is qPart;
	immutable at=qPlaceOf(c);
	if(c.bit&&!second&&qFix is null&&!qDirty[0]&&!qDirty[1]&&qN>=2&&!qShortBlocks(at)){
		qSplitBy(c);
		qFix=c; qPart=null;
		return;
	}
	if(!second) qDirty[0].lose(at);
	qDirty[1].lose(at);
}
// Which of the live columns one is.
size_t qPlaceOf(Col c){ size_t k=0; while(qKey[k] !is c) k++; return k; }
// Whether only a few rows at a time agree on the first live columns, by a
// sample: then they are put in order again faster than they are dealt out.
bool qShortBlocks(size_t columns){
	size_t[] before;
	foreach(c;qKey[0..columns]) if(c.slot!=size_t.max) before~=c.slot;
	if(!before.length) return qN<=64;
	immutable st=qStride;
	size_t rows=0;
	enum samples=16;
	foreach(k;0..samples){
		immutable p=qN/samples*k, second=p>=qN0, lo=second?qN0:0, hi=second?qN:qN0;
		size_t e=p+1;
		while(e<hi&&e<p+256&&qCmp(qBuf+p*st,qBuf+e*st,before)==0) e++;
		rows+=e-p;
	}
	return rows<=64*samples;
}
// A column starts or stops holding a variable. A new one counts least, so the
// order of the rows, which were told apart without it, stays what it is. One
// that goes takes its say with it: the rows may be out of order then, unless
// it had the same value throughout each run.
void qSetLive(Col c,bool on){
	if(c.isLive==on) return;
	if(qOwed) qPay();
	qFullLost();
	if(on){
		// The rows have to be told apart without it, or its values have to
		// put them in order: where the column that told rows apart has gone
		// (a statement that takes a component out of an array defines what
		// holds the component after the array has let go of it), the rows
		// that are alike without the new one are in the order of the one that
		// went, which need not be the order of the new one.
		if(qLoose){ qDirty[]=qLost; qLoose=false; }
		qVerify("before a column holds a variable");
		c.isLive=true;
		if(c.slot==size_t.max&&c !is qPart){
			qReal();
			qPlace(c);
			auto v=c.v;
			qCount(0,qN);
			qChunks(qN,(lo,hi){ foreach(i;lo..hi) v[i]=0; });
		}
		qKey~=c;
		qVerify("a column holds a variable");
		return;
	}
	immutable part=c is qPart;
	if(part){ qReal(); qPart=null; }
	c.isLive=false;
	size_t at=0;
	while(qKey[at] !is c) at++;
	immutable last=at+1==qKey.length;
	foreach(k;at..qKey.length-1) qKey[k]=qKey[k+1];
	qKey=qKey[0..$-1]; qKey.assumeSafeAppend();
	foreach(ref d;qDirty) if(d&&d.from>at) d.from--;
	if(c is qFix) qFix=null;
	else if(!part&&c !is qConst){
		if(!last) foreach(ref d;qDirty) d.lose(at);
		else qLoose=true; // (The order stays, but rows of a run may be alike now.)
	}
	qVerify("a column holds no variable",false);
}
// SLQ_THREADS sets the number of threads (default: one per CPU that the
// process may run on). When loops are split, and into what, starts from
// qblaze's rules: a state of up to 64 KiB is handled by one thread; a pass
// that merges or copies is cut into pieces of at most 16 MiB, a statement per
// row into pieces of the size of a core's share of its second-level cache.
// Where qblaze has one piece per thread, there are sixteen here, so that a
// thread that is done can take some from one that is not (see Threads).
// SLQ_PARALLEL_ROWS overrides the first with a number of rows, for tests. The
// threads start only when a state gets that large, so a program without
// superposition never pays for them.
__gshared size_t qThreads=0, qWanted=0, qParallelRows=0;
__gshared size_t qThreshold=64<<10, qItemMin=1<<10, qItemMax=16<<20, qChunk=256<<10;
__gshared bool qConfigured, qProfiling, qBuckets, qFused;
// Unless SLQ_SORT or SLQ_STREAM say otherwise, the runtime finds out whether
// memory sets the pace. In a loop over a state well beyond the caches, one
// piece is done before the other threads may start, and timed; then the rest,
// side by side, each piece timed. If a piece done side by side takes more
// than one and a half times what it takes alone (the median of six loops:
// a ratio below two thirds), memory is what the threads wait for,
// and from then on fewer rows are moved, at the price of more work per row:
// rows that a pass writes one after the other go past the cache, and a
// multiplication deals its products into the buckets of the sort itself
// (SLQ_SORT=fused). On an EPYC 7702 that was 5 to 16% slower on one to four
// threads and 15 to 28% faster on 16 to 64.
__gshared bool qAuto=true, qDecided, qTight;
__gshared double[6] qRatios;
__gshared size_t qRatioCount;
__gshared double qRatio;
void qSample(double ratio){
	import std.algorithm : sort;
	qRatios[qRatioCount++]=ratio;
	if(qRatioCount<qRatios.length) return;
	auto all=qRatios.dup;
	all.sort();
	qRatio=0.5*(all[$/2-1]+all[$/2]);
	qDecided=true;
	if(qRatio<0.65){
		qTight=true;
		qFused=qBuckets;
		if(qDealFrom) qStreamFrom=qDealFrom;
	}
}
void qConfigure(){
	import core.stdc.stdlib : getenv, strtoul;
	import core.stdc.string : strcmp;
	if(qConfigured) return;
	qConfigured=true;
	if(auto e=getenv("SLQ_THREADS")) qWanted=strtoul(e,null,10);
	if(auto e=getenv("SLQ_PARALLEL_ROWS")) qParallelRows=strtoul(e,null,10);
	if(auto e=getenv("SLQ_BUCKET_ROWS")) qBucketRows=strtoul(e,null,10);
	if(auto e=getenv("SLQ_PROFILE")) qProfiling=e[0]!='0'&&e[0]!=0;
	if(auto e=getenv("SLQ_FULL_ROWS")){ qFullFrom=strtoul(e,null,10); if(!qFullFrom) qFullFrom=size_t.max; }
	if(auto e=getenv("SLQ_CHECK")){ qChecking=e[0]!='0'&&e[0]!=0; qTracing=e[0]=='2'; }
	if(getenv("SLQ_STREAM")||getenv("SLQ_SORT")) qAuto=false;
	if(auto e=getenv("SLQ_STREAM")){
		immutable from=strtoul(e,null,10);
		qStreamFrom=qDealFrom=from<<20;
	}
	// How rows are put in order: by dealing them into buckets first, or with
	// SLQ_SORT=quick by the sort that qblaze has. SLQ_SORT=fused is the
	// buckets again, with a statement that writes the second run dealing its
	// rows into them itself (see qMulConst).
	qBuckets=true;
	if(auto e=getenv("SLQ_SORT")){ qBuckets=strcmp(e,"quick")!=0; qFused=strcmp(e,"fused")==0; }
}
// A core's share of its second-level cache, the smallest there is: what a
// thread can work on without leaving that cache.
void qCaches(){
	size_t share=size_t.max;
	size_t[8] whole;
	version(linux){
		import std.file : dirEntries, SpanMode, readText;
		import std.path : baseName;
		import std.string : strip;
		import std.conv : to;
		import std.algorithm : splitter, startsWith, findSplit;
		try foreach(cpu;dirEntries("/sys/devices/system/cpu",SpanMode.shallow)){
			auto name=baseName(cpu.name);
			if(!name.startsWith("cpu")||name.length<4||name[3]<'0'||name[3]>'9') continue;
			try foreach(idx;dirEntries(cpu.name~"/cache",SpanMode.shallow)){
				if(!baseName(idx.name).startsWith("index")) continue;
				immutable level=readText(idx.name~"/level").strip.to!size_t;
				auto type=readText(idx.name~"/type").strip;
				if(level<2||level>=whole.length||(type!="Data"&&type!="Unified")) continue;
				auto size=readText(idx.name~"/size").strip;
				size_t unit=1;
				if(size.length&&(size[$-1]=='K'||size[$-1]=='M')){ unit=size[$-1]=='K'?1024:1024*1024; size=size[0..$-1]; }
				immutable bytes=size.to!size_t*unit;
				if(bytes&&(!whole[level]||bytes<whole[level])) whole[level]=bytes;
				if(level!=2) continue;
				size_t sharing=0;
				foreach(part;readText(idx.name~"/shared_cpu_list").strip.splitter(',')){
					auto ends=part.findSplit("-");
					sharing+=ends[1].length?ends[2].to!size_t-ends[0].to!size_t+1:1;
				}
				if(bytes/(sharing?sharing:1)&&bytes/(sharing?sharing:1)<share) share=bytes/(sharing?sharing:1);
			}catch(Exception){}
		}catch(Exception){}
	}
	qChunk=share==size_t.max?256<<10:share;
	// For tests: a share of the cache so small that the sort deals into fewer buckets.
	import core.stdc.stdlib : getenv, strtoul;
	if(auto e=getenv("SLQ_CHUNK")) qChunk=strtoul(e,null,10);
	// The last cache before memory, one of them: what threads that share it can hand each other cheaply.
	size_t last=32<<20;
	foreach(bytes;whole) if(bytes) last=bytes;
	if(qDealFrom==size_t.max) qDealFrom=last;
}
void qInit(){
	import std.parallelism : totalCPUs;
	qCpus=totalCPUs;
	qThreads=qWanted>=1?qWanted:qCpus;
	qCaches();
	if(qThreads<=1){ qThreads=1; return; }
	qStartThreads();
}
// ---- Threads ----
// Loops over rows are shared out by a pool of the runtime's own. Every thread
// has a number, and a loop is cut into as many shares as there are threads,
// one behind the other: thread k works on share k of every loop. So a thread
// mostly meets, in one pass, the rows that it wrote in the pass before: in
// its own cache and, on a machine with several memory nodes, in memory near
// it. When any thread could take any piece, most of what a pass read lay in
// the cache of some other core, and on a machine with many caches that is
// slower than reading it from memory. A share is cut into pieces; its thread
// takes them from the front, and a thread that is done with its own takes
// pieces off the back of the others, so no loop waits for a thread that is
// late. Between loops the threads keep looking for the next one for a fifth
// of a millisecond before they go to sleep, as the loops of a statement
// follow each other faster than a sleeping thread wakes; not so when there
// are more threads than CPUs.
__gshared size_t qCpus;
__gshared shared(ulong)[] qLots; // per thread, a cache line each: the pieces left of its share (first<<32 | end), and its time at work
shared uint qLoop;               // odd while a loop is open; another value for every loop
shared uint qInside;             // threads that are looking at the open loop
shared uint qPending;            // its pieces that are not finished
shared uint qAsleep;             // threads that sleep
shared bool qFailed;
__gshared Throwable qThrown;     // what a piece threw, for the thread that started the loop
__gshared void delegate(size_t,size_t) qJob;
__gshared size_t qJobUnits, qJobPieces;
__gshared long qSpinTicks, qBusy, qOffered;
__gshared bool qTimed; // the pieces of the open loop are timed: for the profile, or to see how the threads fare together
// When the program ends, the threads have to be gone before the garbage
// collector is: its last collection frees what belongs to threads that it
// does not wait for, and such a thread crashes when it is next spoken to.
import core.sys.posix.pthread : pthread_mutex_t, pthread_cond_t, pthread_mutex_init, pthread_cond_init, pthread_mutex_lock, pthread_mutex_unlock, pthread_cond_wait, pthread_cond_broadcast;
import core.thread : Thread;
__gshared pthread_mutex_t qWakeLock;
__gshared pthread_cond_t qWake;
__gshared Thread[] qWorkers;
shared bool qOver;
shared static ~this(){
	import core.atomic : atomicStore;
	if(!qWorkers.length) return;
	atomicStore(qOver,true);
	pthread_mutex_lock(&qWakeLock);
	pthread_cond_broadcast(&qWake);
	pthread_mutex_unlock(&qWakeLock);
	foreach(thread;qWorkers) thread.join();
}
bool qInLoop; // per thread: at work on a piece, from where no loop is shared again
// SLQ_PIN=1 ties every thread to a CPU of its own, spread evenly over the
// cores that the process may use in the order of package, last-level cache
// and core (one CPU per core before any second one). Not by default: two
// programs that did so at once would sit on the same CPUs. (On 64 threads of
// an EPYC 7702 it took a tenth off the time.) SLQ_PIN=2 leaves the choice to
// the system: a thread stays on the CPU that it is on when it takes its
// first piece, if no other thread of the pool has that core; one that has to
// share a core tries again at the next loop, by when the system has usually
// moved it.
__gshared int[] qPinTo, qCoreOf;
__gshared shared(ubyte)[] qCoreTaken, qCpuTaken;
__gshared int qPinMode;
shared int qCoresLeft, qStaying;
bool qStays; // per thread
void qPinHere(){
	version(linux){
		import core.sys.linux.sched : cpu_set_t, sched_setaffinity, sched_getcpu, CPU_SET;
		import core.atomic : cas, atomicOp, atomicLoad;
		immutable cpu=sched_getcpu();
		if(cpu<0||cpu>=qCoreOf.length||qCoreOf[cpu]<0) return;
		bool mine=cas(&qCoreTaken[qCoreOf[cpu]],cast(ubyte)0,cast(ubyte)1);
		if(mine){ atomicOp!"-="(qCoresLeft,1); cas(&qCpuTaken[cpu],cast(ubyte)0,cast(ubyte)1); }
		else if(atomicLoad(qCoresLeft)<=0) mine=cas(&qCpuTaken[cpu],cast(ubyte)0,cast(ubyte)1); // more threads than cores
		if(!mine) return;
		cpu_set_t one;
		CPU_SET(cpu,&one);
		if(sched_setaffinity(0,one.sizeof,&one)==0){ qStays=true; atomicOp!"+="(qStaying,1); }
	}
}
void qPinPlan(){
	version(linux){
		import core.sys.linux.sched : cpu_set_t, sched_getaffinity, CPU_ISSET;
		import std.file : readText;
		import std.string : strip;
		import std.conv : to;
		import std.algorithm : sort;
		cpu_set_t allowed;
		if(sched_getaffinity(0,allowed.sizeof,&allowed)!=0) return;
		static struct Cpu{ long node, cache, core; int id; }
		Cpu[] cpus;
		foreach(id;0..cast(int)(8*allowed.sizeof)) if(CPU_ISSET(id,&allowed)){
			immutable dir="/sys/devices/system/cpu/cpu"~id.to!string~"/";
			long number(string what){
				try{
					auto text=readText(dir~what).strip;
					size_t end=0;
					while(end<text.length&&text[end]>='0'&&text[end]<='9') end++;
					return text[0..end].to!long;
				}catch(Exception){ return 0; }
			}
			cpus~=Cpu(number("topology/physical_package_id"),number("cache/index3/shared_cpu_list"),number("topology/core_id"),id);
		}
		if(!cpus.length) return;
		cpus.sort!((a,b)=>a.node!=b.node?a.node<b.node:a.cache!=b.cache?a.cache<b.cache:a.core!=b.core?a.core<b.core:a.id<b.id);
		int[] firsts, others;
		foreach(i,c;cpus){
			if(i&&cpus[i-1].node==c.node&&cpus[i-1].core==c.core) others~=c.id;
			else firsts~=c.id;
		}
		if(qPinMode==2){
			int most=0;
			foreach(c;cpus) if(c.id>most) most=c.id;
			qCoreOf=new int[most+1];
			qCoreOf[]=-1;
			int core=-1;
			foreach(i,c;cpus){
				if(!i||cpus[i-1].node!=c.node||cpus[i-1].core!=c.core) core++;
				qCoreOf[c.id]=core;
			}
			qCoreTaken=new shared(ubyte)[core+1];
			qCpuTaken=new shared(ubyte)[most+1];
			qCoresLeft=core+1;
			return;
		}
		auto all=firsts~others;
		qPinTo=new int[qThreads];
		foreach(t;0..qThreads) qPinTo[t]=qThreads<=firsts.length?firsts[t*firsts.length/qThreads]:all[t%all.length];
	}
}
void qPinSelf(size_t me){
	version(linux){
		import core.sys.linux.sched : cpu_set_t, sched_setaffinity, CPU_SET;
		if(me>=qPinTo.length) return;
		cpu_set_t one;
		CPU_SET(qPinTo[me],&one);
		sched_setaffinity(0,one.sizeof,&one);
	}
}
void qStartThreads(){
	import core.time : MonoTime;
	import core.thread : Thread;
	qLots=new shared(ulong)[(qThreads+1)*8];
	pthread_mutex_init(&qWakeLock,null);
	pthread_cond_init(&qWake,null);
	{
		import core.stdc.stdlib : getenv;
		auto e=getenv("SLQ_PIN");
		if(e !is null&&e[0]!='0'&&e[0]!=0){
			qPinMode=e[0]=='2'?2:1;
			qPinPlan();
			qPinSelf(0);
		}
	}
	qSpinTicks=qThreads<=qCpus?MonoTime.ticksPerSecond/5000:0;
	static void start(size_t me){
		auto thread=slqDeepThread((){ qWorker(me); },slqStackSize()/8);
		thread.isDaemon=true;
		qWorkers~=thread;
	}
	foreach(me;1..qThreads) start(me);
}
void qWorker(size_t me){
	import core.atomic : atomicLoad, atomicOp, pause;
	import core.time : MonoTime;
	slqIsWorker=true;
	qPinSelf(me);
	uint last=0;
	for(;;){
		uint s;
		long idle=0;
		size_t spins=0;
		bool sleepy=!qSpinTicks;
		for(;;){
			s=atomicLoad(qLoop);
			if((s&1)&&s!=last) break;
			if(atomicLoad(qOver)) return;
			if(!sleepy){
				pause();
				if((++spins&127)==0){
					immutable now=MonoTime.currTime.ticks;
					if(!idle) idle=now;
					else if(now-idle>qSpinTicks) sleepy=true;
				}
				continue;
			}
			pthread_mutex_lock(&qWakeLock);
			atomicOp!"+="(qAsleep,1);
			bool over=false;
			for(;;){
				s=atomicLoad(qLoop);
				if((s&1)&&s!=last) break;
				if(atomicLoad(qOver)){ over=true; break; }
				pthread_cond_wait(&qWake,&qWakeLock);
			}
			atomicOp!"-="(qAsleep,1);
			pthread_mutex_unlock(&qWakeLock);
			if(over) return;
			break;
		}
		last=s;
		// Only while the loop is open is what describes it to be relied on.
		atomicOp!"+="(qInside,1);
		if(atomicLoad(qLoop)==s){ qInLoop=true; qTake(me); qInLoop=false; }
		atomicOp!"-="(qInside,1);
	}
}
// The pieces of the open loop that thread `me` gets to do.
void qTake(size_t me){
	import core.atomic : atomicLoad, atomicOp, cas;
	import core.time : MonoTime;
	immutable threads=qThreads, units=qJobUnits, pieces=qJobPieces;
	auto part=qJob;
	if(qPinMode==2&&!qStays) qPinHere();
	void piece(size_t k){
		immutable lo=units/pieces*k+(k<units%pieces?k:units%pieces), hi=units/pieces*(k+1)+(k+1<units%pieces?k+1:units%pieces);
		immutable began=qTimed?MonoTime.currTime.ticks:0;
		try{ if(lo<hi) part(lo,hi); }
		catch(Throwable e){ if(cas(&qFailed,false,true)) qThrown=e; }
		qFence();
		if(began) atomicOp!"+="(qLots[me*8+1],cast(ulong)(MonoTime.currTime.ticks-began));
		atomicOp!"-="(qPending,1);
	}
	auto mine=&qLots[me*8];
	for(;;){
		immutable r=atomicLoad(*mine);
		immutable first=cast(uint)(r>>32), end=cast(uint)r;
		if(first>=end) break;
		if(cas(mine,r,(cast(ulong)(first+1)<<32)|end)) piece(first);
	}
	foreach(d;1..threads){
		auto theirs=&qLots[(me+d)%threads*8];
		for(;;){
			immutable r=atomicLoad(*theirs);
			immutable first=cast(uint)(r>>32), end=cast(uint)r;
			if(first>=end) break;
			if(cas(theirs,r,(cast(ulong)first<<32)|(end-1))) piece(end-1);
		}
	}
}
// Shares a loop of `pieces` pieces over [0, units) among the threads and
// takes part in it.
void qLoopOver(size_t units,size_t pieces,scope void delegate(size_t,size_t) part,bool sample=false){
	import core.atomic : atomicLoad, atomicStore, atomicOp, cas, pause;
	import core.thread : Thread;
	import core.time : MonoTime;
	immutable threads=qThreads;
	if(pieces>uint.max/2) pieces=uint.max/2;
	qJob=part; qJobUnits=units; qJobPieces=pieces;
	foreach(t;0..threads) atomicStore(qLots[t*8],(cast(ulong)(pieces*t/threads)<<32)|(pieces*(t+1)/threads));
	atomicStore(qPending,cast(uint)pieces);
	immutable began=qProfiling?MonoTime.currTime.ticks:0;
	// One piece alone first, if this loop is to say how the threads fare
	// together: its time against that of the pieces done side by side.
	long solo=0;
	size_t soloUnits=0;
	immutable sampling=sample&&pieces>=2*threads&&!atomicLoad(qAsleep);
	qTimed=qProfiling||sampling;
	if(sampling){
		immutable hi=units/pieces+(units%pieces?1:0);
		atomicStore(qLots[0],(1UL<<32)|(pieces/threads));
		immutable t0=MonoTime.currTime.ticks;
		qInLoop=true;
		try part(0,hi);
		catch(Throwable e){ if(cas(&qFailed,false,true)) qThrown=e; }
		qInLoop=false;
		qFence();
		solo=MonoTime.currTime.ticks-t0; soloUnits=hi;
		atomicOp!"-="(qPending,1);
	}
	immutable open=atomicLoad(qLoop)+1;
	atomicStore(qLoop,open);
	if(atomicLoad(qAsleep)){
		pthread_mutex_lock(&qWakeLock);
		pthread_cond_broadcast(&qWake);
		pthread_mutex_unlock(&qWakeLock);
	}
	qInLoop=true;
	qTake(0);
	qInLoop=false;
	// Until all pieces are done, and then until no thread looks at the loop any more.
	for(size_t i=0;atomicLoad(qPending);i++){ if(qSpinTicks&&(i&4095)!=4095) pause(); else Thread.yield(); }
	atomicStore(qLoop,open+1);
	for(size_t i=0;atomicLoad(qInside);i++){ if(qSpinTicks&&(i&4095)!=4095) pause(); else Thread.yield(); }
	qJob=null;
	if(qTimed){
		long busy=0;
		foreach(t;0..threads){ busy+=cast(long)atomicLoad(qLots[t*8+1]); atomicStore(qLots[t*8+1],0UL); }
		// What a unit took alone, over what it took side by side.
		if(solo>0&&busy>0&&units>soloUnits) qSample(cast(double)solo*(units-soloUnits)/(cast(double)busy*soloUnits));
		if(began){
			qOffered+=(MonoTime.currTime.ticks-began)*threads;
			qBusy+=busy+solo;
		}
	}
	if(qThrown !is null){
		auto e=qThrown;
		qThrown=null;
		atomicStore(qFailed,false);
		if(auto x=cast(SlqError)e) if(x.worker) x.frames~=slqFramesNow(); // (what this thread was doing goes with it)
		throw e;
	}
}
// SLQ_PROFILE=1 prints where the time went, and the largest state, at the end.
__gshared string qCurrent;
__gshared long qStarted, qBegan, qSplit;
__gshared ulong qRowsRead, qRowsWritten; // by passes over the rows, for the profile
pragma(inline,true) void qCount(size_t read,size_t written){ qRowsRead+=read; qRowsWritten+=written; }
__gshared long[string] qSpent;
__gshared size_t qPeak;
void qProfile(string what){
	if(!qProfiling) return;
	import core.time : MonoTime;
	immutable now=MonoTime.currTime.ticks;
	if(!qBegan) qBegan=now;
	if(qCurrent.length) qSpent[qCurrent]+=now-qStarted;
	qCurrent=what; qStarted=now;
	if(qN>qPeak) qPeak=qN;
}
void qReport(){
	if(!qProfiling) return;
	import core.time : MonoTime;
	import std.algorithm : sort;
	qProfile(null);
	auto keys=qSpent.keys;
	keys.sort!((a,b)=>qSpent[a]>qSpent[b]);
	immutable second=cast(double)MonoTime.ticksPerSecond, whole=(qStarted-qBegan)/second, split=qSplit/second;
	// Whether this was built without its checks (slq2d --yolo) shows in its times.
	version(D_NoBoundsChecks) enum checks="no bounds checks"; else enum checks="bounds checks";
	fprintf(stderr,"slq2d: largest state %llu rows of %llu bytes, %llu threads, %s sort, %s\n",cast(ulong)qPeak,cast(ulong)qStride*8,cast(ulong)(qThreads?qThreads:1),qFused?"fused".ptr:qBuckets?"bucket".ptr:"quick".ptr,checks.ptr);
	// What is not a loop over rows runs on one thread whatever their number.
	fprintf(stderr,"slq2d: %10.3f s  in all, of which %.3f s (%.2f%%) outside the loops that threads share\n",whole,whole-split,whole>0?100*(whole-split)/whole:0.0);
	// Threads that wait, for a loop to reach them or for the last piece of one, are not at work.
	if(qOffered) fprintf(stderr,"slq2d: threads at work %.0f%% of the time that the loops they share took\n",100.0*qBusy/qOffered);
	if(qGatesInSort) fprintf(stderr,"slq2d: %llu measured gates were applied in the sort of the second run: %llu with no pass after it, %llu sorted into the other block\n",cast(ulong)qGatesInSort,cast(ulong)qGatesSettled,cast(ulong)qGatesAcross);
	if(qDecided) fprintf(stderr,"slq2d: side by side a thread got %.2f of what it gets alone: %s\n",qRatio,
		qTight?"memory sets the pace, so rows go past the cache and products are dealt as they are made".ptr:"they set the pace themselves".ptr);
	if(qPinTo.length) fprintf(stderr,"slq2d: threads tied to CPUs %d to %d\n",qPinTo[0],qPinTo[$-1]);
	if(qPinMode==2){ import core.atomic : atomicLoad; fprintf(stderr,"slq2d: %d of %llu threads stayed on the CPU that they were on\n",atomicLoad(qStaying),cast(ulong)qThreads); }
	// How often the state went through memory: a pass over all rows of the largest state counts once.
	fprintf(stderr,"slq2d: rows read %llu, written %llu: %.1f and %.1f times the largest state; %.1f of the latter past the cache\n",qRowsRead,qRowsWritten,cast(double)qRowsRead/(qPeak?qPeak:1),cast(double)qRowsWritten/(qPeak?qPeak:1),cast(double)qRowsPast/(qPeak?qPeak:1));
	version(linux){
		// How much of the memory the system gave in huge pages: without them, sorting misses the TLB.
		import core.stdc.stdio : fopen, fclose, fgets, sscanf;
		if(auto f=fopen("/proc/self/smaps_rollup","r")){
			char[256] text;
			ulong rss, huge, v;
			while(fgets(text.ptr,256,f)){
				if(sscanf(text.ptr,"Rss: %llu",&v)==1) rss=v;
				if(sscanf(text.ptr,"AnonHugePages: %llu",&v)==1) huge=v;
			}
			fclose(f);
			fprintf(stderr,"slq2d: memory held at the end %.2f GiB, %.2f GiB of it in huge pages\n",rss/1048576.0,huge/1048576.0);
		}
	}
	foreach(k;keys) fprintf(stderr,"slq2d: %10.3f s  %.*s\n",qSpent[k]/second,cast(int)k.length,k.ptr);
}
// Whether a pass over `rows` rows is split at all, and into how many pieces
// of at most `most` bytes.
pragma(inline,true) bool qWide(size_t rows){ return qParallelRows?rows>=qParallelRows:rows*qStride*8>qThreshold; }
size_t qPieces(size_t rows,size_t most){
	if(!qWide(rows)) return 1;
	if(!qThreads) qInit();
	immutable thr=qThreads;
	if(thr==1) return 1;
	if(qParallelRows){
		immutable least=qParallelRows/4, m=least>1?rows/least:rows;
		return m<thr*8?m:thr*8;
	}
	immutable bytes=rows*qStride*8;
	if(bytes<=qItemMin*thr) return bytes/qItemMin;
	// Sixteen pieces to a share at least. What a thread that is done cannot
	// take from the others is the piece that each of them is at: with four
	// to a share, threads were at work 82 to 84% of the time on 32 and 64.
	immutable each=(bytes+most*thr-1)/(most*thr);
	return thr*(each<16?16:each);
}
// Calls part(lo, hi) for consecutive pieces of [0, units), which stand for
// `rows` rows, on several threads if there are enough rows. Pieces never
// overlap.
void qShare(size_t units,size_t rows,scope void delegate(size_t,size_t) part,size_t most=0){
	import core.time : MonoTime;
	immutable wide=qWide(rows)&&units>=2;
	// The profile counts a loop that more threads would share, however many there are.
	immutable began=qProfiling&&wide?MonoTime.currTime.ticks:0;
	scope(exit) if(began) qSplit+=MonoTime.currTime.ticks-began;
	size_t pieces=wide&&!qInLoop?qPieces(rows,most?most:qItemMax):1;
	if(pieces>units) pieces=units;
	if(pieces<=1){ part(0,units); qFence(); return; }
	qLoopOver(units,pieces,part,qAuto&&!qDecided&&most==0&&(qParallelRows||(qDealFrom&&rows*qStride*8>=2*qDealFrom)));
}
void qChunks(size_t n,scope void delegate(size_t,size_t) part){ qShare(n,n,part); }
// The same over fixed blocks of rows, each with its number: for sums and
// counts that must not depend on the number of threads.
enum size_t qBlock=4096;
void qBlocks(size_t n,scope void delegate(size_t,size_t,size_t) part){
	immutable blocks=(n+qBlock-1)/qBlock;
	qShare(blocks,n,(lo,hi){ foreach(b;lo..hi) part(b,b*qBlock,(b+1)*qBlock<n?(b+1)*qBlock:n); });
}
double qSum(size_t n,scope double delegate(size_t) term){
	immutable blocks=(n+qBlock-1)/qBlock;
	if(blocks<=1){ double s=0; foreach(i;0..n) s+=term(i); return s; }
	auto sums=new double[blocks];
	qBlocks(n,(b,lo,hi){ double s=0; foreach(i;lo..hi) s+=term(i); sums[b]=s; });
	double total=0;
	foreach(s;sums) total+=s;
	return total;
}
// ---- Order ----
// The places that tell rows apart, the one that counts most first; without
// that of `skip`, a 0/1 column whose two values a gate is about to bring together.
size_t[] qKeySlots(Col skip){
	size_t[] r;
	foreach(c;qKey) if(c !is skip){
		if(c.slot==size_t.max) slqFail("internal error: a column without a place tells rows apart");
		r~=c.slot;
	}
	return r;
}
pragma(inline,true) int qCmp(const(long)* a,const(long)* b,const(size_t)[] key){
	foreach(s;key){
		immutable x=cast(ulong)a[s], y=cast(ulong)b[s];
		if(x!=y) return x<y?-1:1;
	}
	return 0;
}
// The sort that qblaze has: the quicksort of Rust's standard library (pivot
// by a median of three, of medians of three from a hundred rows on; a split
// that moves each row once; insertion sort for twenty rows or fewer), with
// the smaller side of every split handed to whichever thread is free, down to
// stretches of 64 KiB, which one thread finishes. `one` is for a single key
// column. One thing is added: rows equal to a pivot that nothing is below are
// stepped over at once. A state in order has no equal rows, but one that a bad
// forget has left should be found out and not take forever.
struct QStretch{ long* v; size_t n; }
struct QSort(bool one){
	size_t st, ks;
	const(size_t)[] key;
	pragma(inline,true) bool less(const(long)* a,const(long)* b){
		static if(one) return cast(ulong)a[ks]<cast(ulong)b[ks];
		else return qCmp(a,b,key)<0;
	}
	void insertion(long* v,size_t n,long* tmp){
		foreach(i;1..n){
			auto tail=v+i*st, sift=tail-st;
			if(!less(tail,sift)) continue;
			qPut(tmp,tail,st);
			long* gap;
			for(;;){
				qPut(sift+st,sift,st);
				gap=sift;
				if(sift is v) break;
				sift-=st;
				if(!less(tmp,sift)) break;
			}
			qPut(gap,tmp,st);
		}
	}
	// Brings the rows that go before the pivot to the front and returns how
	// many they are: those below it, or with `le` those not above it.
	size_t split(bool le)(long* v,size_t len,const(long)* pivot,long* tmp){
		if(!len) return 0;
		pragma(inline,true) bool goes(const(long)* x){
			static if(le) return !less(pivot,x);
			else return less(x,pivot);
		}
		auto gap=tmp, left=v, right=v+len*st;
		outer: for(;;){
			while(left<right&&goes(left)) left+=st;
			for(;;){
				right-=st;
				if(left>=right) break outer;
				if(goes(right)) break;
			}
			qPut(gap,left,st);
			qPut(left,right,st);
			gap=right;
			left+=st;
		}
		if(gap !is tmp) qPut(gap,tmp,st);
		return (left-v)/st;
	}
	size_t pivotOf(long* v,size_t len){
		auto a=v+len/4*st, b=v+len/4*2*st, c=v+len/4*3*st;
		if(len>=8){
			void sort2(ref long* x,ref long* y){ if(less(x,y)){ auto t=x; x=y; y=t; } }
			void sort3(ref long* x,ref long* y,ref long* z){ sort2(x,y); sort2(y,z); sort2(x,y); }
			if(len>=100){
				void adjacent(ref long* x){ auto lo=x-st, hi=x+st; sort3(lo,x,hi); }
				adjacent(a); adjacent(b); adjacent(c);
			}
			sort3(a,b,c);
		}
		return (b-v)/st;
	}
	void swap(long* a,long* b,long* tmp){
		if(a is b) return;
		qPut(tmp,a,st); qPut(a,b,st); qPut(b,tmp,st);
	}
	// Splits a stretch around a pivot, which ends up between the two sides:
	// returns the number of rows before it.
	size_t partition(long* v,size_t len,long* tmp){
		swap(v,v+pivotOf(v,len)*st,tmp);
		immutable lt=split!false(v+st,len-1,v,tmp);
		swap(v,v+lt*st,tmp);
		return lt;
	}
	// The rows at the front of a stretch that equal its first row, which nothing is below.
	size_t same(long* v,size_t len,long* tmp){ return 1+split!true(v+st,len-1,v,tmp); }
	void sort(long* v,size_t len,long* tmp){
		while(len>20){
			immutable lt=partition(v,len,tmp);
			if(lt==0){ immutable eq=same(v,len,tmp); v+=eq*st; len-=eq; continue; }
			sort(v,lt,tmp);
			v+=(lt+1)*st; len-=lt+1;
		}
		insertion(v,len,tmp);
	}
}
void qQuick(bool one)(QStretch[] todo,const(size_t)[] key){
	import core.sync.mutex : Mutex;
	import core.sync.condition : Condition;
	import core.atomic : atomicOp, atomicLoad;
	import core.time : MonoTime;
	immutable st=qStride;
	QSort!one s;
	s.st=st; s.key=key; s.ks=key[0];
	size_t rows=0;
	foreach(t;todo) rows+=t.n;
	qCount(rows,rows);
	immutable wide=qWide(rows);
	immutable began=qProfiling&&wide?MonoTime.currTime.ticks:0;
	scope(exit) if(began) qSplit+=MonoTime.currTime.ticks-began;
	immutable threads=wide&&qPieces(rows,qItemMax)>=2?qThreads:1;
	immutable seq=65536/(st*8)>40?65536/(st*8):40;
	auto m=new Mutex;
	auto idle=new Condition(m);
	auto stack=todo.dup;
	size_t open=stack.length;
	shared size_t moved;
	void work(){
		// A row to itself for every thread, on its stack: rows from the heap
		// lie 48 bytes apart, and threads would fight over their cache lines.
		long[64] space=void;
		auto tmp=st<=64?space.ptr:(new long[st+16]).ptr+8;
		for(;;){
			m.lock();
			while(!stack.length&&open) idle.wait();
			if(!stack.length){ m.unlock(); break; }
			auto t=stack[$-1];
			stack=stack[0..$-1]; stack.assumeSafeAppend();
			m.unlock();
			auto v=t.v;
			auto len=t.n;
			size_t passed=0;
			while(len>seq){
				passed+=len;
				immutable lt=s.partition(v,len,tmp);
				if(lt==0){ immutable eq=s.same(v,len,tmp); v+=eq*st; len-=eq; continue; }
				// The smaller side is for another thread, the larger is carried on with.
				immutable after=len-lt-1;
				QStretch sub;
				if(lt<=after){ sub=QStretch(v,lt); v+=(lt+1)*st; len=after; }
				else{ sub=QStretch(v+(lt+1)*st,after); len=lt; }
				if(sub.n>1){
					m.lock();
					stack~=sub; open++;
					m.unlock();
					idle.notify();
				}
			}
			s.sort(v,len,tmp);
			atomicOp!"+="(moved,passed);
			m.lock();
			immutable done=--open==0;
			m.unlock();
			if(done) idle.notifyAll();
		}
	}
	if(threads==1) work();
	else qLoopOver(threads,threads,(lo,hi){ foreach(thread;lo..hi) work(); });
	qCount(atomicLoad(moved),atomicLoad(moved));
}
// The usual way to put rows in order. They are first dealt into buckets by
// the leading bits of their key, each thread its own share of the rows, and
// every bucket is then sorted by itself, small enough to stay in a cache.
// How wide the values of the key columns are is taken from a sample: a row
// that is beyond it lands in the last bucket it could belong to, and the sort
// of a bucket compares whole values, so a poor guess costs time only.
//
// The n rows come from `row(i,buf)`, which gives the place of row i or makes
// the row up in buf, and end up in order at dst; the second block holds the
// buckets on the way. With `made` unset they are the rows at dst themselves;
// with it they are computed from other rows, such as the second run from the
// first: a statement that writes a run and leaves it out of order then costs
// no pass of its own.
struct QPair{ ulong k; size_t i; }
QPair[] qPairsA, qPairsB; // per thread
long[] qRowBuf, qHeld; // per thread
ubyte[] qHeldRows;
__gshared size_t[] qCounts;
// What a gate that is measured at once asks of the sort of the second run:
// when a bucket is in order, its rows are walked against the rows of the
// first run with keys of the same range, which are in order already. To two
// rows that meet the gate is applied there and then: the row of the first run
// gets its new amplitude where it is, that of the second as it is written. A
// row without partner is left as it is. What the rows add to the
// probabilities of the two outcomes is summed in the order of the keys, over
// ranges of keys that depend on the number of rows alone, and these sums in
// their order: not on the threads, and not on the caches of the machine.
struct QGated{
	long* r0;        // the first run
	size_t n0, as;   // its rows, and where in a row the amplitude is
	size_t slot=size_t.max; // the column of the qubit, if it has one
	double[8] em;    // the matrix, with what is owed to the amplitudes of each run
	long* stage;     // where rows that are made up are kept between the count and the deal, if they are
	long* via;       // where the rows are dealt to, if not the second block
	double[] sums;   // per range of keys, for the two outcomes
	size_t[] counts; // per bucket: pairs, rows without partner, and the rows that each outcome leaves
	size_t[] start, first; // where each bucket begins in the second run and in the first
	double p0=0, p1=0;
	size_t pairs, singles, alive0, alive1;
}
__gshared size_t qGatesInSort, qGatesSettled, qGatesAcross;
// Rows of three words, in the order of the low bits of the first: a column
// and an amplitude, which is what the rows of a register in superposition
// are. The rows themselves go to and fro between their place and a buffer of
// the thread, some bits of the key at a time, so that there is nothing to put
// together afterwards. Up to 22 bits take two passes, which leaves the rows
// in their place; where they end up is returned.
long[] qRowsA; // per thread
long* qSortRows3(long* x,size_t m,int low){
	if(m<2||low<=0) return x;
	if(m<=32){
		foreach(i;1..m){
			immutable k=cast(ulong)x[3*i];
			immutable re=x[3*i+1], im=x[3*i+2];
			size_t j=i;
			for(;j>0&&cast(ulong)x[3*j-3]>k;j--){ x[3*j]=x[3*j-3]; x[3*j+1]=x[3*j-2]; x[3*j+2]=x[3*j-1]; }
			x[3*j]=cast(long)k; x[3*j+1]=re; x[3*j+2]=im;
		}
		return x;
	}
	if(qRowsA.length<3*m) qRowsA.length=3*(m+m/2+16);
	auto from=x, to=qRowsA.ptr;
	immutable passes=low<=8?1:low<=22?2:3, bits=(low+passes-1)/passes;
	immutable size_t mask=(size_t(1)<<bits)-1, width=mask+1;
	uint[2048][3] count=void;
	foreach(p;0..passes) count[p][0..width]=0;
	// What every pass needs to know, from one look at the keys.
	if(passes==1) foreach(j;0..m) count[0][cast(ulong)from[3*j]&mask]++;
	else if(passes==2) foreach(j;0..m){ immutable k=cast(ulong)from[3*j]; count[0][k&mask]++; count[1][(k>>bits)&mask]++; }
	else foreach(j;0..m){ immutable k=cast(ulong)from[3*j]; count[0][k&mask]++; count[1][(k>>bits)&mask]++; count[2][(k>>(2*bits))&mask]++; }
	foreach(p;0..passes){
		auto c=count[p].ptr;
		uint sum=0;
		foreach(d;0..width){ immutable t=c[d]; c[d]=sum; sum+=t; }
		immutable shift=bits*p;
		foreach(j;0..m){
			auto r=from+3*j;
			immutable at=3*cast(size_t)c[(cast(ulong)r[0]>>shift)&mask]++;
			to[at]=r[0]; to[at+1]=r[1]; to[at+2]=r[2];
		}
		auto t=from; from=to; to=t;
	}
	return from;
}
// What a sort is handed its rows by: the rows as they lie, or rows that are
// made up on the way, here those of a run with a column of residues
// multiplied by a constant. These are structs that the loops copy: what a
// loop reads from the frame of the function around it, it reads again for
// every row, as a store to a row might have changed it for all the compiler
// knows, and that was a third of the instructions of a sort.
struct QRows{
	enum made=false;
	long* src; size_t st;
	pragma(inline,true) long* row(size_t i,long* buf) const{ return cast(long*)src+i*st; }
}
struct QProducts{
	enum made=true;
	const(long)* base; size_t st, cs, ps; ulong f, fp, n;
	pragma(inline,true) long* row(size_t i,long* buf) const{
		auto from=base+i*st;
		qPut(buf,from,st);
		buf[cs]=cast(long)slqMulShoup(cast(ulong)from[cs],f,fp,n);
		if(ps!=size_t.max) buf[ps]=1;
		return buf;
	}
}
// The leading bits of a row: its key columns side by side. A value beyond
// what the sample showed counts, with all after it, as the most there is.
// One column is the common case.
struct QLead{
	bool single; size_t slot0; ulong most0, all;
	const(size_t)[] key; const(ulong)[] most; const(int)[] width; int total; size_t used;
	pragma(inline,true) ulong of(const(long)* r) const{
		if(single){ immutable v=cast(ulong)r[slot0]; return v>most0?all:v; }
		ulong x=0;
		int left=total;
		foreach(j;0..used){
			immutable v=cast(ulong)r[key[j]];
			if(v>most[j]) return left==64?ulong.max:((x+1)<<left)-1;
			left-=width[j];
			x=width[j]==64?v:(x<<width[j])|v;
		}
		return x;
	}
}
// Whether, the last time, every row of a measured gate met its partner. Then
// it is likely to be so again, as when a state has stopped growing under what
// is done to it, and the second run is put in order into the other block: if
// the outcome is 1, that block is the state as it is.
__gshared bool qPaired;
// States of this many rows or fewer are sorted without buckets.
// SLQ_BUCKET_ROWS sets it, for tests.
__gshared size_t qBucketRows=4096;
void qBucketInto(R)(R row,size_t n,long* dst,const(size_t)[] key,QGated* gate=null){
	import std.algorithm : sort;
	enum made=R.made;
	immutable st=qStride;
	if(n==0) return;
	qRoom(n);
	auto tmp=gate !is null&&gate.via !is null?gate.via:qOld;
	auto stage=gate !is null?gate.stage:null;
	immutable past=n>4096&&qPast(n);
	// One bucket, in order, from `from` to `to`.
	QPair[] small(const(long)* from,long* to,size_t m,bool known,int low,bool write=true){
		immutable ws=st;
		const ks=key;
		if(write){
			if(m==0) return null;
			if(m==1){ qPut(to,from,ws); return null; }
		}
		if(write&&ws==3&&known&&low<=24){
			auto rows=qSortRows3(cast(long*)from,m,low);
			if(past) foreach(i;0..m) qPutPast(to+3*i,rows+3*i,3);
			else to[0..3*m]=rows[0..3*m];
			return null;
		}
		if(qPairsA.length<m){ qPairsA.length=m+m/2+16; qPairsB.length=qPairsA.length; }
		auto a=qPairsA[0..m];
		if(ks.length==1){
			immutable s=ks[0];
			foreach(i;0..m) a[i]=QPair(cast(ulong)from[i*ws+s],i);
			if(m<=24){
				foreach(i;1..m){
					auto x=a[i];
					size_t j=i;
					for(;j>0&&a[j-1].k>x.k;j--) a[j]=a[j-1];
					a[j]=x;
				}
			}else if(known&&low<=24){
				// The bits that the bucket did not decide, a byte at a time.
				auto b=qPairsB[0..m];
				size_t[256] count;
				for(int shift=0;shift<low;shift+=8){
					count[]=0;
					foreach(ref x;a) count[(x.k>>shift)&255]++;
					size_t sum=0;
					foreach(ref c;count){ immutable t=c; c=sum; sum+=t; }
					foreach(ref x;a) b[count[(x.k>>shift)&255]++]=x;
					auto t=a; a=b; b=t;
				}
			}else a.sort!((x,y)=>x.k<y.k);
		}else{
			foreach(i;0..m) a[i]=QPair(0,i);
			a.sort!((x,y)=>qCmp(from+x.i*ws,from+y.i*ws,ks)<0);
		}
		if(!write) return a;
		if(past) foreach(i;0..m) qPutPast(to+i*ws,from+a[i].i*ws,ws);
		else foreach(i;0..m) qPut(to+i*ws,from+a[i].i*ws,ws);
		return null;
	}
	// A row to make rows up in: on the stack of its thread (see qQuick).
	pragma(inline,true) long* scratch(ref long[64] space){
		if(st<=64) return space.ptr;
		if(qRowBuf.length<st+16) qRowBuf.length=st+16;
		return qRowBuf.ptr+8;
	}
	if(n<=qBucketRows&&gate is null){
		qCount(2*n,2*n);
		long[64] space=void; auto buf=scratch(space);
		static if(made){
			foreach(i;0..n) qPut(tmp+i*st,row.row(i,buf),st);
			cast(void)small(tmp,dst,n,false,0);
		}else{
			cast(void)small(dst,tmp,n,false,0);
			dst[0..n*st]=tmp[0..n*st];
		}
		return;
	}
	// The widths of the leading key columns, from a sample of the rows.
	enum samples=1024;
	ulong[] most; int[] width;
	int total=0;
	foreach(s;key){
		ulong mx=0;
		long[64] space=void; auto buf=scratch(space);
		foreach(t;0..samples){ immutable v=cast(ulong)row.row(n>=samples?n/samples*t:n*t/samples,buf)[s]; if(v>mx) mx=v; }
		int w=1;
		while(w<64&&(mx>>w)) w++;
		if(total+w>64) break;
		most~=w==64?ulong.max:(1UL<<w)-1; width~=w; total+=w;
		if(total==64) break;
	}
	if(!width.length){ most~=ulong.max; width~=64; total=64; }
	immutable used=width.length;
	const lead=QLead(used==1,key[0],most[0],total==64?ulong.max:(1UL<<total)-1,key,most,width,total,used);
	int digits=1;
	while(digits<12&&(n>>(digits+9))) digits++;
	if(digits>total) digits=total;
	// The ranges of keys that probabilities are summed over: what the number
	// of rows makes the buckets, whatever the caches make of them below.
	immutable digits0=digits;
	// Dealt past the cache, the rows of a bucket are held back until they end
	// on a cache line, `group` rows at most, and written out together. What a
	// thread holds back for all buckets has to fit its share of the cache.
	if(!qThreads) qInit();
	version(QStreams) immutable dealt=qDealFrom&&n*st*8>=qDealFrom&&st<=64;
	else enum dealt=false;
	size_t group=8;
	for(size_t x=st;group>1&&(x&1)==0;x>>=1) group>>=1;
	if(dealt){
		qRowsPast+=n;
		while(digits>6&&(size_t(1)<<digits)*group*st*8>qChunk) digits--;
	}
	immutable buckets=size_t(1)<<digits, down=total-digits;
	immutable sub=digits0-digits, down0=down-sub;
	// Whether the sort of a bucket can go by the bits below: one column, all of it.
	immutable whole=key.length==1&&used==1;
	// Shares of the rows that count and deal by themselves: at least one per thread.
	size_t pieces=n/65536;
	immutable wanted=qPieces(n,qItemMax);
	if(pieces<wanted) pieces=wanted;
	if(pieces<1) pieces=1;
	if(pieces>256) pieces=256;
	// The counts are kept from sort to sort, and every piece clears its own.
	if(qCounts.length<pieces*buckets+2*buckets+1) qCounts=new size_t[pieces*buckets+2*buckets+1];
	auto counts=qCounts[0..pieces*buckets], start=qCounts[pieces*buckets..pieces*buckets+buckets+1];
	auto next=qCounts[pieces*buckets+buckets+1..pieces*buckets+2*buckets+1];
	qCount(3*n,stage !is null?3*n:2*n);
	immutable stagePast=stage !is null&&st<=64&&qPast(n);
	qShare(pieces,n,(a,b){
		long[64] space=void; auto buf=scratch(space);
		// Copies, which the loops keep in registers.
		const ld=lead; const mk=row;
		immutable ws=st, dn=down;
		auto stg=stage;
		foreach(pc;a..b){
			auto c=counts[pc*buckets..(pc+1)*buckets];
			c[]=0;
			immutable from=n/pieces*pc+(pc<n%pieces?pc:n%pieces), to=n/pieces*(pc+1)+(pc+1<n%pieces?pc+1:n%pieces);
			if(stg is null){
				foreach(i;from..to) c[ld.of(mk.row(i,buf))>>dn]++;
				continue;
			}
			// The rows are made here, once, and kept for the deal.
			QOut o=void;
			o.at=stg+from*ws; o.st=ws; o.held=0; o.past=stagePast;
			foreach(i;from..to){
				auto d=o.next();
				auto r=mk.row(i,d);
				if(r !is d) qPut(d,r,ws);
				c[ld.of(d)>>dn]++;
				o.put();
			}
			o.flush();
		}
	});
	// Where each piece puts its rows of each bucket: bucket after bucket,
	// piece after piece. Threads share the buckets, each walking its part of
	// the counts piece by piece, the way they lie; only the sums over the
	// buckets are left to one.
	qShare(buckets,n,(b0,b1){
		start[b0..b1]=0;
		foreach(pc;0..pieces){
			auto c=counts.ptr+pc*buckets;
			foreach(bk;b0..b1) start[bk]+=c[bk];
		}
	});
	size_t sum=0;
	foreach(bk;0..buckets){ immutable t=start[bk]; start[bk]=sum; next[bk]=sum; sum+=t; }
	start[buckets]=sum;
	qShare(buckets,n,(b0,b1){
		foreach(pc;0..pieces){
			auto c=counts.ptr+pc*buckets;
			foreach(bk;b0..b1){ immutable t=c[bk]; c[bk]=next[bk]; next[bk]+=t; }
		}
	});
	qShare(pieces,n,(a,b){
		long[64] space=void; auto buf=scratch(space);
		const ld=lead; const mk=row;
		immutable ws=st, dn=down, grp=group, bks=buckets;
		auto stg=stage, t=tmp;
		foreach(pc;a..b){
			auto c=counts[pc*bks..(pc+1)*bks];
			immutable from=n/pieces*pc+(pc<n%pieces?pc:n%pieces), to=n/pieces*(pc+1)+(pc+1<n%pieces?pc+1:n%pieces);
			if(!dealt){
				foreach(i;from..to){
					auto r=stg !is null?stg+i*ws:mk.row(i,buf);
					qPut(t+c[ld.of(r)>>dn]++*ws,r,ws);
				}
				continue;
			}
			if(qHeld.length<bks*grp*ws) qHeld=new long[bks*grp*ws];
			if(qHeldRows.length<bks) qHeldRows=new ubyte[bks];
			auto held=qHeld.ptr;
			auto fill=qHeldRows.ptr;
			fill[0..bks]=0;
			foreach(i;from..to){
				auto r=stg !is null?stg+i*ws:mk.row(i,buf);
				immutable bk=ld.of(r)>>dn;
				size_t f=fill[bk];
				qPut(held+(bk*grp+f)*ws,r,ws);
				f++;
				immutable pos=++c[bk];
				if((pos&(grp-1))==0){
					qStreamWords(t+(pos-f)*ws,held+bk*grp*ws,f*ws);
					f=0;
				}
				fill[bk]=cast(ubyte)f;
			}
			foreach(bk;0..bks) if(fill[bk]){
				immutable f=fill[bk];
				(t+(c[bk]-f)*ws)[0..f*ws]=(held+bk*grp*ws)[0..f*ws];
			}
		}
	});
	// A row beyond the sample makes the last bucket one that is compared in full.
	// Shares of the rows here too, not of the buckets: the buckets beyond the
	// largest key are empty (a quarter of them for a modulus of three quarters
	// of a power of two), and so would the shares of as many threads be.
	size_t firstFrom(size_t at){ // the first bucket that starts at this row or after it
		size_t lo=0, hi=buckets;
		while(lo<hi){
			immutable mid=(lo+hi)/2;
			if(start[mid]<at) lo=mid+1; else hi=mid;
		}
		return lo;
	}
	// A bucket, in order, against the rows of the first run that belong to it.
	// The bucket's rows are read in order through the sorted pairs, or, if
	// they are rows of three words, sorted as they are; then, if they are to
	// stay where they were dealt, a row that meets its partner only has its
	// amplitude changed.
	immutable one=key.length==1;
	void meet(size_t bk,ref size_t cursor){
		// Copies, which the loops keep in registers.
		immutable st=qStride, sub=sub, down0=down0, one=one;
		const lead=lead; const key=key;
		const(long)* from=tmp+start[bk]*st;
		auto to=dst+start[bk]*st;
		immutable m=start[bk+1]-start[bk];
		immutable known=whole&&bk+1<buckets;
		const(long)* sorted=null;
		QPair[] a;
		if(st==3&&known&&down<=24) sorted=qSortRows3(cast(long*)from,m,down);
		else{
			if(to is from){
				// Read through the pairs and written one after the other: not onto themselves.
				if(qRowsA.length<m*st) qRowsA.length=(m+m/2+16)*st;
				qRowsA[0..m*st]=from[0..m*st];
				from=qRowsA.ptr;
			}
			a=small(from,to,m,known,down,false);
		}
		immutable direct=sorted !is null, inPlace=sorted is to;
		pragma(inline,true) const(long)* rowAt(size_t j){ return direct?sorted+j*st:from+a[j].i*st; }
		auto r0=gate.r0;
		immutable n0=gate.n0, as=gate.as, slot=gate.slot, s=key[0];
		const em=QMatrix!4(gate.em);
		size_t i0=cursor, i=0, pairs=0, singles=0, alive0=0, alive1=0;
		gate.first[bk]=i0;
		QOut o=void;
		// Not past the cache when the rows go back to where they were just read.
		o.at=to; o.st=st; o.held=0; o.past=past&&st<=64&&to !is tmp+start[bk]*st;
		double s0=0, s1=0;
		// A row without partner: what the gate would make of it counts, the row stays.
		pragma(inline,true) void alone(const(long)* row,size_t side){
			auto z=em.of(side,*cast(const(Amp)*)(row+as));
			z=z*z;
			immutable w0=z.array[0]+z.array[1], w1=z.array[2]+z.array[3];
			s0+=w0; s1+=w1; singles++;
			alive0+=w0>1e-30; alive1+=w1>1e-30;
			if(!side) return;
			if(inPlace){ if(slot!=size_t.max) (cast(long*)row)[slot]=0; return; }
			auto d=o.next();
			qPut(d,row,st);
			if(slot!=size_t.max) d[slot]=0;
			o.put();
		}
		foreach(leaf;(bk<<sub)..((bk+1)<<sub)){
			// Where the rows of this range of keys end in each run: found by
			// steps that double, as the rows are in order.
			size_t e0=i0, e1=m;
			if(e0<n0&&(lead.of(r0+e0*st)>>down0)<=leaf){
				size_t step=1;
				while(e0+step<n0&&(lead.of(r0+(e0+step)*st)>>down0)<=leaf){ e0+=step; step*=2; }
				// The row at e0 is in the range, the one at e0+step, if there is one, is not.
				size_t hi=e0+step<n0?e0+step:n0;
				e0++;
				while(e0<hi){
					immutable mid=(e0+hi)/2;
					if((lead.of(r0+mid*st)>>down0)<=leaf) e0=mid+1; else hi=mid;
				}
			}
			if(sub){
				e1=i;
				if(e1<m&&(lead.of(rowAt(e1))>>down0)<=leaf){
					size_t step=1;
					while(e1+step<m&&(lead.of(rowAt(e1+step))>>down0)<=leaf){ e1+=step; step*=2; }
					size_t hi=e1+step<m?e1+step:m;
					e1++;
					while(e1<hi){
						immutable mid=(e1+hi)/2;
						if((lead.of(rowAt(mid))>>down0)<=leaf) e1=mid+1; else hi=mid;
					}
				}
			}
			s0=0; s1=0;
			while(i0<e0&&i<e1){
				auto x=r0+i0*st;
				auto y=rowAt(i);
				int c;
				if(one){ immutable kx=cast(ulong)x[s], ky=direct?cast(ulong)y[s]:a[i].k; c=kx<ky?-1:kx>ky?1:0; }
				else c=qCmp(x,y,key);
				if(c<0){ alone(x,0); i0++; continue; }
				if(c>0){ alone(y,1); i++; continue; }
				auto z=em.of(*cast(const(Amp)*)(x+as),*cast(const(Amp)*)(y+as));
				*cast(Amp*)(x+as)=qAmp!0(z);
				if(inPlace){
					auto d=cast(long*)y;
					if(slot!=size_t.max) d[slot]=0;
					*cast(Amp*)(d+as)=qAmp!1(z);
				}else{
					auto d=o.next();
					foreach(k;0..as) d[k]=y[k];
					if(slot!=size_t.max) d[slot]=0;
					*cast(Amp*)(d+as)=qAmp!1(z);
					o.put();
				}
				z=z*z;
				immutable w0=z.array[0]+z.array[1], w1=z.array[2]+z.array[3];
				s0+=w0; s1+=w1; pairs++;
				alive0+=w0>1e-30; alive1+=w1>1e-30;
				i++; i0++;
			}
			for(;i0<e0;i0++) alone(r0+i0*st,0);
			for(;i<e1;i++) alone(rowAt(i),1);
			gate.sums[2*leaf]=s0; gate.sums[2*leaf+1]=s1;
		}
		if(!inPlace) o.flush();
		cursor=i0;
		gate.counts[4*bk]=pairs; gate.counts[4*bk+1]=singles; gate.counts[4*bk+2]=alive0; gate.counts[4*bk+3]=alive1;
	}
	if(gate is null){
		qShare(n,n,(a,b){
			foreach(bk;firstFrom(a)..firstFrom(b)) cast(void)small(tmp+start[bk]*st,dst+start[bk]*st,start[bk+1]-start[bk],whole&&bk+1<buckets,down);
		});
		return;
	}
	gate.sums=new double[2*(buckets<<sub)];
	gate.sums[]=0;
	gate.counts=new size_t[4*buckets];
	gate.first=new size_t[buckets+1];
	gate.first[buckets]=gate.n0;
	qCount(gate.n0,gate.n0);
	qShare(n,n,(a,b){
		// The buckets past the last row of the second run may still have rows of the first.
		immutable from=firstFrom(a), to=b==n?buckets:firstFrom(b);
		if(from>=to) return;
		// Where the rows of the first run begin that belong to these buckets.
		size_t lo=0, hi=gate.n0;
		while(lo<hi){
			immutable mid=(lo+hi)/2;
			if((lead.of(gate.r0+mid*st)>>down)<from) lo=mid+1; else hi=mid;
		}
		foreach(bk;from..to) meet(bk,lo);
	});
	foreach(x;0..buckets<<sub){ gate.p0+=gate.sums[2*x]; gate.p1+=gate.sums[2*x+1]; }
	foreach(bk;0..buckets){
		gate.pairs+=gate.counts[4*bk]; gate.singles+=gate.counts[4*bk+1]; gate.alive0+=gate.counts[4*bk+2]; gate.alive1+=gate.counts[4*bk+3];
	}
	gate.start=start.dup;
}
void qBucketSort(size_t lo,size_t hi,const(size_t)[] key){
	immutable st=qStride;
	auto src=qBuf+lo*st;
	if(hi-lo>=2) qBucketInto(QRows(src,st),hi-lo,src,key);
}
// Puts the runs that are not in order in order. Within a run the column that
// tells the runs apart, or did, says nothing.
void qSortRuns(){
	if(!qDirty[0]&&!qDirty[1]) return;
	auto outer=qCurrent;
	qProfile("sorting rows");
	auto key=qKeySlots(qPart !is null?qPart:qFix);
	if(key.length){
		immutable st=qStride;
		if(qBuckets){
			foreach(r;0..2) if(qDirty[r]){
				// (Without the qubit that tells the runs apart, as in `key`.)
				size_t before=0;
				foreach(c;qKey[0..qDirty[r].from<qKey.length?qDirty[r].from:qKey.length]) if(c !is (qPart !is null?qPart:qFix)) before++;
				qSortWithin(r?qN0:0,r?qN:qN0,key,before);
			}
		}else{
			QStretch[] todo;
			if(qDirty[0]&&qN0>=2) todo~=QStretch(qBuf,qN0);
			if(qDirty[1]&&qN-qN0>=2) todo~=QStretch(qBuf+qN0*st,qN-qN0);
			if(todo.length){
				if(key.length==1) qQuick!true(todo,key);
				else qQuick!false(todo,key);
			}
		}
	}
	qDirty[]=QOrder.init;
	qProfile(outer);
}
// Puts rows lo to hi in order, of which those that agree on the first
// `before` columns of the key lie together already, in the order of these.
// Often nothing is left to do then, or little: a walk over the rows finds
// the blocks of rows that agree on those columns and sorts the short ones
// that are out of order, where they are. Long ones are sorted as a run is,
// unless they turn out to be in order.
void qSortWithin(size_t lo,size_t hi,const(size_t)[] key,size_t before){
	if(hi-lo<2) return;
	immutable st=qStride;
	auto base=qBuf;
	static struct Long{ size_t lo, hi; }
	Long[] todo;
	if(!before) todo=[Long(lo,hi)];
	else{
		auto first=key[0..before], rest=key[before..$];
		immutable pieces=(hi-lo+qBlock-1)/qBlock;
		auto found=new Long[][pieces];
		// Where the first block begins that does so at row p or after it.
		size_t from(size_t p){
			if(p<=lo) return lo;
			if(p>=hi) return hi;
			auto r=base+(p-1)*st;
			if(qCmp(r,r+st,first)!=0) return p;
			size_t a=p, step=1;
			while(a+step<hi&&qCmp(r,base+(a+step)*st,first)==0){ a+=step; step*=2; }
			size_t b=a+step<hi?a+step:hi;
			while(a+1<b){ immutable mid=(a+b)/2; if(qCmp(r,base+mid*st,first)==0) a=mid; else b=mid; }
			return b;
		}
		qCount(hi-lo,0);
		qShare(pieces,hi-lo,(x,y){
			const first=first; const rest=rest;
			size_t p=from(lo+x*qBlock);
			immutable end=from(lo+y*qBlock);
			while(p<end){
				auto r=base+p*st;
				size_t e=p+1;
				bool sorted=true;
				while(e<end&&e-p<=qBucketRows&&qCmp(r,base+e*st,first)==0){
					if(sorted&&qCmp(base+(e-1)*st,base+e*st,rest)>0) sorted=false;
					e++;
				}
				if(e-p>qBucketRows){ e=from(p+1); found[x]~=Long(p,e); }
				else if(!sorted) qSortShort(base+p*st,e-p,rest);
				p=e;
			}
		});
		foreach(f;found) todo~=f;
	}
	foreach(t;todo) if(!qInOrder(t.lo,t.hi,key)) qBucketSort(t.lo,t.hi,key);
}
// Whether rows are in order: looked at from many places at once, until one is found that is not.
bool qInOrder(size_t lo,size_t hi,const(size_t)[] key){
	import core.atomic : atomicStore, atomicLoad, MemoryOrder;
	immutable st=qStride, n=hi-lo-1;
	auto base=qBuf+lo*st;
	foreach(k;0..64){ immutable i=n/64*k; if(i<n&&qCmp(base+i*st,base+(i+1)*st,key)>0) return false; }
	shared bool all=true;
	qCount(n,0);
	qShare(n,n,(a,b){
		const key=key;
		if(key.length==1){
			immutable s=key[0];
			foreach(i;a..b){
				if(cast(ulong)base[i*st+s]>cast(ulong)base[(i+1)*st+s]){ atomicStore!(MemoryOrder.raw)(all,false); return; }
				if((i&4095)==0&&!atomicLoad!(MemoryOrder.raw)(all)) return;
			}
			return;
		}
		foreach(i;a..b){
			if(qCmp(base+i*st,base+(i+1)*st,key)>0){ atomicStore!(MemoryOrder.raw)(all,false); return; }
			if((i&4095)==0&&!atomicLoad!(MemoryOrder.raw)(all)) return;
		}
	});
	return atomicLoad(all);
}
// Sorts a few rows where they are.
long[] qShortRows; // per thread
void qSortShort(long* v,size_t m,const(size_t)[] key){
	import std.algorithm : sort;
	immutable st=qStride;
	if(m==2){ // (out of order, or it would not have come here)
		foreach(k;0..st){ immutable t=v[k]; v[k]=v[st+k]; v[st+k]=t; }
		return;
	}
	if(qPairsA.length<m){ qPairsA.length=m+m/2+16; qPairsB.length=qPairsA.length; }
	if(qShortRows.length<m*st) qShortRows.length=(m+m/2+16)*st;
	auto rows=qShortRows.ptr;
	rows[0..m*st]=v[0..m*st];
	auto a=qPairsA[0..m];
	if(key.length==1){
		immutable s=key[0];
		ulong all=ulong.max, any=0;
		foreach(i;0..m){ immutable x=cast(ulong)rows[i*st+s]; a[i]=QPair(x,i); all&=x; any|=x; }
		int low=0;
		while(low<64&&(any&~all)>>low) low++; // the bits in which they differ
		if(m<=24||low>24&&m<=64){
			foreach(i;1..m){
				auto x=a[i];
				size_t j=i;
				for(;j>0&&a[j-1].k>x.k;j--) a[j]=a[j-1];
				a[j]=x;
			}
		}else if(low<=24){
			auto b=qPairsB[0..m];
			size_t[256] count;
			for(int shift=0;shift<low;shift+=8){
				count[]=0;
				foreach(ref x;a) count[(x.k>>shift)&255]++;
				size_t sum=0;
				foreach(ref c;count){ immutable t=c; c=sum; sum+=t; }
				foreach(ref x;a) b[count[(x.k>>shift)&255]++]=x;
				auto t=a; a=b; b=t;
			}
		}else a.sort!((x,y)=>x.k<y.k);
	}else{
		foreach(i;0..m) a[i]=QPair(0,i);
		a.sort!((x,y)=>qCmp(rows+x.i*st,rows+y.i*st,key)<0);
	}
	foreach(i;0..m) qPut(v+i*st,rows+a[i].i*st,st);
}
// Both runs in order, and the rows dealt out by their qubit again if a
// statement changed it.
void qSettle(){
	qReal();
	qVerify("before the runs are put in order",false);
	qSortRuns();
	if(qFix !is null) qDeal(qFix,qKeySlots(qFix));
	qVerify("the runs in order",false);
}
// Two runs that are in order, cut at the same places of the order into pieces
// of about qBlock rows together: piece k is the rows b0[k]..b0[k+1] of the
// first run and b1[k]..b1[k+1] of the second, and rows with the same key are
// in the same piece. The pieces do not depend on the number of threads.
struct Plan{ size_t[] b0, b1; @property size_t pieces(){ return b0.length-1; } }
// (`cmp`: how a row of the first run compares with one of the second.)
Plan qPlan(alias cmp=qCmp)(const(long)* r0,size_t n0,const(long)* r1,size_t n1,const(size_t)[] key){
	immutable st=qStride, n=n0+n1, pieces=n?(n+qBlock-1)/qBlock:1;
	Plan p;
	p.b0=new size_t[pieces+1]; p.b1=new size_t[pieces+1];
	p.b0[pieces]=n0; p.b1[pieces]=n1;
	// Where the first t rows of both runs together end in each of them.
	void cut(size_t k){
		immutable t=k*qBlock;
		size_t lo=t>n1?t-n1:0, hi=t<n0?t:n0;
		for(;;){
			immutable i0=(lo+hi)/2, i1=t-i0;
			if(i0>0&&i1<n1){
				immutable c=cmp(r0+(i0-1)*st,r1+i1*st,key);
				if(c==0){ p.b0[k]=i0-1; p.b1[k]=i1; return; } // a pair: it goes to the next piece whole
				if(c>0){ hi=i0-1; continue; }
			}
			if(i1>0&&i0<n0){
				immutable c=cmp(r0+i0*st,r1+(i1-1)*st,key);
				if(c==0){ p.b0[k]=i0; p.b1[k]=i1-1; return; }
				if(c<0){ lo=i0+1; continue; }
			}
			p.b0[k]=i0; p.b1[k]=i1;
			return;
		}
	}
	qShare(pieces,n,(a,b){ foreach(k;a..b) if(k) cut(k); });
	return p;
}
// Walks two pieces in order: `one(side,row)` for a row that has no row with
// the same key on the other side, `both(row0,row1)` for two that have.
pragma(inline,true) void qJoin(alias one,alias both,alias cmp=qCmp)(const(long)* a,size_t na,const(long)* b,size_t nb,size_t st,const(size_t)[] key){
	size_t i=0, j=0;
	while(i<na&&j<nb){
		immutable c=cmp(a+i*st,b+j*st,key);
		if(c==0){ both(a+i*st,b+j*st); i++; j++; }
		else if(c<0){ one(0,a+i*st); i++; }
		else{ one(1,b+j*st); j++; }
	}
	for(;i<na;i++) one(0,a+i*st);
	for(;j<nb;j++) one(1,b+j*st);
}
// Rewrites the state by a walk over its two runs together. `piece(k,w,o0,o1)`
// handles piece k of the plan: with w false it only says how many rows it
// will give each of the two new runs, in *o0 and *o1; with w true it writes
// them, at o0 and o1. Both times it must do the same.
void qRewrite(ref Plan p,scope void delegate(size_t,bool,long**,long**) piece){
	immutable st=qStride, pieces=p.pieces, n=qN;
	auto at0=new size_t[pieces+1], at1=new size_t[pieces+1];
	qCount(n,0);
	qShare(pieces,n,(a,b){
		foreach(k;a..b){
			size_t c0=0, c1=0;
			auto x0=cast(long*)c0, x1=cast(long*)c1; // counted in rows, as addresses of nothing
			piece(k,false,&x0,&x1);
			at0[k+1]=cast(size_t)x0/(st*8); at1[k+1]=cast(size_t)x1/(st*8);
		}
	});
	foreach(k;0..pieces){ at0[k+1]+=at0[k]; at1[k+1]+=at1[k]; }
	immutable n0=at0[pieces], n1=at1[pieces];
	qRoom(n0+n1);
	auto dst=qOld;
	qCount(n,n0+n1);
	qShare(pieces,n,(a,b){
		foreach(k;a..b){
			auto x0=dst+at0[k]*st, x1=dst+(n0+at1[k])*st;
			piece(k,true,&x0,&x1);
		}
	});
	qFlip(n0,n1);
}
// Merges the two runs, which are in the order of `key`, and deals the rows
// out by the 0/1 column c: the runs are then the rows where it is 0 and those
// where it is 1. What was owed to the amplitudes is paid on the way.
void qDeal(Col c,const(size_t)[] key){
	qDealBy(c.slot,0,key);
	qPart=c; qFix=null;
}
// (By a bit of the word at a place in the rows.)
void qDealBy(size_t slot,uint shift,const(size_t)[] key){
	auto outer=qCurrent;
	qProfile("dealing rows out by a qubit");
	immutable st=qStride, as=qSlots, n0=qN0, n1=qN-qN0;
	immutable Amp[2] f=qScale;
	immutable bool[2] plain=[qUnit(f[0]),qUnit(f[1])];
	auto r0=qBuf, r1=qBuf+n0*st;
	auto p=qPlan(r0,n0,r1,n1,key);
	immutable past=false; // two runs are written at once: not past the cache
	qRewrite(p,(k,w,o0,o1){
		auto x0=*o0, x1=*o1;
		void put(const(long)* row,int side){
			immutable one=(row[slot]>>shift&1)!=0;
			if(w){
				auto x=one?x1:x0;
				if(plain[side]) qCopyRow(x,row,st,past);
				else{
					immutable a=qTimes(*cast(const(Amp)*)(row+as),f[side]);
					qWrite(x,row,st,as,size_t.max,0,a.re,a.im,past);
				}
			}
			if(one) x1+=st; else x0+=st;
		}
		qJoin!((side,row){ put(row,side); },(a,b){ put(a,0); put(b,1); })(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
		*o0=x0; *o1=x1;
	});
	qScale=[Amp(1,0),Amp(1,0)];
	qProfile(outer);
}
// Makes the runs the rows where the 0/1 column c is 0 and those where it is 1.
void qSplitBy(Col c){
	qSettle();
	if(qPart is c) return;
	// The runs are about to mix: the qubit that they stood for gets a place.
	if(qPlaceless(qPart)&&qPart.isLive) qStore(qPart);
	qDeal(c,qKeySlots(null));
}
// SLQ_CHECK=1, for work on this runtime: wherever rows have been rearranged,
// the state is held against what is claimed of it. A run that is not marked
// as out of order is in order and has no two rows alike, and the column that
// tells the runs apart is 0 in the first and 1 in the second.
__gshared bool qChecking, qTracing;
// (`whole`: between two statements, where the rows are told apart by what holds something, in whatever order they are.)
void qVerify(string where,bool strict=true,bool whole=false){
	if(!qChecking) return;
	immutable st=qStride, n=qN, n0=qN0;
	if(qTracing){
		// (SLQ_CHECK=2: and what the state is at each of these places.)
		fprintf(stderr,"slq2d: %.*s: %llu rows, %llu in the first run, key",cast(int)where.length,where.ptr,cast(ulong)n,cast(ulong)n0);
		foreach(c;qKey) fprintf(stderr," %lld%s",cast(long)c.slot,c is qPart?"(runs)".ptr:c is qFix?"(dealt by)".ptr:"".ptr);
		if(qPart !is null&&!qPart.isLive) fprintf(stderr," runs by a column that is not live");
		fprintf(stderr,", out of order %d %d%s%s%s\n",qDirty[0]?cast(int)qDirty[0].from+1:0,qDirty[1]?cast(int)qDirty[1].from+1:0,qGhost?", second run not written".ptr:"".ptr,qPhantom?", phantom".ptr:"".ptr,qForks.length?", apart".ptr:"".ptr);
	}
	if(qGhost||qLazy.on||qBuf is null) return;
	import core.stdc.stdlib : abort;
	void fail(string what,size_t row){
		fprintf(stderr,"slq2d: SLQ_CHECK: %.*s: %.*s at row %llu of %llu (first run: %llu)\n",cast(int)where.length,where.ptr,cast(int)what.length,what.ptr,cast(ulong)row,cast(ulong)n,cast(ulong)n0);
		foreach(i;0..n<64?n:64){
			fprintf(stderr,"  %s%3llu:",i==n0?"-- ".ptr:"   ".ptr,cast(ulong)i);
			foreach(k;0..qSlots) fprintf(stderr," %lld",qBuf[i*st+k]);
			fprintf(stderr,"  (%g,%g)\n",qA[i].re,qA[i].im);
		}
		fprintf(stderr,"  key:");
		foreach(c;qKey) fprintf(stderr," %lld%s",cast(long)c.slot,c is qPart?"(runs)".ptr:c is qFix?"(dealt by)".ptr:"".ptr);
		fprintf(stderr,"  out of order: %d %d\n",qDirty[0]?cast(int)qDirty[0].from+1:0,qDirty[1]?cast(int)qDirty[1].from+1:0);
		abort();
	}
	foreach(c;qKey) if(c.slot==size_t.max&&c !is qPart) fail("a live column without a place",0);
	foreach(s,c;qOwner) if(c !is null&&c.slot!=s) fail("a column that is not where it is said to be",s);
	if(qPart !is null&&qPart.slot!=size_t.max) foreach(i;0..n) if((qBuf[i*st+qPart.slot]!=0)!=(i>=n0)) fail("the column that tells the runs apart does not",i);
	size_t[] key;
	foreach(c;qKey) if(c !is qPart&&c !is qFix) key~=c.slot;
	foreach(r;0..2) if(qDirty[r]&&qDirty[r].from){
		// What is said to be left of the order.
		size_t[] first;
		foreach(c;qKey[0..qDirty[r].from]) if(c !is qPart&&c !is qFix) first~=c.slot;
		foreach(i;(r?n0:0)..(r?n:n0)) if(i+1<(r?n:n0)&&qCmp(qBuf+i*st,qBuf+(i+1)*st,first)>0) fail("a run is not in the order of the columns that were not changed",i);
	}
	foreach(r;0..2) if(!qDirty[r]){
		immutable lo=r?n0:0, hi=r?n:n0;
		foreach(i;lo..hi) if(i+1<hi){
			immutable x=qCmp(qBuf+i*st,qBuf+(i+1)*st,key);
			if(x>0) fail("a run that is said to be in order is not",i);
			if(x==0&&strict&&!qPhantom) fail("two rows of a run are alike",i);
		}
	}else if(whole&&!qPhantom){
		import std.algorithm : sort;
		immutable lo=r?n0:0, hi=r?n:n0;
		if(hi-lo>size_t(1)<<16) continue;
		auto order=new size_t[hi-lo];
		foreach(i,ref o;order) o=lo+i;
		size_t[] all;
		foreach(c;qKey) if(c.slot!=size_t.max) all~=c.slot;
		order.sort!((i,j)=>qCmp(qBuf+i*st,qBuf+j*st,all)<0);
		foreach(k;1..order.length) if(qCmp(qBuf+order[k-1]*st,qBuf+order[k]*st,all)==0) fail("two rows of a run that is in no order are alike",order[k]);
	}
}
// At the end of a program, what holds something is what it returns.
R qKept(R)(R r){
	if(!qChecking) return r;
	import core.stdc.stdlib : abort;
	if(qForks.length||qWaits){
		fprintf(stderr,"slq2d: SLQ_CHECK: the end of the program: the state is still apart\n");
		abort();
	}
	foreach(c;qKey){
		bool found=false;
		qEach(r,(Col x){ if(x is c) found=true; });
		if(found) continue;
		fprintf(stderr,"slq2d: SLQ_CHECK: the end of the program: the column at %lld of %llu holds something that is not part of the result\n",cast(long)c.slot,cast(ulong)qSlots);
		abort();
	}
	qVerify("the end of the program",true,true);
	return r;
}
// ---- States apart ----
// A block under a quantum condition that does more than change variables
// where they are runs as the simulator runs it: on a state of its own, the
// rows where the condition holds, while the other rows wait as another
// state; the other block then runs on those; and the two are one state
// again. So no statement inside sees a row that it is not for, a variable
// can end in one block while the other still has it, and a function that is
// called need not know that there is a condition.
//
// A state that waits is its rows and what the columns were in them: which
// had a place, and which held a variable. After the blocks the two states
// are the two runs of one, told apart by the condition; a condition that is
// not a variable but a column made for it counts as one meanwhile.
//
// As in the simulator, a block whose condition holds in no row runs all the
// same, for whatever else it does: on a row that is there for nothing else
// and that goes when the block is over. What a statement would fail for on
// such a row is no failure.
struct QTab{
	long* buf; size_t bytes;
	size_t slots, stride, n, n0;
	Col[] owner, key;
	Col part, fix, same; long sameValue;
	QOrder[2] dirty;
	bool loose;
	bool phantom, poisoned;
}
struct QFork{
	QTab other;             // the state that waits
	Col cond;
	bool one;               // what that is where the condition holds
	bool made;              // the condition was made a live column for this
	bool swapped;           // the state that waits is the one of the rows where the condition holds
	bool phantom, poisoned; // what the state was before it was taken apart
}
__gshared QFork[] qForks;
__gshared bool qPhantom;  // the rows are there for nothing but that a block can run
__gshared bool qPoisoned; // and a statement has failed on them: what they hold says nothing
// In a program that prints its state: such a block runs on a copy of all rows
// of the state that was taken apart, and those that a statement fails on go.
__gshared bool qWhole;
// Blocks for rows are kept when a state no longer needs them: the next does.
struct QSpare{ long* p; size_t bytes; }
__gshared QSpare[] qSpare;
void qTake(ref long* p,ref size_t have,size_t bytes){
	p=null; have=0;
	if(qSpare.length){
		// The smallest that is large enough, else the largest, which then grows.
		size_t best=0;
		foreach(i,b;qSpare){
			immutable x=qSpare[best].bytes;
			if(x>=bytes?(b.bytes>=bytes&&b.bytes<x):b.bytes>x) best=i;
		}
		p=qSpare[best].p; have=qSpare[best].bytes;
		qSpare[best]=qSpare[$-1]; qSpare=qSpare[0..$-1]; qSpare.assumeSafeAppend();
	}
	qGrow(p,have,bytes);
}
void qGive(long* p,size_t bytes){ if(p !is null) qSpare~=QSpare(p,bytes); }
// The state leaves: its columns have no place and hold nothing until a state comes.
QTab qStow(){
	qPlain();
	QTab t;
	t.buf=qBuf; t.bytes=qBytes; t.slots=qSlots; t.stride=qStride; t.n=qN; t.n0=qN0;
	t.owner=qOwner; t.key=qKey; t.part=qPart; t.fix=qFix; t.same=qConst; t.sameValue=qConstValue; t.dirty=qDirty; t.loose=qLoose;
	t.phantom=qPhantom; t.poisoned=qPoisoned;
	foreach(c;qOwner) if(c !is null) c.slot=size_t.max;
	foreach(c;qKey) c.isLive=false;
	qBuf=null; qBytes=0; qOwner=null; qKey=null; qPart=null; qFix=null; qConst=null;
	qSlots=0; qStride=2; qN=0; qN0=0; qDirty[]=QOrder.init; qLoose=false;
	return t;
}
void qInstall(ref QTab t){
	qBuf=t.buf; qBytes=t.bytes; qSlots=t.slots; qStride=t.stride; qN=t.n; qN0=t.n0;
	qOwner=t.owner; qKey=t.key; qPart=t.part; qFix=t.fix; qConst=t.same; qConstValue=t.sameValue; qDirty=t.dirty; qLoose=t.loose;
	qPhantom=t.phantom; qPoisoned=t.poisoned;
	foreach(s,c;qOwner) if(c !is null) c.slot=s;
	foreach(c;qKey) c.isLive=true;
	qScale=[Amp(1,0),Amp(1,0)]; qGhost=false; qLazy.on=false; qPaired=false; qFullLost();
}
// The rows where the 0/1 column c is 1, or 0, are the state from here on;
// the others wait. Each keeps its rows in the runs and the order that they had.
void qFork(Col c,int where){
	auto outer=qCurrent;
	qProfile("states apart");
	qPlain();
	qFullLost();
	QFork f;
	f.cond=c; f.one=where!=0; f.phantom=qPhantom; f.poisoned=qPoisoned;
	if(!c.isLive){ qSetLive(c,true); f.made=true; }
	if(c is qPart&&qN0&&qN0<qN&&!(qWhole&&qPhantom)){
		// The two runs are the two states. The one that waits keeps its
		// place, or the state does, if it is the first run; the second is
		// copied out.
		immutable st=qStride, n0=qN0, n1=qN-n0;
		auto src=qBuf+n0*st;
		long* nb;
		size_t nbytes;
		qTake(nb,nbytes,n1*st*8);
		qCount(n1,n1);
		qChunks(n1,(lo,hi){ foreach(i;lo..hi) qPut(nb+i*st,src+i*st,st); });
		QTab e;
		e.slots=qSlots; e.stride=st;
		e.owner=qOwner.dup; e.key=qKey.dup; e.part=qPart; e.fix=qFix; e.same=qConst; e.sameValue=qConstValue; e.dirty=qDirty; e.loose=qLoose;
		e.phantom=qPhantom; e.poisoned=qPoisoned;
		if(f.one){ e.buf=qBuf; e.bytes=qBytes; e.n=e.n0=n0; qBuf=nb; qBytes=nbytes; qN=n1; qN0=0; }
		else{ e.buf=nb; e.bytes=nbytes; e.n=n1; e.n0=0; qN=qN0=n0; }
		f.other=e;
		qForks~=f;
		qVerify("a state apart",true,true);
		qProfile(outer);
		return;
	}
	immutable n=qN, n0=qN0, st=qStride, blocks=(n+qBlock-1)/qBlock, one=f.one;
	auto m=qRead(c);
	// Per block of rows: those for the first and the second run of the one state, and of the other.
	auto at=new size_t[4*(blocks+1)];
	qCount(n,0);
	qBlocks(n,(b,lo,hi){
		size_t[4] k;
		foreach(i;lo..hi) k[((m[i]!=0)==one?0:2)+(i>=n0)]++;
		at[4*(b+1)..4*(b+2)]=k[];
	});
	foreach(b;0..blocks) foreach(j;0..4) at[4*(b+1)+j]+=at[4*b+j];
	immutable t0=at[4*blocks], t1=at[4*blocks+1], e0=at[4*blocks+2], e1=at[4*blocks+3];
	long* tb, eb;
	size_t tbytes, ebytes;
	if(qWhole&&n&&(qPhantom||!(t0+t1)||!(e0+e1))){
		// The one that has no row gets a copy of them all, and of rows that stand for nothing both do.
		qTake(eb,ebytes,n*st*8);
		import core.stdc.string : memcpy;
		memcpy(eb,qBuf,n*st*8);
		QTab e;
		e.buf=eb; e.bytes=ebytes; e.slots=qSlots; e.stride=st; e.n=n; e.n0=n0;
		e.owner=qOwner.dup; e.key=qKey.dup; e.part=qPart; e.fix=qFix; e.same=qConst; e.sameValue=qConstValue; e.dirty=qDirty; e.loose=qLoose;
		e.phantom=qPhantom||!(e0+e1); e.poisoned=qPoisoned;
		qPhantom=qPhantom||!(t0+t1);
		f.other=e;
		qForks~=f;
		qProfile(outer);
		return;
	}
	qTake(tb,tbytes,(t0+t1?t0+t1:1)*st*8);
	qTake(eb,ebytes,(e0+e1?e0+e1:1)*st*8);
	auto src=qBuf;
	qCount(n,n);
	qBlocks(n,(b,lo,hi){
		long*[4] x=[tb+at[4*b]*st,tb+(t0+at[4*b+1])*st,eb+at[4*b+2]*st,eb+(e0+at[4*b+3])*st];
		foreach(i;lo..hi){
			immutable j=((m[i]!=0)==one?0:2)+(i>=n0);
			qPut(x[j],src+i*st,st);
			x[j]+=st;
		}
	});
	QTab e;
	e.buf=eb; e.bytes=ebytes; e.slots=qSlots; e.stride=st; e.n=e0+e1; e.n0=e0;
	e.owner=qOwner.dup; e.key=qKey.dup; e.part=qPart; e.fix=qFix; e.same=qConst; e.sameValue=qConstValue; e.dirty=qDirty; e.loose=qLoose;
	e.phantom=qPhantom; e.poisoned=qPoisoned;
	size_t tn=t0+t1, tn0=t0;
	bool phantom=qPhantom;
	// A state without a row gets one that stands for nothing.
	if(n&&!e.n){ qPut(eb,src,st); e.n=1; e.n0=n0?1:0; e.phantom=true; }
	if(n&&!tn){ qPut(tb,src,st); tn=1; tn0=n0?1:0; phantom=true; }
	qGive(qBuf,qBytes);
	qBuf=tb; qBytes=tbytes; qN=tn; qN0=tn0; qPhantom=phantom;
	f.other=e;
	qForks~=f;
	qVerify("a state apart",true,true);
	qProfile(outer);
}
// The state that waited is the state now, and the other waits.
void qOther(){
	auto outer=qCurrent;
	qProfile("states apart");
	auto t=qStow();
	auto e=qForks[$-1].other;
	qForks[$-1].other=t; qForks[$-1].swapped=true;
	qInstall(e);
	qVerify("the other state",true,true);
	qProfile(outer);
}
// The rows as one run in order: the second run if `second`, else the first,
// with c, which is the same in all of them, as what tells the runs apart.
void qOneRun(Col c,bool second){
	qSettle();
	if(qPart !is c){
		if(qPlaceless(qPart)&&qPart.isLive) qStore(qPart);
		if(qN0!=0&&qN0!=qN) qDeal(c,qKeySlots(null));
		else{ qPlain(); qPart=c; }
	}else qPlain();
	qN0=second?0:qN;
}
// What a variable is held in after the block of the rows where the condition
// holds, and after the other: if those are two columns, the values of the
// second move into the first when the states are joined.
__gshared Col[] qPairs;
void qPair(Col to,Col from){
	if(to is from||to is null||from is null) return;
	from.into=to;
	qPairs~=from;
}
// The two states are one again. True if what stays is the state of the other
// rows alone: then the columns that it has its variables in are the ones.
bool qUnfork(){
	auto outer=qCurrent;
	qProfile("states joined");
	scope(exit){ foreach(x;qPairs) x.into=null; qPairs.length=0; qPairs.assumeSafeAppend(); qPairsDiffer=false; }
	auto f=qForks[$-1];
	qForks=qForks[0..$-1]; qForks.assumeSafeAppend();
	auto a=qStow();
	auto t=f.swapped?f.other:a, e=f.swapped?a:f.other;
	auto c=f.cond;
	if(f.phantom||t.phantom||e.phantom){
		// What ran on rows that stood for nothing is not kept; of two such
		// states the first stays, as in the simulator.
		immutable second=t.phantom&&!e.phantom;
		if(second){ qGive(t.buf,t.bytes); qInstall(e); }
		else{ qGive(e.buf,e.bytes); qInstall(t); }
		// (Both can be: a `forget` that projects can leave nothing of either.)
		qPhantom=f.phantom||t.phantom&&e.phantom;
		qPoisoned=qPhantom&&(f.poisoned||t.poisoned||e.poisoned);
		if(f.made&&c.isLive) qSetLive(c,false);
		qVerify("the state that stays",true,true);
		qProfile(outer);
		return second;
	}
	if(qPairsDiffer) slqFail("encountered quantum-dependent tuple length");
	// Each as one run in order; then the layout of the one is that of both.
	qInstall(e); qVerify("the one state before joining",true,true); qOneRun(c,!f.one); qVerify("the one state as a run"); e=qStow();
	qInstall(t); qVerify("the other state before joining",true,true); qOneRun(c,f.one); qVerify("the other state as a run");
	static Col there(Col x){ return x.into !is null?x.into:x; }
	foreach(x;e.key) if(!there(x).isLive) qSetLive(there(x),true);
	immutable st=qStride, as=qSlots, est=e.stride, eas=e.slots, nt=qN, ne=e.n;
	// From where in a row of the other state each place of a row gets its value.
	auto from=new size_t[as];
	from[]=size_t.max;
	foreach(es,x;e.owner) if(x !is null&&x !is c&&there(x).slot!=size_t.max){
		bool live=false;
		foreach(y;e.key) if(y is x){ live=true; break; }
		if(live) from[there(x).slot]=es;
	}
	// Its rows are in order if its live columns count in the same order.
	bool ordered=true;
	{
		size_t i=0, j=0;
		for(;;){
			while(i<qKey.length&&qKey[i] is c) i++;
			while(j<e.key.length&&e.key[j] is c) j++;
			if(i==qKey.length||j==e.key.length){ ordered=i==qKey.length&&j==e.key.length; break; }
			if(qKey[i] !is there(e.key[j])){ ordered=false; break; }
			i++; j++;
		}
	}
	auto eb=e.buf, tb=qBuf;
	// Where the condition's column is 0 is the first run: that of the rows that waited, unless the condition is that it is 0.
	immutable first=f.one, before=first?ne:nt;
	// If both are laid out in the same way, the rows of the second run go behind those of the first, where they are.
	bool same=est==st&&eas==as;
	if(same) foreach(k,x;qOwner) if(x !is null&&from[k]!=k&&!(x is c&&k<e.owner.length&&e.owner[k] is c)) same=false;
	if(same){
		auto buf=first?eb:tb, tail=first?tb:eb;
		size_t bytes=first?e.bytes:qBytes, tailBytes=first?qBytes:e.bytes;
		immutable behind=first?nt:ne;
		qGrow(buf,bytes,(ne+nt)*st*8);
		qCount(behind,behind);
		qChunks(behind,(lo,hi){ foreach(i;lo..hi) qPut(buf+(before+i)*st,tail+i*st,st); });
		qGive(tail,tailBytes);
		qBuf=buf; qBytes=bytes;
	}else{
		long* nb;
		size_t nbytes;
		qTake(nb,nbytes,(ne+nt?ne+nt:1)*st*8);
		qCount(ne+nt,ne+nt);
		auto eto=nb+(first?0:nt)*st, tto=nb+(first?ne:0)*st;
		qChunks(ne,(lo,hi){
			foreach(i;lo..hi){
				auto s=eb+i*est, d=eto+i*st;
				foreach(k;0..as) d[k]=from[k]==size_t.max?0:s[from[k]];
				d[as]=s[eas]; d[as+1]=s[eas+1];
			}
		});
		qChunks(nt,(lo,hi){ foreach(i;lo..hi) qPut(tto+i*st,tb+i*st,st); });
		// (What was made up for the rows that waited is 0, the condition's column too.)
		if(!f.one&&c.slot!=size_t.max){ immutable slot=c.slot; qCount(0,ne); qChunks(ne,(lo,hi){ foreach(i;lo..hi) eto[i*st+slot]=1; }); }
		qGive(tb,qBytes); qGive(eb,e.bytes);
		qBuf=nb; qBytes=nbytes;
	}
	qN=ne+nt; qN0=before;
	qPart=c; qFix=null; qConst=null; qDirty=[QOrder.init,QOrder.init]; if(!ordered) qDirty[first?0:1]=qLost;
	qLoose=qLoose||e.loose;
	qPhantom=false; qPoisoned=false;
	qVerify("states joined");
	if(f.made) qSetLive(c,false);
	qVerify("states joined, without the column of the condition",true,true);
	qProfile(outer);
	return false;
}
// Rows that have returned from a function that goes on with others (a
// `return` under a quantum condition inside a loop): they wait with what they
// returned. The state was apart for the condition; it no longer is, as the
// other rows go on for as long as they like.
struct QWait(R){ R ret; QTab tab; }
__gshared size_t qWaits; // how many wait
void qSetAside(R)(ref QWait!R[] waiting,R ret){
	// What they returned can be the column of a variable that the others still
	// have (`return d;` in the block, and `d` after it): here it gets
	// another name.
	qPlain();
	T other(T)(T x){
		static if(is(T==Col)){
			if(x is null) return null;
			auto c=qNew();
			c.slot=x.slot; c.isLive=x.isLive; c.bit=x.bit; c.n=x.n;
			foreach(ref o;qOwner) if(o is x) o=c;
			foreach(ref k;qKey) if(k is x) k=c;
			if(qPart is x) qPart=c;
			if(qFix is x) qFix=c;
			if(qConst is x) qConst=c;
			x.slot=size_t.max; x.isLive=false;
			return c;
		}else static if(is(T==QS)||is(T==QU)) return T(other(x.c));
		else static if(is(T==E[],E)){
			auto r=qArray!E(x.length);
			foreach(k,y;x) r[k]=other(y);
			return r;
		}else static if(is(T==P*,P)){
			if(x is null) return null;
			auto r=new P;
			*r=other(*x);
			return r;
		}else static if(is(typeof(T.qTuple))){
			T r;
			foreach(k,y;x.tupleof) r.tupleof[k]=other(y);
			return r;
		}else return x;
	}
	ret=other(ret);
	auto f=qForks[$-1];
	qForks=qForks[0..$-1]; qForks.assumeSafeAppend();
	auto c=f.cond;
	if(f.made&&c.isLive) qSetLive(c,false);
	waiting~=QWait!R(ret,qStow());
	qWaits++;
	qInstall(f.other);
	if(f.made&&c.isLive) qSetLive(c,false);
	qVerify("the rows that go on",true,true);
}
// They come back when the others have returned: a column that is 1 in the
// rows that waited and 0 in the others stands for the condition. (Whether
// the state that they were taken from was there for nothing says nothing: a
// condition around that one can have had all of its rows in the other block.)
void qRejoinAll(R)(ref QWait!R[] waiting,ref R ret){
	while(waiting.length){
		auto w=waiting[$-1];
		waiting=waiting[0..$-1]; waiting.assumeSafeAppend();
		qWaits--;
		auto m=qNew();
		qFill(m,0,null); m.live=true;
		auto a=qStow();
		qInstall(w.tab);
		qFill(m,1,null); m.live=true;
		QFork f;
		f.other=a; f.cond=m; f.one=true; f.made=true;
		qForks~=f;
		static if(!is(R==int)) qPairAll(w.ret,ret);
		if(!qUnfork()) ret=w.ret;
		qRelease(m);
	}
}
void qRejoinAll(ref QWait!int[] waiting){ int none; qRejoinAll(waiting,none); }
// ---- Variables of more than one column ----
// A quantum array or tuple is held the way its values are laid out, with a
// column where a value has a word: an array of columns for an array of
// qubits, a struct of them for a tuple (the `QT…` types, which the program
// declares), arrays of those, and so on. An integer of a width that is
// computed is a column that says how to read its sign. What cannot be in a
// superposition (an unbounded integer, a fraction, a function) is kept once,
// as it is, where it belongs in the layout.
//
// A statement per row reads such a variable into a value of its own, row by
// row (qGather), and writes it back the same way (qScatter). The columns of a
// variable that a statement defines are made after the statement has been
// tried on a copy of the first row, which shows how the value is laid out
// (qProbe, qShaped): how long an array is, or what the classical components
// are, is the same in every row.
struct QS{ Col c; }
struct QU{ Col c; }
void qGather(V,R)(ref V v,R q,size_t i){
	static if(is(R==Col)){
		if(q is null) return;
		static if(is(V==Mod)){ v.n=q.n; v.v=slqWideOf(q.v[i]); }
		else v=q.v[i];
	}else static if(is(R==QS)||is(R==QU)){ if(q.c !is null) v=slqWideOf(q.c.v[i]); }
	else static if(is(R==E[],E)){
		if(v.length!=q.length) v=new typeof(v[0])[q.length];
		foreach(k,ref x;v) qGather(x,q[k],i);
	}else static if(is(R==P*,P)&&!is(V==R)){
		// (What one of several functions holds, where they can hold one another: each row has its own.)
		v=null;
		if(q !is null){ v=new typeof(*V.init); qGather(*v,*q,i); }
	}else static if(is(typeof(R.qTuple))){
		foreach(k,ref x;v.tupleof) qGather(x,q.tupleof[k],i);
	}else v=q;
}
void qScatter(V,R)(R q,ref V v,size_t i){
	static if(is(R==Col)){
		static if(is(V==Mod)) q.v[i]=slqModRaw(q,v);
		else q.v[i]=v;
	}else static if(is(R==QS)) q.c.v[i]=slqWideRaw(v,true);
	else static if(is(R==QU)) q.c.v[i]=slqWideRaw(v,false);
	else static if(is(R==E[],E)){
		if(v.length!=q.length) slqFail("encountered quantum-dependent tuple length");
		foreach(k,ref x;v) qScatter(q[k],x,i);
	}else static if(is(R==P*,P)){
		static if(!is(V==R)) if(q !is null) qScatter(*q,*v,i);
	}else static if(is(typeof(R.qTuple))){
		static if(is(typeof(R.qSum))) if(v.tag!=q.tag) slqFail("encountered quantum-dependent type");
		foreach(k,ref x;v.tupleof){
			static if(is(typeof(R.qSum))) if(k&&k!=v.tag+1) continue;
			qScatter(q.tupleof[k],x,i);
		}
	}
}
// What holds values laid out like v: the columns of q where q is laid out
// that way, columns of its own elsewhere, and the classical parts of v.
R qShaped(V,R)(R q,ref V v){
	static if(is(R==Col)){
		auto c=q is null?qNew():q;
		static if(is(V==Mod)) c.n=v.n;
		return c;
	}else static if(is(R==QS)||is(R==QU)) return q.c is null?R(qNew()):q;
	else static if(is(R==E[],E)){
		auto r=qArray!E(v.length);
		foreach(k,ref x;v) r[k]=qShaped(k<q.length?q[k]:E.init,x);
		return r;
	}else static if(is(R==P*,P)&&!is(V==R)){
		if(v is null) return null;
		auto r=new P;
		*r=qShaped(q is null?P.init:*q,*v);
		return r;
	}else static if(is(typeof(R.qTuple))){
		R r;
		foreach(k,ref x;v.tupleof){
			static if(is(typeof(R.qSum))) if(k&&k!=v.tag+1) continue; // (a value of one of several types has columns for that one)
			r.tupleof[k]=qShaped(q.tupleof[k],x);
		}
		return r;
	}else return v;
}
void qEach(R)(R q,scope void delegate(Col) dg){
	static if(is(R==Col)){ if(q !is null) dg(q); }
	else static if(is(R==QS)||is(R==QU)){ if(q.c !is null) dg(q.c); }
	else static if(is(R==E[],E)){ foreach(x;q) qEach(x,dg); }
	else static if(is(R==P*,P)){ if(q !is null) qEach(*q,dg); }
	else static if(is(typeof(R.qTuple))){ foreach(x;q.tupleof) qEach(x,dg); }
}
// What is classical in what holds a variable: its value, which is the same in every row.
T qFirst(T,R)(R q){ T v; if(qN) qGather(v,q,0); return v; }
void qNeedAll(R)(R q,Col mask){ qEach(q,(Col c){ qNeed(c,mask); }); }
void qLiveAll(R)(R q){ qEach(q,(Col c){ c.live=true; }); }
// The variable ends: its columns go.
void qDrop(R)(ref R q){
	qEach(q,(Col c){ qRelease(c); });
	q=R.init;
}
R qTake(R)(ref R q){ auto r=q; q=R.init; return r; }
// An array of what holds the components of a variable is null as long as
// nothing holds the variable, also if the variable is an empty array.
E[] qArray(E)(size_t n){ return n?new E[n]:(new E[1])[0..0]; }
bool qUnset(R)(R q){
	static if(is(R==Col)) return q is null;
	else static if(is(R==QS)||is(R==QU)) return q.c is null;
	else static if(is(R==E[],E)) return q.ptr is null;
	else static if(is(R==P*,P)) return q is null;
	else static if(is(typeof(R.qSum))) return q.tag<0;
	else static if(is(typeof(R.qTuple))){
		foreach(x;q.tupleof) if(!qUnset(x)) return false;
		return true;
	}else return true;
}
// What holds a classical value as a quantum one: columns with the value in every row.
R qOf(R,V)(V v){
	static if(is(R==Col)){
		auto c=qNew();
		static if(is(V==Mod)){ c.n=v.n; qFill(c,slqModRaw(c,v),null); }
		else qFill(c,v,null);
		c.live=true;
		return c;
	}else static if(is(R==QS)||is(R==QU)){
		auto c=qNew();
		qFill(c,slqWideRaw(v,is(R==QS)),null);
		c.live=true;
		return R(c);
	}else static if(is(R==E[],E)){
		auto r=qArray!E(v.length);
		foreach(k,x;v) r[k]=qOf!(E,typeof(x))(x);
		return r;
	}else static if(is(R==P*,P)&&!is(V==R)){
		if(v is null) return null;
		auto r=new P;
		*r=qOf!(P,typeof(*V.init))(*v);
		return r;
	}else static if(is(typeof(R.qTuple))){
		R r;
		foreach(k,x;v.tupleof){
			static if(is(typeof(R.qSum))) if(k&&k!=v.tag+1) continue;
			r.tupleof[k]=qOf!(typeof(r.tupleof[k]),typeof(x))(x);
		}
		return r;
	}else return v;
}
// The variable is held in `next` from here on; what it was held in before
// and is not part of that goes.
void qRebind(R)(ref R var,R next){
	qEach(next,(Col c){ c.mark=true; });
	qEach(var,(Col c){ if(!c.mark) qRelease(c); });
	qEach(next,(Col c){ c.mark=false; });
	var=next;
}
// The layout again, with the same columns: what a block of a quantum
// condition starts from is not what the other block makes of it.
R qSnap(R)(R q){
	static if(is(R==E[],E)){
		if(q.ptr is null) return null;
		auto r=qArray!E(q.length);
		foreach(k,x;q) r[k]=qSnap(x);
		return r;
	}else static if(is(R==P*,P)){
		if(q is null) return null;
		auto r=new P;
		*r=qSnap(*q);
		return r;
	}else static if(is(typeof(R.qTuple))){
		R r;
		foreach(k,x;q.tupleof) r.tupleof[k]=qSnap(x);
		return r;
	}else return q;
}
// Column by column, what a variable is held in after the one block of a
// quantum condition and after the other (see qPair).
__gshared bool qPairsDiffer;
void qPairAll(R)(R to,R from){
	static if(is(R==Col)) qPair(to,from);
	else static if(is(R==QS)||is(R==QU)) qPair(to.c,from.c);
	else static if(is(R==E[],E)){
		if(to.length!=from.length){ qPairsDiffer=true; return; }
		foreach(k,x;to) qPairAll(x,from[k]);
	}else static if(is(R==P*,P)){
		if(to is null&&from is null) return;
		if(to is null||from is null){ qPairsDiffer=true; return; }
		qPairAll(*to,*from);
	}else static if(is(typeof(R.qTuple))){
		static if(is(typeof(R.qSum))) if(to.tag!=from.tag){ qPairsDiffer=true; return; }
		foreach(k,x;to.tupleof) qPairAll(x,from.tupleof[k]);
	}
}
// A copy in columns of its own.
R qDupAll(R)(R q){
	Col[] from, to;
	T copy(T)(T x){
		static if(is(T==Col)){
			if(x is null) return null;
			auto d=qNew();
			d.n=x.n; d.bit=x.bit;
			from~=x; to~=d;
			return d;
		}else static if(is(T==QS)||is(T==QU)) return T(copy(x.c));
		else static if(is(T==E[],E)){
			auto r=qArray!E(x.length);
			foreach(k,y;x) r[k]=copy(y);
			return r;
		}else static if(is(T==P*,P)){
			if(x is null) return null;
			auto r=new P;
			*r=copy(*x);
			return r;
		}else static if(is(typeof(T.qTuple))){
			T r;
			foreach(k,y;x.tupleof) r.tupleof[k]=copy(y);
			return r;
		}else return x;
	}
	auto r=copy(q);
	qReal();
	foreach(d;to) qNeed(d,null);
	qWrites=false;
	immutable n=qN, k=to.length;
	auto src=new Read[k];
	auto dst=new View[k];
	foreach(j;0..k){ src[j]=qRead(from[j]); dst[j]=to[j].v; }
	qCount(n,n);
	qChunks(n,(lo,hi){ foreach(i;lo..hi) foreach(j;0..k) dst[j][i]=src[j][i]; });
	foreach(d;to) d.live=true;
	return r;
}
// The values row by row: what a program ends with, or what is measured.
V[] qRowValues(V,R)(R q){
	qReal();
	auto r=new V[qN];
	immutable saved=qRunBit;
	scope(exit) qRunBit=saved;
	V v;
	foreach(i;0..qN){
		qRunBit=i>=qN0;
		qGather(v,q,i);
		r[i]=slqDup(v);
	}
	return r;
}
// A statement per row is tried on a copy of the first row, beyond the last:
// what it would write to the columns of variables that it defines, it keeps
// instead (the statement asks qProbing), and whatever else it writes goes to
// the copy, which is no row.
__gshared bool qProbing;
void qProbe(scope void delegate(size_t,size_t) rows,Col mask=null){
	qReal();
	if(!qN) return;
	// (Under a quantum condition: the first of its rows; if it has none, nothing is tried.)
	size_t src=0;
	if(mask !is null){
		auto m=qRead(mask);
		while(src<qN&&!m[src]) src++;
		if(src==qN) return;
	}
	qGrow(qBuf,qBytes,(qN+1)*qStride*8);
	qPut(qBuf+qN*qStride,qBuf+src*qStride,qStride);
	immutable saved=qRunBit;
	qRunBit=src>=qN0;
	qProbing=true;
	scope(exit){ qProbing=false; qRunBit=saved; }
	if(qPhantom){
		try rows(qN,qN+1);
		catch(SlqError e){ if(e.classical) throw e; qPoisoned=true; }
	}else rows(qN,qN+1);
}
// ---- Statements per row ----
// The rows of a mask start here: at the second run if the mask is the column
// that tells the runs apart, else at the first row.
pragma(inline,true) size_t qFrom(Col mask){ return mask !is null&&mask is qPart?qN0:0; }
// A per-row statement: `rows` handles the rows of a piece.
void qRows(scope void delegate(size_t,size_t) rows,Col mask){
	if(qPhantom){
		// Rows that stand for nothing: what fails on them is no failure.
		// (In a function of its own: with LDC 1.42 a `try` around a call of
		// the function that it is in does not catch what that call throws.)
		// A failure of something classical is one: the simulator meets it
		// once, whatever the rows.
		if(qWhole){ qRowsLeft(rows,mask); return; }
		try qRowsOf(rows,mask);
		catch(SlqError e){
			qProfile(null);
			if(e.classical) throw e;
			qPoisoned=true;
		}
		return;
	}
	qRowsOf(rows,mask);
}
// The same where the program prints its state: what the statement fails on is not in it any more.
void qRowsLeft(scope void delegate(size_t,size_t) rows,Col mask){
	qReal();
	qWrites=false;
	immutable n=qN;
	auto gone=new bool[n];
	size_t left=0;
	foreach(i;0..n){
		qRunBit=i>=qN0;
		try rows(i,i+1);
		catch(SlqError e){ if(e.classical) throw e; gone[i]=true; }
		if(!gone[i]) left++;
	}
	if(left==n) return;
	if(!left){ qPoisoned=true; return; } // (none is left: see `qDumpEnd`)
	qLeave(gone);
}
void qRowsOf(scope void delegate(size_t,size_t) rows,Col mask){
	qProfile("statements per row");
	qReal();
	qGatesHere=0;
	immutable lo=qFrom(mask), n=qN-lo;
	qCount(n,qWrites?n:0);
	qWrites=false;
	immutable n0=qN0;
	qShare(n,n,(a,b){
		// Run by run, for a dealing qubit without a place.
		immutable x=lo+a, y=lo+b;
		if(x<n0&&y>n0){ qRunBit=0; rows(x,n0); qRunBit=1; rows(n0,y); }
		else{ qRunBit=x>=n0; rows(x,y); }
	},qChunk);
	qProfile(null);
}
// The same for several statements, one after the other over rows that a cache
// holds together, and then over the next ones.
enum qMost=512; // so many rows
void qRowsByStretch(scope void delegate(size_t,size_t) rows,Col mask){
	qRowsSure((size_t a,size_t b){
		for(size_t x=a;x<b;x+=qMost) rows(x,x+qMost<b?x+qMost:b);
	},mask);
}
// A statement that cannot fail in any row.
void qRowsSure(scope void delegate(size_t,size_t) rows,Col mask){
	if(qOwed&&mask is null) qPay(rows);
	else qRows(rows,mask);
}
// A stretch of a column, and of the amplitudes, as an array, and back.
void qTake(V)(long* to,V from,size_t lo,size_t n){ foreach(i;0..n) to[i]=from[lo+i]; }
void qGiveBack(V)(const(long)* from,V to,size_t lo,size_t n){ foreach(i;0..n) to[lo+i]=from[i]; }
void qTakeAmps(double* re,double* im,size_t lo,size_t n){ auto a=qAmpsNow(); foreach(i;0..n){ immutable x=a[lo+i]; re[i]=x.re; im[i]=x.im; } }
void qGiveAmps(const(double)* re,const(double)* im,size_t lo,size_t n){ auto a=qAmpsNow(); foreach(i;0..n) a[lo+i]=Amp(re[i],im[i]); }
// Gives the rows of a mask the same value in a column.
void qFill(Col c,long v,Col mask){
	qNeed(c,mask);
	qWrites=false;
	immutable lo=qFrom(mask), n=qN-lo;
	auto col=c.v;
	qCount(mask is null?0:n,n);
	if(mask is null){ qShare(n,n,(a,b){ foreach(i;lo+a..lo+b) col[i]=v; }); return; }
	auto m=qRead(mask);
	qShare(n,n,(a,b){ foreach(i;lo+a..lo+b) if(m[i]) col[i]=v; });
}
// The column that a function gave back is the column of a variable from here on.
// (Where a column is given away, its name has another one, for what is released at the end.)
Col qGive(ref Col c){ auto r=c; c=qNew(); return r; }
// Whether a column is part of what holds a value.
bool qHolds(R)(R q,Col c){ bool found=false; qEach(q,(Col d){ if(d is c) found=true; }); return found; }
void qAdopt(ref Col var,Col r,bool own){
	if(var is r) return;
	if(own) qRelease(var);
	var=r;
}
// The values of a column, row by row: what a program ends with.
T[] qValues(T)(Col c,bool signed){
	qReal();
	auto r=new T[qN];
	auto v=qRead(c);
	foreach(i;0..qN){
		static if(is(T==Mod)){ r[i].n=c.n; r[i].v=slqWideOf(v[i]); }
		else static if(is(T==Z)) r[i]=slqWideOf(v[i]);
		else r[i]=v[i];
	}
	return r;
}
void qCopyCol(Col dst,Col src){
	qNeed(dst,null);
	qWrites=false;
	auto d=dst.v;
	auto s=qRead(src);
	qCount(qN,qN);
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) d[i]=s[i]; });
}
// The rows of a quantum condition. A qubit is its own mask unless a mask
// around it restricts the rows further; any other condition is written into
// a column that starts out empty.
Col qMaskOf(Col storage,Col bit,Col outer){
	if(outer is null) return bit;
	qNeed(storage,null);
	qWrites=false;
	auto d=storage.v;
	auto o=qRead(outer), b=qRead(bit);
	qCount(qN,qN);
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) d[i]=o[i]!=0&&b[i]!=0; });
	return storage;
}
Col qClear(Col storage){
	qNeed(storage,null);
	qWrites=false;
	auto d=storage.v;
	qCount(0,qN);
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) d[i]=0; });
	return storage;
}
// Matrices are [m00, m01, m10, m11] as (re, im) pairs: a value s gets
// m[s][0] times the amplitude of 0 plus m[s][1] times the amplitude of 1.
immutable double[8] qH=[0.70710678118654752440,0, 0.70710678118654752440,0, 0.70710678118654752440,0, -0.70710678118654752440,0];
immutable double[8] qY=[0,0, 0,-1, 0,1, 0,0];
immutable double[8] qZ=[1,0, 0,0, 0,0, -1,0];
double[8] qRotX(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,0, 0,-s, 0,-s, c,0]; }
double[8] qRotY(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,0, -s,0, s,0, c,0]; }
double[8] qRotZ(double phi){ immutable c=cos(0.5*phi), s=sin(0.5*phi); return [c,-s, 0,0, 0,0, c,s]; }
pragma(inline,true) Amp qEntry(const double[8] m,size_t to,size_t from){ return Amp(m[2*(2*to+from)],m[2*(2*to+from)+1]); }
void qPhase(double phi,Col mask){
	qProfile("phase");
	immutable c=cos(phi), s=sin(phi);
	if(mask is null||mask is qPart){
		// On all rows, or on those of the second run: a factor.
		if(mask is null) qScale[0]=qTimes(qScale[0],Amp(c,s));
		qScale[1]=qTimes(qScale[1],Amp(c,s));
		qProfile(null);
		return;
	}
	qReal();
	immutable n=qN;
	auto m=qRead(mask);
	qCount(n,n);
	qShare(n,n,(a,b){
		foreach(i;a..b){
			if(!m[i]) continue;
			auto p=&qA[i];
			immutable re=p.re*c-p.im*s, im=p.re*s+p.im*c;
			p.re=re; p.im=im;
		}
	});
	qProfile(null);
}
// The factor for a phase under a condition that the rows compute. It is
// computed before they do; should that fail, it is said after them, as one of
// them may fail, too.
__gshared SlqError qTurnFailed;
Amp qTurn(lazy double phi){
	try{ immutable x=phi; return Amp(cos(x),sin(x)); }
	catch(SlqError e){ if(qTurnFailed is null) qTurnFailed=e; return Amp(1,0); }
}
void qTurned(){ if(qTurnFailed !is null){ auto e=qTurnFailed; qTurnFailed=null; throw e; } }
struct QAmpsNow{ long* p; size_t st; pragma(inline,true) ref Amp opIndex(size_t i){ return *cast(Amp*)(p+i*st); } }
QAmpsNow qAmpsNow(){ return QAmpsNow(qBuf+qSlots,qStride); }
pragma(inline,true) void qTurnRow(ref Amp a,Amp f){ a=qTimes(a,f); }
pragma(inline,true) void qTurnParts(ref double re,ref double im,Amp f){ immutable x=re*f.re-im*f.im; im=re*f.im+im*f.re; re=x; }
// (Without a branch: several rows go through these loops at a time.)
pragma(inline,true) void qTurnPartsIf(bool c,ref double re,ref double im,Amp f){
	immutable x=re*f.re-im*f.im, y=re*f.im+im*f.re;
	re=c?x:re; im=c?y:im;
}
pragma(inline,true) void qTurnRowIf(bool c,ref Amp a,Amp f){
	immutable t=qTimes(a,f);
	a.re=c?t.re:a.re; a.im=c?t.im:a.im;
}
// Multiplies a column of residues by a classical unit, on the rows of `mask`.
void qMulConst(Col c,Mod k,Col mask){
	if(!k.n.small){
		qNeed(c,mask);
		qChunks(qN,(lo,hi){ foreach(i;lo..hi) if(mask is null||mask.v[i]) c.v[i]=slqModRaw(c,slqMul(slqModAt(c,i),k)); });
		return;
	}
	qProfile("multiplication of residues");
	immutable n=cast(ulong)k.n.val, f=cast(ulong)k.v.val, fp=slqShoup(f,n);
	if(qGhost&&mask !is null&&mask is qPart&&c !is qPart&&c.slot!=size_t.max){
		// The second run is not written yet: the product is owed to it.
		if(!qLazy.on){
			qLazy=QLazy(true,c,f,fp,n);
			if(c is qConst) qConst=null;
			qProfile(null);
			return;
		}
		if(qLazy.c is c&&qLazy.n==n){
			qLazy.f=slqMulShoup(qLazy.f,f,fp,n);
			qLazy.fp=slqShoup(qLazy.f,n);
			qProfile(null);
			return;
		}
	}
	qNeed(c,mask);
	qWrites=false;
	immutable lo=qFrom(mask), rows=qN-lo;
	immutable masked=mask !is null;
	auto col=c.v;
	auto m=masked?qRead(mask):Read.init;
	qCount(rows,rows);
	qShare(rows,rows,(a,b){
		foreach(i;lo+a..lo+b){
			if(masked&&!m[i]) continue;
			col[i]=cast(long)slqMulShoup(cast(ulong)col[i],f,fp,n);
		}
	});
	qProfile(null);
}
// ---- Rows that go ----
// Drops rows whose amplitude is at most 1e-15 in magnitude, like the simulator.
void qCompact(){
	qReal();
	immutable n=qN, n0=qN0, st=qStride, blocks=(n+qBlock-1)/qBlock;
	immutable double[2] w=[qNorm(qScale[0]),qNorm(qScale[1])];
	auto at0=new size_t[blocks+1], at1=new size_t[blocks+1];
	qCount(n,0);
	qBlocks(n,(b,lo,hi){
		size_t x=0, y=0;
		foreach(i;lo..hi) if(qProb(i)*w[i>=n0?1:0]>1e-30){ if(i<n0) x++; else y++; }
		at0[b+1]=x; at1[b+1]=y;
	});
	foreach(b;0..blocks){ at0[b+1]+=at0[b]; at1[b+1]+=at1[b]; }
	immutable k0=at0[blocks], k1=at1[blocks];
	if(k0+k1==n) return;
	qRoom(k0+k1);
	auto src=qBuf, dst=qOld;
	qCount(n,k0+k1);
	qBlocks(n,(b,lo,hi){
		auto x0=dst+at0[b]*st, x1=dst+(k0+at1[b])*st;
		foreach(i;lo..hi) if(qProb(i)*w[i>=n0?1:0]>1e-30){
			if(i<n0){ qPut(x0,src+i*st,st); x0+=st; }
			else{ qPut(x1,src+i*st,st); x1+=st; }
		}
	});
	qFlip(k0,k1);
}
// `--project-forget`: `forget(x=v)` keeps the rows where that is so, and the
// norm that is missing at the end is the probability of an error. As in the
// simulator, a state of which nothing would be left goes on as it was, for
// nothing but that the program can go on, and counts for nothing where it is
// joined with another.
__gshared bool qProjecting;
void qProject(const(bool)[] gone){
	if(!qPhantom) qLeave(gone);
}
void qLeave(const(bool)[] gone){
	immutable n=qN, n0=qN0, st=qStride;
	size_t k0=0, k1=0;
	foreach(i;0..n) if(!gone[i]){ if(i<n0) k0++; else k1++; }
	if(k0+k1==n) return;
	if(k0+k1==0){ qPhantom=true; return; }
	qRoom(k0+k1);
	auto src=qBuf, x0=qOld, x1=qOld+k0*st;
	foreach(i;0..n) if(!gone[i]){
		if(i<n0){ qPut(x0,src+i*st,st); x0+=st; }
		else{ qPut(x1,src+i*st,st); x1+=st; }
	}
	qFlip(k0,k1);
}
// Of rows that nothing tells apart any more, the one with the largest amplitude stays.
void qKeepLargest(){
	import std.algorithm : sort;
	qPlain();
	auto key=qKeySlots(null);
	immutable n=qN, st=qStride;
	auto base=qBuf;
	auto order=new size_t[n];
	foreach(i,ref o;order) o=i;
	order.sort!((a,b)=>qCmp(base+a*st,base+b*st,key)<0);
	auto gone=new bool[n];
	size_t best=order[0];
	foreach(i;order[1..$]){
		if(qCmp(base+best*st,base+i*st,key)!=0){ best=i; continue; }
		if(qProb(i)>qProb(best)){ gone[best]=true; best=i; }else gone[i]=true;
	}
	qProject(gone);
}
void qNormalise(){
	qPlain();
	double total=0;
	foreach(i;0..qN) total+=qProb(i);
	immutable f=1/sqrt(total);
	foreach(i;0..qN){ qA[i].re*=f; qA[i].im*=f; }
}
// What is missing of the norm, after the result.
void qPrintError(){
	import core.stdc.stdio : printf;
	qPlain();
	double total=0;
	foreach(i;0..qN) total+=qProb(i);
	if(total>1e-15) printf("Pr[error] = %f\n",cast(double)(1.0L-total));
}
// Measures a value that each row has: picks a row by probability and keeps
// the rows with the same value, in their order and in their runs. Three
// passes: the probabilities, what the outcome leaves, and the rows that stay.
// Making the norm one again is a factor.
T qMeasureBy(T,alias at)(){
	import std.random : uniform01;
	qGatesHere=0;
	immutable n=qN, n0=qN0, st=qStride, blocks=(n+qBlock-1)/qBlock;
	immutable double[2] w=[qNorm(qScale[0]),qNorm(qScale[1])];
	auto sums=new double[blocks];
	qCount(n,0);
	qBlocks(n,(b,lo,hi){ double s=0; foreach(i;lo..hi) s+=qProb(i)*w[i>=n0?1:0]; sums[b]=s; });
	double total=0;
	foreach(s;sums) total+=s;
	// Where a random number in [0, total) falls among the rows.
	double x=uniform01()*total;
	size_t b=0;
	while(b+1<blocks&&x>=sums[b]){ x-=sums[b]; b++; }
	size_t pick=b*qBlock;
	immutable end=(b+1)*qBlock<n?(b+1)*qBlock:n;
	foreach(i;b*qBlock..end){
		immutable p=qProb(i)*w[i>=n0?1:0];
		if(p>0){ pick=i; if(x<p) break; }
		x-=p;
	}
	T value=cast(T)at(pick);
	auto at0=new size_t[blocks+1], at1=new size_t[blocks+1];
	qCount(n,0);
	qBlocks(n,(bk,lo,hi){
		double s=0;
		size_t c0=0, c1=0;
		foreach(i;lo..hi) if(at(i)==value){ s+=qProb(i)*w[i>=n0?1:0]; if(i<n0) c0++; else c1++; }
		sums[bk]=s; at0[bk+1]=c0; at1[bk+1]=c1;
	});
	double kept=0;
	foreach(s;sums) kept+=s;
	foreach(bk;0..blocks){ at0[bk+1]+=at0[bk]; at1[bk+1]+=at1[bk]; }
	immutable k0=at0[blocks], k1=at1[blocks];
	if(k0+k1<n){
		qRoom(k0+k1);
		auto src=qBuf, dst=qOld;
		qCount(n,k0+k1);
		qBlocks(n,(bk,lo,hi){
			auto x0=dst+at0[bk]*st, x1=dst+(k0+at1[bk])*st;
			foreach(i;lo..hi) if(at(i)==value){
				if(i<n0){ qPut(x0,src+i*st,st); x0+=st; }
				else{ qPut(x1,src+i*st,st); x1+=st; }
			}
		});
		qFlip(k0,k1);
	}
	immutable scale=sqrt(total/kept);
	foreach(ref f;qScale){ f.re*=scale; f.im*=scale; }
	return value;
}
T qMeasure(T)(const(T)[] vals){
	qProfile("measurement");
	scope(exit) qProfile(null);
	qReal();
	return qMeasureBy!(T,i=>vals[i])();
}
// The same for a column, which then has that value in every row. (`on`: it goes on holding something.)
long qMeasureCol(Col c,bool on=false){
	qProfile("measurement");
	scope(exit) qProfile(null);
	if(c is qPart){
		immutable r=qMeasurePart();
		if(on) qOutcome(c,r);
		return r;
	}
	qReal();
	auto v=c.v;
	immutable r=qMeasureBy!(long,i=>v[i])();
	qConst=c; qConstValue=r;
	return r;
}
// The column that told the runs apart need not have a place, and says 0 in the rows that stand for a second run which was
// never written: if it goes on, it is given what was measured.
void qOutcome(Col c,long r){
	if(c.slot!=size_t.max&&c is qConst&&qConstValue==r) return;
	if(c.slot==size_t.max) qPlace(c);
	auto v=c.v;
	qCount(0,qN);
	qChunks(qN,(lo,hi){ foreach(i;lo..hi) v[i]=r; });
	qConst=c; qConstValue=r;
}
// And for the qubit that the rows are dealt out by, as in qblaze: one pass
// for the probabilities of the two runs, and the run of the outcome is the
// state. The second run moves to the front if it is the one.
long qMeasurePart(){
	import std.random : uniform01;
	if(qLazy.on) qReal();
	auto c=qPart;
	immutable n0=qN0, n1=qN-qN0, st=qStride;
	double[2] w=[qNorm(qScale[0]),qNorm(qScale[1])];
	if(!qGhost){
		qCount(qN,0);
		w[0]*=qSum(n0,i=>qProb(i));
		w[1]*=qSum(n1,i=>qProb(n0+i));
	}
	immutable o=uniform01()*(w[0]+w[1])<w[0]?0:1;
	immutable f=sqrt((w[0]+w[1])/w[o]);
	immutable ghost=qGhost, dirty=qDirty[o], factor=qScale[o];
	if(o&&!ghost){
		// Through the other block: pieces moved in place could run into each other.
		qRoom(n1);
		auto src=qBuf+n0*st, dst=qOld;
		qCount(n1,n1);
		qShare(n1,n1,(lo,hi){ dst[lo*st..hi*st]=src[lo*st..hi*st]; });
		qFlip(n1,0);
	}
	// Under a second run that was never written, the rows of the first stand for it.
	immutable long stored=o&&!ghost?1:0;
	qN0=qN=o&&!ghost?n1:n0;
	qGhost=false;
	qDirty=[dirty,QOrder.init];
	qScale=[Amp(factor.re*f,factor.im*f),Amp(1,0)];
	qPart=null; qConst=c; qConstValue=stored;
	return o;
}
// ---- Gates ----
// A one-qubit gate on a 0/1 column, on the rows of `mask`. The rows are dealt
// out by that column; then the two runs are walked together, and rows that
// agree on everything else meet: such a pair becomes the two rows that the
// matrix makes of it, and a row without partner becomes the row for each of
// the two values. A row whose amplitude comes out as nothing is not written.
void qGate(Col c,long tm,const double[8] m,Col mask){
	if(tm!=1) slqFail("gate on one bit of a wider value");
	c.bit=true;
	if(mask is null&&qOwe(c,1,m)) return;
	immutable diag=m[2]==0&&m[3]==0&&m[4]==0&&m[5]==0, anti=m[0]==0&&m[1]==0&&m[6]==0&&m[7]==0;
	if(diag||anti){
		qProfile("gates without pairing");
		if(diag&&mask is null&&c is qPart){
			// A factor for each of the two runs.
			qScale[0]=qTimes(qScale[0],qEntry(m,0,0));
			qScale[1]=qTimes(qScale[1],qEntry(m,1,1));
			qProfile(null);
			return;
		}
		qReal();
		if(anti){
			// Every row of the mask gets the other value: if these are all
			// the rows, each run keeps its order.
			qFullLost();
			if(qPlaceless(c)) qStore(c);
			if(mask is null&&c is qPart) qPart=null;
			else if(c.isLive) qTouch(c,mask);
			if(c is qConst) qConst=null;
		}
		immutable lo=qFrom(mask), n=qN-lo;
		immutable masked=mask !is null;
		auto col=c.v;
		auto was=qRead(c), mk=masked?qRead(mask):Read.init;
		qCount(n,n);
		qShare(n,n,(a,b){
			foreach(i;lo+a..lo+b){
				if(masked&&!mk[i]) continue;
				immutable s=(was[i]&1)!=0?1:0, t=diag?s:1-s, k=2*(2*t+s);
				auto p=&qA[i];
				immutable re=p.re*m[k]-p.im*m[k+1], im=p.re*m[k+1]+p.im*m[k];
				p.re=re; p.im=im;
				if(anti) col[i]^=1;
			}
		});
		// Only a matrix that makes nothing of a value can make a row go.
		immutable k0=anti?4:0, k1=anti?2:6;
		if(!(m[k0]*m[k0]+m[k0+1]*m[k0+1]>1e-30)||!(m[k1]*m[k1]+m[k1+1]*m[k1+1]>1e-30)) qCompact();
		qProfile(null);
		return;
	}
	qProfile("gate");
	if(c !is qPart&&c !is qFix){ qGateInRun(c,0,1,m,mask,true); qProfile(null); return; }
	qSplitBy(c);
	if(mask !is null) qPlain();
	// What is owed to the amplitudes of each run goes into the matrix.
	double[8] em;
	foreach(t;0..2) foreach(side;0..2){
		immutable x=qTimes(qEntry(m,t,side),qScale[side]);
		em[2*(2*t+side)]=x.re; em[2*(2*t+side)+1]=x.im;
	}
	qScale=[Amp(1,0),Amp(1,0)];
	immutable st=qStride, slot=c.slot, as=qSlots, n0=qN0, n1=qN-qN0;
	immutable ms=mask is null?size_t.max:mask.slot;
	auto key=qKeySlots(c);
	auto r0=qBuf, r1=qBuf+n0*st;
	auto p=qPlan(r0,n0,r1,n1,key);
	immutable past=false; // two runs are written at once: not past the cache
	const mat=QMatrix!4(em);
	// Where the rows are, as long as every one of them has its partner and none goes (see `qGateInRun`).
	auto steps=new size_t[p.pieces];
	if(qPairsThere(p.pieces,qN,steps,(size_t k){
		const mat=mat;
		size_t done=0;
		return qChangePairs!qCmp(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,as,ms,key,mat,done)?size_t.max:done;
	})){ qProfile(null); return; }
	qRewrite(p,(k,w,o0,o1){
		auto x0=*o0, x1=*o1;
		size_t left=steps[k];
		void make(const(long)* row,long bit,double re,double im){
			if(!(re*re+im*im>1e-30)) return;
			auto x=bit?x1:x0;
			if(w) qWrite(x,row,st,as,slot,bit,re,im,past);
			if(bit) x1+=st; else x0+=st;
		}
		void keep(const(long)* row,long bit){
			if(w) qCopyRow(bit?x1:x0,row,st,past);
			if(bit) x1+=st; else x0+=st;
		}
		qJoin!((side,row){
			if(left||ms!=size_t.max&&!row[ms]){ if(left) left--; keep(row,side); return; }
			immutable z=mat.of(side,*cast(const(Amp)*)(row+as));
			make(row,0,z.array[0],z.array[1]);
			make(row,1,z.array[2],z.array[3]);
		},(a,b){
			if(left||ms!=size_t.max&&!a[ms]){ if(left) left--; keep(a,0); keep(b,1); return; }
			immutable z=mat.of(*cast(const(Amp)*)(a+as),*cast(const(Amp)*)(b+as));
			make(a,0,z.array[0],z.array[1]);
			make(b,1,z.array[2],z.array[3]);
		})(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
		*o0=x0; *o1=x1;
	});
	qProfile(null);
}
// A one-qubit gate on a bit of a column of words, as in `x[i]:=H(x[i])` for
// an `x:uint[n]`. `flip` is what of the word is another if the bit is: the
// bit, and for the sign of a number all above it as well. The rows are dealt
// out by the bit; then either run is in order without it, since it is the
// same all through the run, and so are the two runs that the gate makes, each
// with the bit in its place. So there is nothing to sort, as there would be
// if the bit were taken out of the word and put back.
void qGateBit(Col w,uint shift,ulong flip,const double[8] m,Col mask){
	if(mask is null&&qOwe(w,flip,m)) return;
	immutable diag=m[2]==0&&m[3]==0&&m[4]==0&&m[5]==0, anti=m[0]==0&&m[1]==0&&m[6]==0&&m[7]==0;
	immutable masked=mask !is null;
	if(diag||anti){
		qProfile("gates without pairing");
		if(anti) qNeed(w,mask);
		else qReal();
		immutable lo=qFrom(mask), n=qN-lo;
		auto col=w.v;
		auto was=qRead(w), mk=masked?qRead(mask):Read.init;
		qCount(n,n);
		qShare(n,n,(a,b){
			foreach(i;lo+a..lo+b){
				if(masked&&!mk[i]) continue;
				immutable s=cast(uint)(was[i]>>shift&1), t=diag?s:1-s, k=2*(2*t+s);
				auto p=&qA[i];
				immutable re=p.re*m[k]-p.im*m[k+1], im=p.re*m[k+1]+p.im*m[k];
				p.re=re; p.im=im;
				if(anti) col[i]^=flip;
			}
		});
		immutable k0=anti?4:0, k1=anti?2:6;
		if(!(m[k0]*m[k0]+m[k0+1]*m[k0+1]>1e-30)||!(m[k1]*m[k1]+m[k1+1]*m[k1+1]>1e-30)) qCompact();
		qProfile(null);
		return;
	}
	qProfile("gate");
	qGateInRun(w,shift,flip,m,mask,false);
	qProfile(null);
}
// Walks two stretches of rows whose partners stand in the same order, as
// `cmp` says, and gives each pair the amplitudes that a gate makes of it,
// where the rows are. It ends at a row without partner, and at a pair of
// which one amplitude comes out as nothing: then rows have to come or go.
// Whether it came through; `steps` counts the pairs that are done, and the
// rows without partner that the mask leaves out.
bool qChangePairs(alias cmp,Key)(const(long)* a,size_t na,const(long)* b,size_t nb,size_t st,size_t as,size_t ms,ref const Key key,ref const QMatrix!4 mat,ref size_t steps){
	// (The rows that most states have by themselves: the compiler knows how far apart they are then.)
	if(st==3&&as==1) return qChangePairsOf!(cmp,Key,3)(a,na,b,nb,st,as,ms,key,mat,steps);
	if(st==4&&as==2) return qChangePairsOf!(cmp,Key,4)(a,na,b,nb,st,as,ms,key,mat,steps);
	return qChangePairsOf!(cmp,Key,0)(a,na,b,nb,st,as,ms,key,mat,steps);
}
bool qChangePairsOf(alias cmp,Key,int words)(const(long)* a0,size_t na,const(long)* b0,size_t nb,size_t st_,size_t as_,size_t ms,ref const Key key_,ref const QMatrix!4 mat_,ref size_t steps){
	static if(words){ enum size_t st=words, as=words-2; }else{ immutable st=st_, as=as_; }
	const key=key_; const mat=mat_;
	auto a=cast(long*)a0, b=cast(long*)b0;
	auto ea=a+na*st, eb=b+nb*st;
	size_t done=steps;
	scope(exit) steps=done;
	immutable masked=ms!=size_t.max;
	while(a<ea&&b<eb){
		immutable c=cmp(a,b,key);
		if(c!=0){
			if(!masked||(c<0?a[ms]:b[ms])) return false;
			if(c<0) a+=st; else b+=st;
			done++;
			continue;
		}
		if(!masked||a[ms]){
			immutable z=mat.of(*cast(Amp*)(a+as),*cast(Amp*)(b+as));
			immutable zz=z*z;
			if(!(zz.array[0]+zz.array[1]>1e-30)||!(zz.array[2]+zz.array[3]>1e-30)) return false;
			*cast(Amp*)(a+as)=qAmp!0(z);
			*cast(Amp*)(b+as)=qAmp!1(z);
		}
		a+=st; b+=st; done++;
	}
	for(;a<ea;a+=st,done++) if(!masked||a[ms]) return false;
	for(;b<eb;b+=st,done++) if(!masked||b[ms]) return false;
	return true;
}
// Tries that for the pieces of a state; whether all of them came through. If
// not, `steps` says how far each came.
bool qPairsThere(size_t pieces,size_t rows,size_t[] steps,scope size_t delegate(size_t) piece){
	import core.atomic : atomicStore, atomicLoad;
	shared bool all=true;
	qCount(rows,rows);
	qShare(pieces,rows,(a,b){ foreach(k;a..b){ steps[k]=piece(k); if(steps[k]!=size_t.max) atomicStore(all,false); } });
	return atomicLoad(all);
}
// The rows as one run in order, whatever qubit they were dealt out by.
void qRunsJoined(){
	qSettle();
	auto part=qPart;
	// (A qubit that was just made holds a variable only from the next step on. The rows are told apart by it already.)
	if(part !is null&&!part.isLive){ if(part.slot==size_t.max) qStore(part); part.isLive=true; qKey~=part; }
	if(qN0==0||qN0==qN){
		if(qPlaceless(part)) qStore(part);
		if(qN0==0) qScale[0]=qScale[1];
		qScale[1]=Amp(1,0);
		qN0=qN; qPart=null;
		return;
	}
	auto outer=qCurrent;
	qProfile("two runs into one");
	immutable had=!qPlaceless(part);
	if(!had){ qReal(); qPlace(part); }
	immutable slot=had?size_t.max:part.slot;
	immutable st=qStride, as=qSlots, n0=qN0, n1=qN-n0, n=qN;
	immutable Amp[2] f=qScale;
	immutable bool[2] plain=[qUnit(f[0]),qUnit(f[1])];
	auto r0=qBuf, r1=qBuf+n0*st;
	if(part !is null&&qKey.length&&qKey[0] is part){
		// The rows where the qubit that counts most is 0, then those where it is 1: they are in order as they lie.
		if(slot!=size_t.max){ qCount(0,n); qChunks(n,(lo,hi){ foreach(i;lo..hi) r0[i*st+slot]=i>=n0; }); }
		qPlain();
	}else{
		// (What tells the runs apart is in no row yet: it counts where it belongs.)
		auto key=qKeySlots(null);
		pragma(inline,true) int cmp(const(long)* a,const(long)* b,const(size_t)[] key){
			foreach(s;key){
				if(s==slot) return -1;
				immutable x=cast(ulong)a[s], y=cast(ulong)b[s];
				if(x!=y) return x<y?-1:1;
			}
			return 0;
		}
		auto p=qPlan!cmp(r0,n0,r1,n1,key);
		qRoom(n);
		auto dst=qOld;
		qCount(n,n);
		qShare(p.pieces,n,(a,b){
			foreach(k;a..b){
				auto x=dst+(p.b0[k]+p.b1[k])*st;
				void put(const(long)* row,int side){
					qPut(x,row,st);
					if(slot!=size_t.max) x[slot]=side;
					if(!plain[side]) *cast(Amp*)(x+as)=qTimes(*cast(const(Amp)*)(row+as),f[side]);
					x+=st;
				}
				qJoin!((side,row){ put(row,side); },(a,b){ put(a,0); put(b,1); },cmp)(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
			}
		});
		qFlip(n,0);
		qScale=[Amp(1,0),Amp(1,0)];
	}
	qN0=n;
	qPart=null;
	qVerify("two runs made one",false);
	qProfile(outer);
}
// A run in order as a gate on one bit of a column sees it, which for a 0/1
// column is all of it. The rows that agree on what counts more than the bit
// are a block. The rows of a block where the bit is 0 come first, and either
// part is in the order of what counts less.
struct QBlocks(bool single){
	const(long)* base; size_t st, n, slot; ulong bit, flip, above;
	const(size_t)[] before, after; // the places of the columns that count more than that of the bit, and less; none if `single`
	pragma(inline,true) const(long)* row(size_t i) const{ return base+i*st; }
	pragma(inline,true) bool together(const(long)* a,const(long)* b) const{
		static if(!single) foreach(s;before) if(a[s]!=b[s]) return false;
		return ((cast(ulong)a[slot]^cast(ulong)b[slot])&above)==0;
	}
	pragma(inline,true) bool one(size_t i) const{ return (cast(ulong)row(i)[slot]&bit)!=0; }
	// A row of the first part against one of the second of the same block.
	pragma(inline,true) int match(const(long)* a,const(long)* b) const{
		immutable x=cast(ulong)a[slot]|flip, y=cast(ulong)b[slot];
		if(x!=y) return x<y?-1:1;
		static if(!single) foreach(s;after){
			immutable u=cast(ulong)a[s], v=cast(ulong)b[s];
			if(u!=v) return u<v?-1:1;
		}
		return 0;
	}
	// Where the block of row p ends, where it begins, and where its second part does: by steps that double, as the rows are in order.
	size_t end(size_t p) const{
		auto r=row(p);
		size_t lo=p, step=1;
		while(lo+step<n&&together(r,row(lo+step))){ lo+=step; step*=2; }
		size_t hi=lo+step<n?lo+step:n;
		while(lo+1<hi){ immutable mid=(lo+hi)/2; if(together(r,row(mid))) lo=mid; else hi=mid; }
		return hi;
	}
	size_t begin(size_t p) const{
		auto r=row(p);
		size_t hi=p, step=1;
		while(hi>=step&&together(r,row(hi-step))){ hi-=step; step*=2; }
		size_t lo=hi>=step?hi-step+1:0; // (the row before lo is not of the block, or there is none)
		while(lo<hi){ immutable mid=(lo+hi)/2; if(together(r,row(mid))) hi=mid; else lo=mid+1; }
		return hi;
	}
	size_t second(size_t p,size_t e) const{
		if(one(p)) return p;
		size_t lo=p, step=1;
		while(lo+step<e&&!one(lo+step)){ lo+=step; step*=2; }
		size_t hi=lo+step<e?lo+step:e;
		while(lo+1<hi){ immutable mid=(lo+hi)/2; if(!one(mid)) lo=mid; else hi=mid; }
		return hi;
	}
	// Where the first t rows end, in the block that row t is of: so that no pair is cut in two.
	QCut cut(size_t t) const{
		if(t>=n) return QCut(n,n,n,n,n);
		immutable a=begin(t), e=end(t), m=second(a,e), d=t-a, n0=m-a, n1=e-m;
		size_t lo=d>n1?d-n1:0, hi=d<n0?d:n0;
		for(;;){
			immutable i0=(lo+hi)/2, i1=d-i0;
			if(i0>0&&i1<n1){
				immutable c=match(row(a+i0-1),row(m+i1));
				if(c==0) return QCut(a,m,e,a+i0-1,m+i1);
				if(c>0){ hi=i0-1; continue; }
			}
			if(i1>0&&i0<n0){
				immutable c=match(row(a+i0),row(m+i1-1));
				if(c==0) return QCut(a,m,e,a+i0,m+i1-1);
				if(c<0){ lo=i0+1; continue; }
			}
			return QCut(a,m,e,a+i0,m+i1);
		}
	}
	// The parts of the blocks from one cut to another, in order: `part(which,i,m,k,e)` for the rows from i to m
	// of the first and from k to e of the second part of a block. `which` is 0 for what is left of the block of the first cut,
	// 2 for the beginning of the block of the second one, and 1 for the blocks between. It ends early if `part` says so.
	pragma(inline,true) bool walk(scope bool delegate(int,size_t,size_t,size_t,size_t) part,QCut x,QCut y) const{
		if(x.a==y.a) return part(0,x.i,y.i,x.k,y.k);
		if(!part(0,x.i,x.m,x.k,x.e)) return false;
		for(size_t p=x.e;p<y.a;){
			immutable e=end(p);
			immutable m=second(p,e);
			if(!part(1,p,m,m,e)) return false;
			p=e;
		}
		return part(2,y.a,y.i,y.m,y.k);
	}
}
struct QCut{ size_t a, m, e, i, k; } // a block from a to e, whose second part begins at m, and a place in either part
// A gate on one bit of a column where the rows are not dealt out by it. They
// are not dealt out for it either: they are brought into one run in order,
// and a walk over that run, with a place in both parts of a block, meets all
// pairs. If every row has its partner and none goes, as in most states that
// have stopped growing, the amplitudes are changed where they are, and that
// is all. Otherwise a second walk counts the rows that there will be and a
// third one writes them, again as one run in order.
void qGateInRun(Col c,uint shift,ulong flip,const double[8] m,Col mask,bool qubit){
	// (A qubit that is a copy of one that was used up tells rows apart from here on.)
	if(!c.isLive) qSetLive(c,true);
	qRunsJoined();
	if(mask is null&&(qFindFull()||qFillUp())&&qOwe(c,flip,m)) return;
	qGatesHere++;
	qGateAlone(c,shift,flip,m,mask,qubit);
}
void qGateAlone(Col c,uint shift,ulong flip,const double[8] m,Col mask,bool qubit){
	if(mask !is null) qPlain();
	if(c is qConst) qConst=null;
	if(c.slot==size_t.max) slqFail("internal error: a gate on a column without a place");
	size_t at=0;
	while(qKey[at] !is c) at++;
	if(at==0&&qKey.length==1) qGateBlocks!true(c,at,shift,flip,m,mask,qubit);
	else qGateBlocks!false(c,at,shift,flip,m,mask,qubit);
}
void qGateBlocks(bool single)(Col c,size_t at,uint shift,ulong flip,const double[8] m,Col mask,bool qubit){
	immutable st=qStride, slot=c.slot, as=qSlots, n=qN;
	immutable ms=mask is null?size_t.max:mask.slot;
	double[8] em;
	foreach(k;0..4){ immutable x=qTimes(Amp(m[2*k],m[2*k+1]),qScale[0]); em[2*k]=x.re; em[2*k+1]=x.im; }
	qScale=[Amp(1,0),Amp(1,0)];
	const mat=QMatrix!4(em);
	QBlocks!single w;
	auto key=qKeySlots(null);
	immutable bit=1UL<<shift;
	w.base=qBuf; w.st=st; w.n=n; w.slot=slot; w.bit=bit; w.flip=flip; w.above=~(flip|(bit-1));
	w.before=key[0..at]; w.after=key[at+1..$];
	// (One thread needs no pieces, and then no count of what each of them writes.)
	immutable pieces=n>qBlock&&qPieces(n,qItemMax)>1?(n+qBlock-1)/qBlock:1;
	auto cuts=new QCut[pieces+1];
	qShare(pieces+1,n,(a,b){ foreach(k;a..b) cuts[k]=w.cut(k*qBlock); });
	cuts[pieces]=QCut(n,n,n,n,n);
	auto steps=new size_t[pieces];
	size_t first=0; // rows where the bit is 0, if all rows are one block
	immutable whole=at==0&&qubit;
	bool there=qPairsThere(pieces,n,steps,(size_t k){
		const v=w; const mat=mat;
		size_t done=0;
		pragma(inline,true) static int match(const(long)* a,const(long)* b,ref const QBlocks!single v){ return v.match(a,b); }
		return v.walk((int which,size_t i,size_t m,size_t k,size_t e)=>qChangePairs!match(v.row(i),m-i,v.row(k),e-k,v.st,as,ms,v,mat,done),cuts[k],cuts[k+1])?size_t.max:done;
	});
	if(there){ if(whole&&n) first=w.second(0,n); }
	else qGateRewrite!single(w,cuts,steps,mat,as,ms,first);
	// Where the column counts most, the rows are dealt out by it now.
	if(whole){ qPart=c; qN0=first; qFullLost(); }
	qVerify("a gate in one run",false);
}
// ---- Full states ----
// Once each of n bits has been through a gate, a state often has a row for
// everything that those bits can be. It is full: in order, the number of a row
// says what the bits are, and rows that differ in one bit are as far apart as
// that bit of the number counts. So the gates on these bits change nothing but
// amplitudes, and no row has to be looked at for that; and as gates on
// different bits can go in any order, they wait until something else wants the
// state, and then go together: a pass takes 1024 rows at a time, those that
// agree on all but ten bits, and does all the gates on these ten where the
// processor has the numbers at hand, instead of a pass over all rows for each.
__gshared bool qFull, qNotFull;  // whether the state is known to be full, or not to be
__gshared Col[64] qFullCol;      // the column that a bit of the number of a row is in,
__gshared ulong[64] qFullFlip;   // and what is another in it for another bit
// So many rows at least. (Rounded, a product of all gates of a pass is not
// always what one gate after the other gives. In a state that somebody may
// look at as a whole the last digit is to be that of the simulator.)
__gshared size_t qFullFrom=4096;
__gshared ulong qOwed;           // the bits for which a gate waits,
__gshared double[8][64] qOwedGates; // and these gates
void qFullLost(){ qFull=false; qNotFull=false; }
// Finds out whether the state is full. It has to be one run in order.
bool qFindFull(){
	import core.bitop : bsr;
	if(qFull) return true;
	immutable n=qN, st=qStride;
	if(qNotFull||n<qFullFrom||n<2||(n&(n-1))!=0||qGhost||qN0!=n||qPart !is null||qFix !is null||qDirty[0]||qLoose||!qKey.length||qKey.length>64) return false;
	immutable uint bits=bsr(n);
	auto key=qKeySlots(null);
	const(long)* first=qBuf;
	bool no(){ qNotFull=true; return false; }
	// If it is, these rows differ from the first one in one bit each (or in the sign of a number, with all bits above it).
	auto varies=new ulong[key.length];
	foreach(b;0..bits){
		auto row=first+(size_t(1)<<b)*st;
		size_t at=size_t.max;
		foreach(k,slot;key) if(row[slot]!=first[slot]){ if(at!=size_t.max) return no(); at=k; }
		if(at==size_t.max) return no();
		immutable flip=cast(ulong)(row[key[at]]^first[key[at]]), low=flip&-flip;
		if(flip!=low&&flip!=~(low-1)||(flip&varies[at])!=0) return no();
		varies[at]|=flip;
		qFullCol[b]=qKey[at]; qFullFlip[b]=flip;
	}
	// And no row differs in anything else: as no two are alike, there are as many as there can be then.
	// If only the column that counts least varies, and it in its lowest bits, the last row says that.
	{
		auto end=first+(n-1)*st;
		bool plain=varies[$-1]==(bits<64?(1UL<<bits)-1:ulong.max);
		foreach(k,slot;key) if((cast(ulong)first[slot]^cast(ulong)end[slot])!=varies[k]) plain=false;
		if(plain) return qFull=true;
	}
	import core.atomic : atomicStore, atomicLoad;
	shared bool other=false;
	qCount(n,0);
	qShare(n,n,(lo,hi){
		ulong rest=0;
		foreach(k,slot;key){
			immutable a=cast(ulong)first[slot], v=~varies[k];
			foreach(i;lo..hi) rest|=(cast(ulong)first[i*st+slot]^a)&v;
		}
		if(rest) atomicStore(other,true);
	});
	if(atomicLoad(other)) return no();
	return qFull=true;
}
// A state that lacks fewer rows than it has to be full gets them, with an
// amplitude of 0, once several gates have come one after the other: small
// angles leave such states, as rows of a very small amplitude go. (Those that
// have no other amplitude after the gates go again.)
__gshared size_t qGatesHere; // gates since anything else was done to the state
bool qFillUp(){
	import core.bitop : bsr;
	immutable n=qN, st=qStride, as=qSlots;
	if(qGatesHere<2||n<qFullFrom||n<3||qGhost||qN0!=n||qPart !is null||qFix !is null||qDirty[0]||qLoose||qPhantom||!qKey.length||qKey.length>64) return false;
	foreach(c;qOwner) if(c !is null&&!c.isLive) return false;
	immutable uint bits=bsr(n-1)+1; // as many different ones there have to be, and no more
	if(bits>62||(size_t(1)<<bits)==n) return false;
	auto key=qKeySlots(null);
	const(long)* first=qBuf;
	// Which bits of a column are not the same in all rows. Above the highest bit that is not in every row
	// like the one above it, all are alike (the sign of a number): they count as one.
	auto varies=new ulong[key.length], edges=new ulong[key.length];
	void look(ulong* v,ulong* e,const(long)* row){
		foreach(k,slot;key){ v[k]|=cast(ulong)(row[slot]^first[slot]); e[k]|=cast(ulong)(row[slot]^(row[slot]>>1)); }
	}
	ulong own(size_t k){
		if(!edges[k]) return varies[k]&1;
		immutable h=bsr(edges[k]);
		return h>=62?varies[k]:varies[k]&((2UL<<(h+1))-1);
	}
	uint count(){ import core.bitop : popcnt; uint r=0; foreach(k;0..key.length) r+=popcnt(own(k)); return r; }
	foreach(k;0..65) look(varies.ptr,edges.ptr,first+(k==64?n-1:n/64*k)*st);
	if(count()>bits) return false;
	immutable pieces=(n+qBlock-1)/qBlock;
	auto found=new ulong[2*key.length*pieces];
	qCount(n,0);
	qBlocks(n,(b,lo,hi){ auto v=found.ptr+2*key.length*b; foreach(i;lo..hi) look(v,v+key.length,first+i*st); });
	foreach(b;0..pieces) foreach(k;0..key.length){ varies[k]|=found[2*key.length*b+k]; edges[k]|=found[(2*b+1)*key.length+k]; }
	if(count()!=bits) return false;
	// Stretches of bits that lie together in a word and in the number of a row.
	static struct Bits{ size_t slot; uint at, low; ulong mask, flip; }
	Bits[] parts;
	uint next=0;
	foreach_reverse(k,slot;key){
		immutable mine=own(k);
		for(uint b=0;b<64;b++) if(mine>>b&1){
			uint e=b;
			while(e<64&&(mine>>e&1)) e++;
			// (A sign on its own: the bits above it go with it.)
			immutable sign=e<64&&(varies[k]>>e&1)!=0;
			immutable uint width=e-b-(sign?1:0);
			if(width) parts~=Bits(slot,b,next,(1UL<<width)-1,0);
			if(sign) parts~=Bits(slot,e-1,next+width,1,varies[k]&~((1UL<<(e-1))-1));
			foreach(j;0..e-b){
				qFullCol[next+j]=qKey[k];
				qFullFlip[next+j]=sign&&b+j==e-1?varies[k]&~((1UL<<(e-1))-1):1UL<<(b+j);
			}
			next+=e-b;
			b=e;
		}
	}
	immutable all=size_t(1)<<bits;
	qRoom(all);
	auto src=qBuf, dst=qOld;
	auto same=new long[as];
	foreach(k,slot;key) same[slot]=cast(long)(cast(ulong)first[slot]&~varies[k]);
	qCount(0,all);
	qShare(all,all,(lo,hi){
		foreach(i;lo..hi){
			auto row=dst+i*st;
			foreach(k;0..as) row[k]=same[k];
			foreach(ref p;parts){ immutable x=i>>p.low&p.mask; row[p.slot]|=cast(long)(p.flip?x?p.flip:0:x<<p.at); }
			row[as]=0; row[as+1]=0;
		}
	});
	qCount(n,n);
	qShare(n,n,(lo,hi){
		foreach(i;lo..hi){
			auto row=src+i*st;
			size_t at=0;
			foreach(ref p;parts) at|=(cast(ulong)row[p.slot]>>p.at&p.mask)<<p.low;
			auto to=dst+at*st;
			to[as]=row[as]; to[as+1]=row[as+1];
		}
	});
	qFlip(all,0);
	return qFull=true;
}
// Leaves a gate for later, if the state is full and the bit is one of those.
bool qOwe(Col c,ulong flip,const double[8] m){
	if(!qFull) return false;
	import core.bitop : bsr;
	immutable uint bits=bsr(qN);
	foreach(b;0..bits) if(qFullFlip[b]==flip&&qFullCol[b] is c){
		if(qChecking){ qFull=false; qNotFull=false; if(!qFindFull()||qFullFlip[b]!=flip||qFullCol[b] !is c) slqFail("SLQ_CHECK: a state that is said to be full is not"); }
		if(!(qOwed>>b&1)){ qOwed|=1UL<<b; qOwedGates[b]=m; return true; }
		// (After the one that waits already.)
		double[8] both=void;
		foreach(t;0..2) foreach(f;0..2){
			immutable x=qTimes(qEntry(m,t,0),qEntry(qOwedGates[b],0,f)), y=qTimes(qEntry(m,t,1),qEntry(qOwedGates[b],1,f));
			both[2*(2*t+f)]=x.re+y.re; both[2*(2*t+f)+1]=x.im+y.im;
		}
		qOwedGates[b]=both;
		return true;
	}
	return false;
}
enum uint qOweBits=10;               // so many bits at a time,
enum uint qOweRun=4;                 // of which the lowest are at least so many: rows that lie together
// What such a gate is, for which of the operations there is no need: with a
// matrix like that of H the two amplitudes are added and subtracted, and the
// factor of all of them together is kept for the end.
enum QKind{ any, real_, turnX, sums, factors }
struct QOwed{ uint at; QKind kind; double[8] m; }
// The bits of `left` that one pass can do in rows that agree on all but some
// of the lowest `bits` bits: the lowest `low` of them, and up to 10-low others.
struct QPass{
	uint low, highs;
	uint[qOweBits-qOweRun] high;
	ulong now;
	QOwed[qOweBits] gates;
	size_t count;
	double factor=1;
	bool last;
}
QPass qNextPass(ref ulong left,uint bits){
	import core.bitop : popcnt;
	QPass p;
	immutable uint room=bits<qOweBits?bits:qOweBits;
	// So that as many gates as possible go in one pass.
	uint low=room, most=0;
	for(uint c=room;c==room||c>=qOweRun;c--){
		immutable below=popcnt(left&((1UL<<c)-1)), above=popcnt(left>>c), r=room-c;
		immutable sum=below+(above<r?above:r);
		if(sum>most){ most=sum; low=c; }
		if(c==0) break;
	}
	foreach(b;low..bits) if((left>>b&1)&&p.highs<room-low) p.high[p.highs++]=b;
	// (Room that is left goes to rows that lie together.)
	while(low+p.highs<room&&!(p.highs&&p.high[0]==low)) low++;
	p.low=low;
	p.now=left&((1UL<<low)-1);
	foreach(b;p.high[0..p.highs]) p.now|=1UL<<b;
	left&=~p.now;
	void gate(uint at,ref const double[8] m){
		QOwed g;
		g.at=at; g.m=m;
		immutable real_=m[1]==0&&m[3]==0&&m[5]==0&&m[7]==0;
		if(real_&&m[0]==m[2]&&m[0]==m[4]&&m[0]==-m[6]&&m[0]!=0){ g.kind=QKind.sums; p.factor*=m[0]; }
		else if(m[2]==0&&m[3]==0&&m[4]==0&&m[5]==0) g.kind=QKind.factors;
		else if(real_) g.kind=QKind.real_;
		else if(m[1]==0&&m[7]==0&&m[2]==0&&m[4]==0) g.kind=QKind.turnX;
		p.gates[p.count++]=g;
	}
	foreach(b;0..low) if(p.now>>b&1) gate(b,qOwedGates[b]);
	foreach(a,h;p.high[0..p.highs]) gate(low+cast(uint)a,qOwedGates[h]);
	return p;
}
// What the gates that wait make of the state. Those on the bits that count
// least are done piece by piece of the state that the second-level cache holds,
// and a statement per row that changes amplitudes and cannot fail, `then`,
// goes over each piece while it is there.
void qPay(scope void delegate(size_t,size_t) then=null){
	import core.bitop : bsr, bsf;
	import core.atomic : atomicLoad;
	auto outer=qCurrent;
	qProfile("gate");
	immutable all=qOwed;
	qOwed=0;
	if(!(all&(all-1))){
		// (One alone: as it would have been done at once.)
		immutable b=bsf(all);
		immutable double[8] m=qOwedGates[b];
		immutable flip=qFullFlip[b];
		qGateAlone(qFullCol[b],bsf(flip),flip,m,null,qFullCol[b].bit);
		qProfile(outer);
		if(then !is null) qRows(then,null);
		return;
	}
	immutable uint bits=bsr(qN);
	if(!qThreads) qInit();
	immutable rows=qChunk/8*7/(qStride*8);
	uint near=rows<2?1:bsr(rows);
	if(near<qOweBits) near=qOweBits;
	if(near>bits) near=bits;
	auto left=all&(near<64?(1UL<<near)-1:ulong.max), far=all&~left;
	shared bool gone=false;
	bool through=false; // `then` has been over the rows
	void go(uint within,QPass[] passes,bool near){
		if(!passes.length) return;
		immutable pieces=qN>>within;
		if(near&&pieces>1&&(passes.length>1||then !is null)){
			// (Several passes over a piece, then the next one.)
			immutable times=passes.length+(then !is null);
			qCount(qN*times,qN*times);
			qShare(pieces,qN,(a,b){
				qRunBit=0;
				foreach(k;a..b){
					foreach(ref p;passes) qPayPass(k<<within,within,p,0,qPassBlocks(within,p),gone);
					if(then !is null) then(k<<within,(k+1)<<within);
				}
			});
			through=true;
			return;
		}
		foreach(ref p;passes){
			immutable blocks=qPassBlocks(within,p);
			qCount(qN,qN);
			qShare(pieces*blocks,qN,(a,b){
				for(auto x=a;x<b;){ immutable k=x/blocks, lo=x%blocks, hi=lo+(b-x)<blocks?lo+(b-x):blocks; qPayPass(k<<within,within,p,lo,hi,gone); x+=hi-lo; }
			});
		}
	}
	QPass[] passes, others;
	while(left) passes~=qNextPass(left,near);
	while(far) others~=qNextPass(far,bits);
	(passes.length?passes:others)[$-1].last=true;
	go(bits,others,false);
	go(near,passes,true);
	if(atomicLoad(gone)) qCompact();
	qVerify("gates that waited",false);
	qProfile(outer);
	if(then !is null&&!through) qRows(then,null);
}
size_t qPassBlocks(uint bits,ref const QPass p){ return size_t(1)<<(bits-p.low-p.highs); }
void qPayPass(size_t from,uint bits,ref const QPass p,size_t first,size_t end,ref shared bool gone){
	if(qStride==3) qPayPassOf!3(from,p,first,end,gone);
	else if(qStride==4) qPayPassOf!4(from,p,first,end,gone);
	else qPayPassOf!0(from,p,first,end,gone);
}
void qPayPassOf(int words)(size_t from,ref const QPass p,size_t first,size_t end,ref shared bool gone){
	import core.atomic : atomicStore;
	static if(words){ enum size_t st=words, as=words-2; }else{ immutable st=qStride, as=qSlots; }
	immutable low=p.low, run=size_t(1)<<low, runs=size_t(1)<<p.highs, factor=p.factor, last=p.last;
	auto base=cast(double*)(qBuf+as+from*st);
	size_t[1<<(qOweBits-qOweRun)] apart=void;
	foreach(j;0..runs){ apart[j]=0; foreach(a,h;p.high[0..p.highs]) if(j>>a&1) apart[j]|=size_t(1)<<h; }
	align(64) double[1<<qOweBits] re=void, im=void;
	bool none=false;
	foreach(t;first..end){
		size_t at=t<<low;
		foreach(h;p.high[0..p.highs]){ immutable below=at&((size_t(1)<<h)-1); at=(at^below)<<1|below; }
		foreach(j;0..runs){
			auto r=base+(at|apart[j])*st;
			auto x=re.ptr+(j<<low), y=im.ptr+(j<<low);
			foreach(i;0..run){ x[i]=r[i*st]; y[i]=r[i*st+1]; }
		}
		foreach(ref g;p.gates[0..p.count]) qTurnPairs(re.ptr,im.ptr,run*runs,g);
		if(factor!=1) foreach(i;0..run*runs){ re[i]*=factor; im[i]*=factor; }
		if(last){
			// (A row whose amplitude is nothing goes.)
			size_t here=0;
			foreach(i;0..run*runs) here+=re[i]*re[i]+im[i]*im[i]>1e-30;
			none|=here!=run*runs;
		}
		foreach(j;0..runs){
			auto r=base+(at|apart[j])*st;
			auto x=re.ptr+(j<<low), y=im.ptr+(j<<low);
			foreach(i;0..run){ r[i*st]=x[i]; r[i*st+1]=y[i]; }
		}
	}
	if(none) atomicStore(gone,true);
}
// A gate on one bit of the number of an amplitude, for n of them.
void qTurnPairs(double* re,double* im,size_t n,ref const QOwed g){
	if(n>=16) switch(g.at){
		case 0: version(LDC){ return qTurnPairsBy!0(re,im,n,g); }else break;
		case 1: version(LDC){ return qTurnPairsBy!1(re,im,n,g); }else break;
		case 2: version(LDC){ return qTurnPairsBy!2(re,im,n,g); }else break;
		default: return qTurnPairsBy!3(re,im,n,g);
	}
	immutable d=size_t(1)<<g.at;
	const m=g.m;
	immutable bool sums=g.kind==QKind.sums;
	for(size_t i=0;i<n;i+=2*d) foreach(j;i..i+d){
		immutable pr=re[j], pi=im[j], qr=re[j+d], qi=im[j+d];
		if(sums){ re[j]=pr+qr; im[j]=pi+qi; re[j+d]=pr-qr; im[j+d]=pi-qi; continue; }
		re[j]=pr*m[0]-pi*m[1]+(qr*m[2]-qi*m[3]); im[j]=pr*m[1]+pi*m[0]+(qr*m[3]+qi*m[2]);
		re[j+d]=pr*m[4]-pi*m[5]+(qr*m[6]-qi*m[7]); im[j+d]=pr*m[5]+pi*m[4]+(qr*m[7]+qi*m[6]);
	}
}
// Eight pairs at a time. If the two of a pair are less than eight apart
// (`at` is below 3), they are sorted into two vectors first, and back after.
void qTurnPairsBy(int at)(double* re,double* im,size_t n,ref const QOwed g){
	alias V=Lanes!8;
	const m=g.m;
	static if(at<3){
		import ldc.simd : shufflevector;
		static if(at==0){ alias one=shufflevector!(V,0,2,4,6,8,10,12,14), two=shufflevector!(V,1,3,5,7,9,11,13,15), low=shufflevector!(V,0,8,1,9,2,10,3,11), high=shufflevector!(V,4,12,5,13,6,14,7,15); }
		else static if(at==1){ alias one=shufflevector!(V,0,1,4,5,8,9,12,13), two=shufflevector!(V,2,3,6,7,10,11,14,15), low=shufflevector!(V,0,1,8,9,2,3,10,11), high=shufflevector!(V,4,5,12,13,6,7,14,15); }
		else{ alias one=shufflevector!(V,0,1,2,3,8,9,10,11), two=shufflevector!(V,4,5,6,7,12,13,14,15), low=one, high=two; }
	}
	pragma(inline,true) void each(alias op)(){
		static if(at<3) for(size_t i=0;i<n;i+=16){
			auto r=cast(V*)(re+i), s=cast(V*)(im+i);
			const V r0=r[0], r1=r[1], s0=s[0], s1=s[1];
			V a=one(r0,r1), b=one(s0,s1), c=two(r0,r1), e=two(s0,s1);
			op(a,b,c,e);
			r[0]=low(a,c); r[1]=high(a,c); s[0]=low(b,e); s[1]=high(b,e);
		}else{
			immutable d=size_t(1)<<g.at;
			for(size_t i=0;i<n;i+=2*d) for(size_t j=i;j<i+d;j+=8){
				auto r=cast(V*)(re+j), s=cast(V*)(im+j), t=cast(V*)(re+j+d), u=cast(V*)(im+j+d);
				V a=*r, b=*s, c=*t, e=*u;
				op(a,b,c,e);
				*r=a; *s=b; *t=c; *u=e;
			}
		}
	}
	final switch(g.kind){
		case QKind.sums:
			each!((ref V a,ref V b,ref V c,ref V e){ const V p=a, q=b; a=p+c; b=q+e; c=p-c; e=q-e; })();
			return;
		case QKind.real_:
			const V r0=m[0], r1=m[2], r2=m[4], r3=m[6];
			each!((ref V a,ref V b,ref V c,ref V e){ const V p=a, q=b; a=p*r0+c*r1; b=q*r0+e*r1; c=p*r2+c*r3; e=q*r2+e*r3; })();
			return;
		case QKind.turnX:
			const V t0=m[0], t1=m[3], t2=m[5], t3=m[6];
			each!((ref V a,ref V b,ref V c,ref V e){ const V p=a, q=b, x=c, y=e; a=p*t0-y*t1; b=q*t0+x*t1; c=x*t3-q*t2; e=y*t3+p*t2; })();
			return;
		case QKind.factors:
			const V f0=m[0], f1=m[1], f2=m[6], f3=m[7];
			each!((ref V a,ref V b,ref V c,ref V e){ const V p=a, q=b, x=c, y=e; a=p*f0-q*f1; b=p*f1+q*f0; c=x*f2-y*f3; e=x*f3+y*f2; })();
			return;
		case QKind.any:
			const V m0=m[0], m1=m[1], m2=m[2], m3=m[3], m4=m[4], m5=m[5], m6=m[6], m7=m[7];
			each!((ref V a,ref V b,ref V c,ref V e){
				const V p=a, q=b, x=c, y=e;
				a=p*m0-q*m1+(x*m2-y*m3); b=p*m1+q*m0+(x*m3+y*m2);
				c=p*m4-q*m5+(x*m6-y*m7); e=p*m5+q*m4+(x*m7+y*m6);
			})();
			return;
	}
}
// One block, or a part of it: what a gate makes of the rows from i to m, where
// the bit is 0, and from j to e, where it is 1. Counts the rows of either
// kind, and writes them at x0 and x1 if `write`. The first `left` steps are
// done already, or were none for the mask, and their rows stay what they are.
void qMergeGate(bool write,bool single,int words)(ref const QBlocks!single w,size_t i,size_t m,size_t j,size_t e,long* x0,long* x1,ref const QMatrix!4 mat_,size_t as_,size_t ms,ref size_t left_,ref size_t[2] made){
	const v=w; const mat=mat_;
	static if(words){ enum size_t st=words, as=words-2; }else{ immutable st=v.st, as=as_; }
	immutable masked=ms!=size_t.max, slot=v.slot, flip=v.flip;
	const(long)* a=v.base+i*st, ea=v.base+m*st, b=v.base+j*st, eb=v.base+e*st;
	size_t left=left_, zeros=0, ones=0;
	pragma(inline,true) void copy(ref long* x,const(long)* row){
		static if(write){
			static if(words) foreach(k;0..words) x[k]=row[k];
			else qPut(x,row,st);
			x+=st;
		}
	}
	pragma(inline,true) void make0(const(long)* row,double re,double im){
		if(!(re*re+im*im>1e-30)) return;
		static if(write){
			static if(words) foreach(k;0..as) x0[k]=row[k];
			else qPut(x0,row,st);
			x0[slot]=row[slot]&~flip;
			(cast(double*)(x0+as))[0]=re; (cast(double*)(x0+as))[1]=im;
			x0+=st;
		}
		zeros++;
	}
	pragma(inline,true) void make1(const(long)* row,double re,double im){
		if(!(re*re+im*im>1e-30)) return;
		static if(write){
			static if(words) foreach(k;0..as) x1[k]=row[k];
			else qPut(x1,row,st);
			x1[slot]=row[slot]|flip;
			(cast(double*)(x1+as))[0]=re; (cast(double*)(x1+as))[1]=im;
			x1+=st;
		}
		ones++;
	}
	pragma(inline,true) void alone(const(long)* row,size_t side){
		if(left||masked&&!row[ms]){
			if(left) left--;
			if(side){ copy(x1,row); ones++; }else{ copy(x0,row); zeros++; }
			return;
		}
		immutable z=mat.of(side,*cast(const(Amp)*)(row+as));
		make0(row,z.array[0],z.array[1]);
		make1(row,z.array[2],z.array[3]);
	}
	while(a<ea&&b<eb){
		immutable c=v.match(a,b);
		if(c<0){ alone(a,0); a+=st; continue; }
		if(c>0){ alone(b,1); b+=st; continue; }
		if(left||masked&&!a[ms]){
			if(left) left--;
			copy(x0,a); copy(x1,b);
			zeros++; ones++;
		}else{
			immutable z=mat.of(*cast(const(Amp)*)(a+as),*cast(const(Amp)*)(b+as));
			make0(a,z.array[0],z.array[1]);
			make1(b,z.array[2],z.array[3]);
		}
		a+=st; b+=st;
	}
	for(;a<ea;a+=st) alone(a,0);
	for(;b<eb;b+=st) alone(b,1);
	left_=left;
	made[0]+=zeros; made[1]+=ones;
}
// The rows that a gate makes of those in one run, `first` of them where the
// bit is 0 if all of them are one block. (`steps`: what is done already in
// each piece, see `qChangePairs`; those rows are copied.)
void qGateRewrite(bool single)(ref QBlocks!single w,QCut[] cuts,size_t[] steps,ref const QMatrix!4 mat,size_t as,size_t ms,ref size_t first){
	immutable pieces=cuts.length-1, st=w.st, n=w.n;
	// What a piece writes: of the block that it begins in, which can have begun
	// before it, for either value of the bit; of the blocks after that; and of
	// the one that it ends in. And where. Of a large block between, how many
	// rows come first; those of a small one are kept until it is through.
	static struct Part{ size_t[2] head, tail, headAt, tailAt; size_t mid, midAt; size_t[] zeros; }
	enum small=1024; // words
	auto parts=new Part[pieces];
	immutable masked=ms!=size_t.max;
	void piece(bool write)(size_t k,long* dst){
		const v=w; const mat=mat;
		auto part=&parts[k];
		size_t left=steps[k], blocks=0, written=0;
		size_t[2] made;
		long* x0, x1;
		long[small] later=void;
		void merge(size_t i,size_t m,size_t j,size_t e){
			static if(write) made=[0,0];
			if(st==3&&as==1) qMergeGate!(write,single,3)(v,i,m,j,e,x0,x1,mat,as,ms,left,made);
			else if(st==4&&as==2) qMergeGate!(write,single,4)(v,i,m,j,e,x0,x1,mat,as,ms,left,made);
			else qMergeGate!(write,single,0)(v,i,m,j,e,x0,x1,mat,as,ms,left,made);
			static if(write){ x0+=made[0]*st; x1+=made[1]*st; }
		}
		static if(write) if(pieces==1){
			// Of each block the rows for 1 are written as far behind as the
			// rows for 0 can reach, and moved up if these are fewer.
			cast(void)v.walk((int which,size_t i,size_t m,size_t j,size_t e){
				auto from=dst+written*st;
				immutable room=(m-i)+(e-j);
				x0=from; x1=from+room*st;
				merge(i,m,j,e);
				immutable zeros=(x0-from)/st, ones=(x1-from)/st-room;
				if(zeros!=room){
					auto tail=from+room*st;
					if(ones*st<=16) foreach(q;0..ones*st) x0[q]=tail[q];
					else{ import core.stdc.string : memmove; memmove(x0,tail,ones*st*8); }
				}
				if(!which) first=zeros;
				written+=zeros+ones;
				return true;
			},cuts[0],cuts[1]);
			part.mid=written;
			return;
		}
		static if(write) auto at=dst+part.midAt*st;
		cast(void)v.walk((int which,size_t i,size_t m,size_t j,size_t e){
			if(which!=1){
				static if(write){
					x0=dst+(which?part.tailAt:part.headAt)[0]*st; x1=dst+(which?part.tailAt:part.headAt)[1]*st;
					merge(i,m,j,e);
				}else{
					made=[0,0];
					merge(i,m,j,e);
					if(which) part.tail=made; else part.head=made;
				}
				return true;
			}
			immutable little=(e-i)*st<=small;
			static if(write){
				x0=at;
				if(little){
					x1=later.ptr;
					merge(i,m,j,e);
					immutable words=x1-later.ptr;
					x0[0..words]=later[0..words];
					at=x0+words;
				}else{
					x1=at+part.zeros[blocks++]*st;
					merge(i,m,j,e);
					at=x1;
				}
			}else{
				made=[0,0];
				merge(i,m,j,e);
				if(!little) part.zeros~=made[0];
				part.mid+=made[0]+made[1];
			}
			return true;
		},cuts[k],cuts[k+1]);
	}
	if(pieces==1){
		qRoom(2*n);
		qCount(n,n);
		piece!true(0,qOld);
		qFlip(parts[0].mid,0);
		return;
	}
	qCount(n,0);
	qShare(pieces,n,(a,b){ foreach(k;a..b) piece!false(k,null); });
	// Where everything goes. A block can be cut into many pieces: first comes what they have for 0, then what they have for 1.
	size_t pos=0;
	bool known=false;
	size_t open=0;         // the first piece that has a part of the block that is open
	bool begun=false;      // … which is its last one
	void close(size_t to){ // the last piece that has one, which is its first
		size_t[2] at=[pos,pos];
		void each(scope void delegate(ref size_t[2],ref size_t[2]) dg){
			if(begun) dg(parts[open].tail,parts[open].tailAt);
			foreach(k;begun?open+1:open..to+1) dg(parts[k].head,parts[k].headAt);
		}
		each((ref size_t[2] c,ref size_t[2] t){ t[0]=at[0]; at[0]+=c[0]; });
		if(!known){ first=at[0]; known=true; }
		at[1]=at[0];
		each((ref size_t[2] c,ref size_t[2] t){ t[1]=at[1]; at[1]+=c[1]; });
		pos=at[1];
	}
	foreach(k;0..pieces){
		if(cuts[k].a==cuts[k+1].a) continue;
		close(k);
		parts[k].midAt=pos; pos+=parts[k].mid;
		open=k; begun=true;
	}
	qRoom(pos);
	auto dst=qOld;
	qCount(n,pos);
	qShare(pieces,n,(a,b){ foreach(k;a..b) piece!true(k,dst); });
	qFlip(pos,0);
}
// Which bit of a word of `n` bits a component is.
uint qBitOf(I)(I index,long n,uint at=0){
	immutable i=slqIdx(index);
	if(i<0||i>=n) slqIndexFail(i,n,at);
	return cast(uint)i;
}
pragma(inline,true) ulong qFlipOf(uint shift,long n,bool signed){ return signed&&shift+1==n?~((1UL<<shift)-1):1UL<<shift; }
// A gate on a column that has the value v in every row of `mask`: each of
// those rows becomes the row for 0 and the row for 1, and nothing has to
// meet. The other rows get the value v in the column.
void qFresh(Col c,long v,const double[8] m,Col mask){
	if(qOwed) qPay();
	qFullLost();
	qProfile("gate on a fresh qubit");
	c.bit=true;
	immutable s=v&1, k0=2*s, k1=4+2*s;
	immutable zero=m[k0]*m[k0]+m[k0+1]*m[k0+1]>1e-30, one=m[k1]*m[k1]+m[k1+1]*m[k1+1]>1e-30;
	if(mask is null&&zero&&one&&!qGhost&&qFix is null&&(qN0==0||qN0==qN)&&!c.isLive){
		// All rows, each to become two: the second run need not be written,
		// and the qubit needs no place. If it has one, it is 0 in the rows
		// that are there.
		if(qPlaceless(qPart)&&qPart !is c&&qPart.isLive) qStore(qPart);
		immutable n=qN;
		if(c.slot!=size_t.max&&!(c is qConst&&qConstValue==0)){
			auto col=c.v;
			qCount(0,n);
			qChunks(n,(lo,hi){ foreach(i;lo..hi) col[i]=0; });
		}
		if(qN0==0){ qN0=n; qDirty[0]=qDirty[1]; qScale[0]=qScale[1]; }
		// Room for the second run behind the first.
		qGrow(qBuf,qBytes,2*n*qStride*8);
		qScale[1]=qTimes(qScale[0],Amp(m[k1],m[k1+1]));
		qScale[0]=qTimes(qScale[0],Amp(m[k0],m[k0+1]));
		qGhost=true; qN=2*n; qPart=c; qConst=null;
		qDirty[1]=qDirty[0];
		qProfile(null);
		return;
	}
	if(mask !is null) qPlain();
	else qReal();
	if(qPlaceless(qPart)&&qPart !is c&&qPart.isLive) qStore(qPart);
	if(c.slot==size_t.max) qPlace(c);
	immutable wasLive=c.isLive;
	// One run in order is all that the two new runs are made from.
	if(qFix !is null||(qN0&&qN0<qN)) qSettle();
	immutable dirty=qDirty[0]||qDirty[1];
	immutable st=qStride, slot=c.slot, as=qSlots, n0=qN0, n1=qN-qN0;
	immutable ms=mask is null?size_t.max:mask.slot;
	// What is owed to the amplitudes of each run goes into the matrix.
	Amp[2] e0=[qTimes(Amp(m[k0],m[k0+1]),qScale[0]),qTimes(Amp(m[k0],m[k0+1]),qScale[1])];
	Amp[2] e1=[qTimes(Amp(m[k1],m[k1+1]),qScale[0]),qTimes(Amp(m[k1],m[k1+1]),qScale[1])];
	qScale=[Amp(1,0),Amp(1,0)];
	auto key=qKeySlots(null);
	auto r0=qBuf, r1=qBuf+n0*st;
	auto p=qPlan(r0,n0,r1,n1,key);
	qRewrite(p,(k,w,o0,o1){
		auto x0=*o0, x1=*o1;
		void make(const(long)* row,long bit,Amp a){
			if(!(a.re*a.re+a.im*a.im>1e-30)) return;
			auto x=bit?x1:x0;
			if(w){
				qPut(x,row,st);
				x[slot]=bit;
				*cast(Amp*)(x+as)=a;
			}
			if(bit) x1+=st; else x0+=st;
		}
		void row(const(long)* r,int side){
			if(ms!=size_t.max&&!r[ms]){
				auto x=s?x1:x0;
				if(w){ qPut(x,r,st); x[slot]=s; }
				if(s) x1+=st; else x0+=st;
				return;
			}
			immutable a=*cast(const(Amp)*)(r+as);
			make(r,0,qTimes(a,e0[side]));
			make(r,1,qTimes(a,e1[side]));
		}
		qJoin!((side,r){ row(r,side); },(a,b){ row(a,0); row(b,1); })(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
		*o0=x0; *o1=x1;
	});
	qPart=c;
	if(c is qConst) qConst=null;
	// Rows that were out of order still are, and a variable that the column
	// already held has other values now.
	qDirty[]=dirty||wasLive?qLost:QOrder.init;
	qProfile(null);
}
// A gate that is measured at once, on the qubit that the rows are dealt out
// by, when the second run is not in order: the sort of that run applies the
// gate to the rows that meet (see QGated), and what is left to do depends on
// what it found. If every row met its partner, either run is the state after
// the measurement, as it is; rows that the outcome leaves nothing of are then
// dropped. Otherwise the rows of the outcome are written, bucket by bucket:
// the sort counted them.
long qSortedGate(Col c,const double[8] m,const(size_t)[] key,bool owed){
	import std.random : uniform01;
	immutable st=qStride, n0=qN0, n1=qN-qN0, as=qSlots;
	QGated g;
	g.n0=n0; g.as=as; g.slot=c.slot;
	foreach(t;0..2) foreach(side;0..2){
		immutable x=qTimes(qEntry(m,t,side),qScale[side]);
		g.em[2*(2*t+side)]=x.re; g.em[2*(2*t+side)+1]=x.im;
	}
	qRoom(n1); // before the blocks are pointed into
	auto upper=qBuf+n0*st, other=qOld;
	g.r0=qBuf;
	// The rows are dealt into the other block and, in order, go behind the
	// first run. If every row is likely to meet its partner, they stay in
	// the other block instead and are put in order where they are: only a
	// run that is made here, as one that is written lies behind the first
	// run already.
	immutable across=owed&&qPaired;
	auto dst=across?other:upper;
	qProfile("measured gate: sorting, and the gate on rows that meet");
	if(owed){
		immutable f=qLazy.f, fp=qLazy.fp, n=qLazy.n, cs=qLazy.c.slot, ps=c.slot;
		auto base=qBuf;
		qGhost=false; qLazy.on=false;
		// Made once and kept for the deal, behind the first run, or made
		// twice and never written unsorted.
		if(!qFused) g.stage=upper;
		qBucketInto(QProducts(base,st,cs,ps,f,fp,n),n1,dst,key,&g);
	}else qBucketInto(QRows(upper,st),n1,upper,key,&g);
	qDirty[1]=QOrder.init;
	qGatesInSort++;
	if(across) qGatesAcross++;
	immutable o=uniform01()*(g.p0+g.p1)<g.p0?0:1;
	immutable scale=sqrt((g.p0+g.p1)/(o?g.p1:g.p0));
	immutable paired=g.singles==0;
	qPaired=paired;
	if(paired){
		// The run of the outcome is the state.
		if(o&&across) qFlip(n1,0);
		else if(o){
			qProfile("measured gate: taking the amplitudes of the outcome");
			auto base=qBuf;
			qCount(n1,n0);
			qShare(n0,n0,(lo,hi){ foreach(i;lo..hi) *cast(Amp*)(base+i*st+as)=*cast(const(Amp)*)(base+(n0+i)*st+as); });
		}
		qN=qN0=n0;
		qDirty[]=QOrder.init;
		qScale=[Amp(1,0),Amp(1,0)];
		qPart=null; qConst=c; qConstValue=0;
		if((o?g.alive1:g.alive0)<g.pairs){
			qProfile("measured gate: writing the rows of the outcome");
			qCompact();
		}else qGatesSettled++;
		qScale=[Amp(scale,0),Amp(1,0)];
		qProfile(null);
		return o;
	}
	if(across){
		// Not so after all: the second run goes back behind the first.
		qProfile("measured gate: writing the rows of the outcome");
		qCount(n1,n1);
		qShare(n1,n1,(lo,hi){ upper[lo*st..hi*st]=other[lo*st..hi*st]; });
	}
	// The rows that the outcome leaves: of two that met the row of the
	// outcome's run, as it is, and of a row without partner what the gate
	// makes of it.
	immutable slot=c.slot, buckets=g.start.length-1;
	auto r0=qBuf, r1=upper;
	immutable q0=2*(2*o), q1=2*(2*o+1);
	auto em=g.em;
	auto at=new size_t[buckets+1];
	foreach(bk;0..buckets) at[bk+1]=at[bk]+g.counts[4*bk+2+o];
	immutable total=at[buckets];
	qRoom(total);
	auto to=qOld;
	immutable past=st<=64&&qPast(total);
	// The first bucket that starts at this row of the second run or after it.
	size_t firstFrom(size_t row){
		size_t lo=0, hi=buckets;
		while(lo<hi){
			immutable mid=(lo+hi)/2;
			if(g.start[mid]<row) lo=mid+1; else hi=mid;
		}
		return lo;
	}
	qProfile("measured gate: writing the rows of the outcome");
	qCount(n0+n1,total);
	qShare(n1,n0+n1,(lo,hi){
		immutable from=firstFrom(lo), end=hi==n1?buckets:firstFrom(hi);
		if(from>=end) return;
		// Copies, which the loop keeps in registers. The buckets of a share
		// follow one another in both runs: one walk does them all.
		immutable ws=st, wa=as, sl=slot, single=key.length==1, ks=key[0];
		immutable e0r=em[q0], e0i=em[q0+1], e1r=em[q1], e1i=em[q1+1];
		const kk=key;
		QOut w=void;
		w.at=to+at[from]*ws; w.st=ws; w.held=0; w.past=past;
		pragma(inline,true) void make(const(long)* row,double re,double im){
			if(!(re*re+im*im>1e-30)) return;
			auto x=w.next();
			qPut(x,row,ws);
			if(sl!=size_t.max) x[sl]=0;
			(cast(double*)(x+wa))[0]=re; (cast(double*)(x+wa))[1]=im;
			w.put();
		}
		pragma(inline,true) void alone(const(long)* row,double er,double ei){
			immutable z=*cast(const(Amp)*)(row+wa);
			make(row,z.re*er-z.im*ei,z.re*ei+z.im*er);
		}
		size_t i=g.first[from], j=g.start[from];
		immutable iEnd=g.first[end], jEnd=g.start[end];
		while(i<iEnd&&j<jEnd){
			auto a=r0+i*ws, b=r1+j*ws;
			int c;
			if(single){ immutable ka=cast(ulong)a[ks], kb=cast(ulong)b[ks]; c=ka<kb?-1:ka>kb?1:0; }
			else c=qCmp(a,b,kk);
			if(c<0){ alone(a,e0r,e0i); i++; }
			else if(c>0){ alone(b,e1r,e1i); j++; }
			else{ immutable z=*cast(const(Amp)*)((o?b:a)+wa); make(a,z.re,z.im); i++; j++; }
		}
		for(;i<iEnd;i++) alone(r0+i*ws,e0r,e0i);
		for(;j<jEnd;j++) alone(r1+j*ws,e1r,e1i);
		w.flush();
	});
	qFlip(total,0);
	qScale=[Amp(scale,0),Amp(1,0)];
	qPart=null; qConst=c; qConstValue=0;
	qProfile(null);
	return o;
}
// A gate on a 0/1 column that is measured at once: the rows meet as for the
// gate, but of what a pair or a single row becomes only the row for the
// outcome is written, so the state never grows.
long qGateMeasure(Col c,long tm,const double[8] m,Col mask){
	import std.random : uniform01;
	if(mask !is null) slqFail("measurement under a quantum condition");
	if(tm!=1) slqFail("gate on one bit of a wider value");
	if(qOwed) qPay();
	qFullLost();
	c.bit=true;
	qProfile("measured gate: bringing rows together");
	if(qGhost&&!qLazy.on&&c is qPart){
		// Every row meets the one that it was made with: what the gate makes
		// of the two factors is the factor of the row that is left.
		immutable g0=Amp(m[0]*qScale[0].re-m[1]*qScale[0].im+m[2]*qScale[1].re-m[3]*qScale[1].im,
		                 m[0]*qScale[0].im+m[1]*qScale[0].re+m[2]*qScale[1].im+m[3]*qScale[1].re);
		immutable g1=Amp(m[4]*qScale[0].re-m[5]*qScale[0].im+m[6]*qScale[1].re-m[7]*qScale[1].im,
		                 m[4]*qScale[0].im+m[5]*qScale[0].re+m[6]*qScale[1].im+m[7]*qScale[1].re);
		immutable w0=g0.re*g0.re+g0.im*g0.im, w1=g1.re*g1.re+g1.im*g1.im;
		immutable o=uniform01()*(w0+w1)<w0?0:1;
		immutable f=sqrt((w0+w1)/(o?w1:w0));
		qScale[0]=Amp((o?g1.re:g0.re)*f,(o?g1.im:g0.im)*f);
		qScale[1]=Amp(1,0);
		qGhost=false; qN=qN0; qPart=null; qDirty[1]=QOrder.init;
		qConst=c; qConstValue=0;
		qProfile(null);
		return o;
	}
	if(qBuckets&&c is qPart&&qFix is null&&!qDirty[0]&&qN-qN0>qBucketRows){
		// The second run has yet to be put in order, or to be made at all:
		// the gate is applied while it is.
		immutable owed=qGhost&&qLazy.on&&qLazy.c.isLive;
		if(owed||(!qGhost&&qDirty[1])){
			auto sortKey=qKeySlots(c);
			if(sortKey.length) return qSortedGate(c,m,sortKey,owed);
		}
	}
	qSplitBy(c);
	// What is owed to the amplitudes of each run goes into the matrix.
	double[8] em;
	foreach(t;0..2) foreach(side;0..2){
		immutable x=qTimes(qEntry(m,t,side),qScale[side]);
		em[2*(2*t+side)]=x.re; em[2*(2*t+side)+1]=x.im;
	}
	immutable st=qStride, slot=c.slot, as=qSlots, n0=qN0, n1=qN-qN0, n=qN;
	auto key=qKeySlots(c);
	auto r0=qBuf, r1=qBuf+n0*st;
	auto p=qPlan(r0,n0,r1,n1,key);
	immutable pieces=p.pieces;
	// What each piece adds to the probabilities of the two outcomes, and how
	// many rows each outcome would leave of it.
	qProfile("measured gate: probabilities");
	const mat=QMatrix!4(em);
	auto sums=new double[2*pieces];
	auto left=new size_t[2*pieces];
	qCount(n,0);
	qShare(pieces,n,(lo,hi){
		foreach(k;lo..hi){
			double s0=0, s1=0;
			size_t c0=0, c1=0;
			void add(Lanes!4 z){
				z=z*z;
				immutable w0=z.array[0]+z.array[1], w1=z.array[2]+z.array[3];
				s0+=w0; s1+=w1;
				if(w0>1e-30) c0++;
				if(w1>1e-30) c1++;
			}
			qJoin!((side,row){ add(mat.of(side,*cast(const(Amp)*)(row+as))); },
			       (a,b){ add(mat.of(*cast(const(Amp)*)(a+as),*cast(const(Amp)*)(b+as))); })(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
			sums[2*k]=s0; sums[2*k+1]=s1; left[2*k]=c0; left[2*k+1]=c1;
		}
	});
	double p0=0, p1=0;
	foreach(k;0..pieces){ p0+=sums[2*k]; p1+=sums[2*k+1]; }
	immutable o=uniform01()*(p0+p1)<p0?0:1;
	immutable scale=sqrt((p0+p1)/(o?p1:p0));
	qProfile("measured gate: writing the rows of the outcome");
	auto at=new size_t[pieces+1];
	foreach(k;0..pieces) at[k+1]=at[k]+left[2*k+o];
	immutable total=at[pieces];
	qRoom(total);
	auto dst=qOld;
	const row1=QMatrix!2(em,cast(size_t)o); // the row of the matrix that makes the outcome
	immutable past=st<=64&&qPast(total);
	qCount(n,total);
	qShare(pieces,n,(lo,hi){
		// The pieces of a thread follow one another, and so do their rows.
		QOut o=void;
		o.at=dst+at[lo]*st; o.st=st; o.held=0; o.past=past;
		scope(exit) o.flush();
		foreach(k;lo..hi){
			void make(const(long)* row,double re,double im){
				if(!(re*re+im*im>1e-30)) return;
				auto x=o.next();
				qPut(x,row,st);
				// The variable is gone: a column that it has is left at 0 for the next one.
				if(slot!=size_t.max) x[slot]=0;
				(cast(double*)(x+as))[0]=re; (cast(double*)(x+as))[1]=im;
				o.put();
			}
			qJoin!((side,row){
				immutable z=row1.of(side,*cast(const(Amp)*)(row+as));
				make(row,z.array[0],z.array[1]);
			},(a,b){
				immutable z=row1.of(*cast(const(Amp)*)(a+as),*cast(const(Amp)*)(b+as));
				make(a,z.array[0],z.array[1]);
			})(r0+p.b0[k]*st,p.b0[k+1]-p.b0[k],r1+p.b1[k]*st,p.b1[k+1]-p.b1[k],st,key);
		}
	});
	qFlip(total,0);
	// Making the norm one again is a factor.
	qScale=[Amp(scale,0),Amp(1,0)];
	qPart=null; qConst=c; qConstValue=0;
	qProfile(null);
	return o;
}
// The same for a qubit that has the value v in every row: nothing changes
// but, possibly, the phase of the whole state, which is a factor.
long qFreshMeasure(long v,const double[8] m){
	import std.random : uniform01;
	immutable s=v&1;
	immutable p0=m[2*s]*m[2*s]+m[2*s+1]*m[2*s+1], p1=m[4+2*s]*m[4+2*s]+m[4+2*s+1]*m[4+2*s+1];
	immutable o=uniform01()*(p0+p1)<p0?0:1;
	immutable k=2*(2*o+s);
	immutable norm=sqrt(o?p1:p0), f=Amp(m[k]/norm,m[k+1]/norm);
	qScale[0]=qTimes(qScale[0],f); qScale[1]=qTimes(qScale[1],f);
	return o;
}
// A variable was dropped: no two rows may have become the same basis state.
// In order, two such rows are neighbours in a run or meet between the runs.
void qCheckDistinct(){
	import core.atomic : atomicLoad, atomicStore;
	if(qOwed) qPay();
	immutable n=qN;
	if(n<2){ qLoose=false; return; }
	if(qPhantom) return;
	qProfile("checks after forget");
	qSettle();
	immutable st=qStride, n0=qN0, n1=n-n0;
	// Rows of different runs differ in the qubit that they are dealt out by, if it is a variable still.
	immutable dealt=qPart !is null&&qPart.isLive;
	auto key=qKeySlots(dealt?qPart:null);
	auto base=qBuf;
	shared bool clash=false;
	qCount(n,0);
	qChunks(n,(lo,hi){
		foreach(i;lo..hi) if(i+1<n&&i+1!=n0&&qCmp(base+i*st,base+(i+1)*st,key)==0){ atomicStore(clash,true); break; }
	});
	if(n0&&n1&&!dealt&&!atomicLoad(clash)){
		auto p=qPlan(base,n0,base+n0*st,n1,key);
		qCount(n,0);
		qShare(p.pieces,n,(lo,hi){
			foreach(k;lo..hi) qJoin!((side,row){},(a,b){ atomicStore(clash,true); })(base+p.b0[k]*st,p.b0[k+1]-p.b0[k],base+(n0+p.b1[k])*st,p.b1[k+1]-p.b1[k],st,key);
		});
	}
	qProfile(null);
	if(atomicLoad(clash)){
		if(!qProjecting) slqFail("bad forget");
		qKeepLargest();
	}
	qLoose=false;
}
long slqRev(long v,int n){ ulong r=0; foreach(i;0..n) if((v>>i)&1) r|=1UL<<(n-1-i); return cast(long)r; }
// ---- `dump` ----
// The quantum values that the variables have, by the numbers that they are
// printed with: a column, or one bit of a column whose words are several.
struct QRef{ Col c; int bit; }
__gshared QRef[] qRefs;
enum QAs{ signed, unsigned, kept } // how a word stands for a number (`kept`: see `slqWideOf`)
__gshared QAs[] qRefAs;
__gshared size_t[QRef] qRefOf;
__gshared QRef[QRef] qSame;   // a value that is held twice -> the one that it is printed as
__gshared QRef[]* qLeaves;    // the references are collected, not printed
__gshared bool[void*] qShown; // the columns that belong to a variable that was printed
struct QBit{ Col c; int bit; }
void qPutRef(QBit q,int,QAs how){ qPutRef(q.c,q.bit,how); }
void qPutRef(QS q,int bit,QAs how){ qPutRef(q.c,bit,how); }
void qPutRef(QU q,int bit,QAs how){ qPutRef(q.c,bit,how); }
void qPutRef(Col c,int bit,QAs how){
	import std.conv : text;
	auto r=QRef(c,bit);
	if(qLeaves){ *qLeaves~=r; return; }
	for(;;){
		qShown[cast(void*)r.c]=true;
		auto o=r in qSame;
		if(!o) break;
		r=*o;
	}
	auto k=r in qRefOf;
	if(!k){ qRefOf[r]=qRefs.length; qRefs~=r; qRefAs~=how; k=r in qRefOf; }
	slqPut(text("ref(",*k,")"));
}
// What `outer` prints is what `inner` prints, held in other columns.
void qAlias(scope void delegate() inner,scope void delegate() outer){
	QRef[] a, b;
	immutable mark=slqBuf.length;
	qLeaves=&a; inner();
	qLeaves=&b; outer();
	qLeaves=null;
	slqBuf.length=mark; slqBuf.assumeSafeAppend();
	if(a.length==b.length) foreach(i,x;b) if(x!=a[i]&&x !in qSame&&a[i] !in qSame) qSame[x]=a[i];
}
void qShow(R)(R q){ qEach(q,(Col c){ qShown[cast(void*)c]=true; }); }
// (Of what a call is given, on a line of its own.)
void qSayStart(){ qPlain(); qRefs=null; qRefAs=null; qRefOf=null; qShown=null; qSame=null; }
// Whether there is a state to print (no basis state may get here), and what
// the variables have is kept for after it: they give the state its numbers.
bool qDumpStart(){
	if(!qN) return false;
	qPlain();
	qRefs=null; qRefAs=null; qRefOf=null; qShown=null; qSame=null;
	slqFrameNow=size_t.max;
	slqFlush();
	slqCapture=true;
	slqBuf.length=0; slqBuf.assumeSafeAppend();
	return true;
}
void qDumpEnd(){
	import std.format : format;
	import std.math : signbit, hypot;
	import std.algorithm : sort, max;
	import std.uni : byGrapheme;
	auto vars=slqBuf.idup;
	slqCapture=false; slqBuf.length=0; slqBuf.assumeSafeAppend();
	// What no variable has: a value on its way to where it is used.
	foreach(c;qKey) if(cast(void*)c !in qShown&&!c.asked){ qRefs~=QRef(c,-1); qRefAs~=QAs.signed; }
	immutable n=qPoisoned?0:qN, m=qRefs.length;
	auto vals=new long[n*m];
	foreach(j,r;qRefs){
		auto v=qRead(r.c);
		foreach(i;0..n) vals[i*m+j]=r.bit<0?v[i]:(v[i]>>r.bit)&1;
	}
	int cmp(size_t a,size_t b){
		foreach(j,r;qRefs){
			immutable x=vals[a*m+j], y=vals[b*m+j];
			if(x!=y) final switch(qRefAs[j]){
				case QAs.signed: return x<y?-1:1;
				case QAs.unsigned: return cast(ulong)x<cast(ulong)y?-1:1;
				case QAs.kept: return slqWideOf(x)<slqWideOf(y)?-1:1;
			}
		}
		return 0;
	}
	auto order=new size_t[n];
	foreach(i,ref o;order) o=i;
	order.sort!((a,b)=>cmp(a,b)<0);
	// (Rows that nothing tells apart any more are one basis state.)
	size_t[] rows; Amp[] amps;
	foreach(i;order){
		if(rows.length&&cmp(rows[$-1],i)==0){ amps[$-1].re+=qA[i].re; amps[$-1].im+=qA[i].im; }
		else{ rows~=i; amps~=Amp(0.0+qA[i].re,0.0+qA[i].im); }
	}
	size_t kept=0;
	foreach(k;0..rows.length) if(hypot(amps[k].re,amps[k].im)>1e-15){ rows[kept]=rows[k]; amps[kept]=amps[k]; kept++; }
	string[] heads;
	size_t width=0;
	foreach(k;0..kept){
		heads~=format("(%s%s%si)·",amps[k].re,signbit(amps[k].im)?"":"+",amps[k].im);
		width=max(width,heads[$-1].length);
	}
	static string low(size_t k){
		string r;
		foreach(c;format("%s",k)) r~="₀₁₂₃₄₅₆₇₈₉"[(c-'0')*3..(c-'0')*3+3];
		return r;
	}
	slqPut("/────────\nQUANTUM STATE\n");
	foreach(k;0..kept){
		if(k) slqPut("\n+"); else if(kept>1) putchar(' ');
		foreach(_;heads[k].length..width) putchar(' ');
		slqPut(heads[k]);
		if(!m) slqPut("|⟩");
		foreach(j,r;qRefs){
			if(j) slqPut("⊗");
			immutable x=vals[rows[k]*m+j];
			slqPut("|"); slqPut(qRefAs[j]==QAs.kept?slqWideOf(x).toString():qRefAs[j]==QAs.unsigned?format("%s",cast(ulong)x):format("%s",x)); slqPut("⟩"~low(j));
		}
	}
	slqPut("\n\nVARIABLES\n"); slqPut(vars); slqPut("────────/\n");
	slqFlush();
}
// How states are printed (`--style`, `--coords`, `--top`): the simulator's options.
__gshared bool qFmtCompact, qFmtCartesian, qFmtTop;
__gshared size_t qFmtTerms;
// The rows in the order of the values: `less` says whether that of one row comes before that of another.
// (None of this is a template over the type of the values. It would be
// compiled for each program then, and so would all that it uses of the
// library, which took most of the time that building a small program takes.)
size_t[] qInOrder(scope bool delegate(size_t,size_t) less){
	import std.algorithm : sort;
	auto order=new size_t[qN];
	foreach(i,ref o;order) o=i;
	order.sort!((a,b)=>less(a,b));
	return order;
}
// Prints the state of a value given per row, in the layout of `silq --run`:
// one term per line, sorted by value, as sign, sqrt of the probability, the
// phase if any term has one, and the basis state. (`show` prints the value in a row.)
void qPrintState(scope void delegate(size_t) show,scope bool delegate(size_t,size_t) less){
	import std.format : format;
	import std.algorithm : sort, SwapStrategy;
	if(!qN){ cputchar('0'); return; }
	qPlain();
	auto order=qInOrder(less);
	// The arithmetic of the simulator, to the last bit, as that decides whether
	// an angle of nothing is printed as 0.0000000 or as -0.0000000: π with the
	// precision of `real` beside angles that are doubles (so a negative real
	// amplitude has the angle π as a double minus π: -1.2e-16), the functions
	// of std.math, and amplitudes that have gone through a sum, in which a
	// zero has no minus sign.
	static import std.math;
	alias pi=std.math.PI;
	static double argNorm(double a){ if(a<=-pi) a+=2*pi; else if(a>pi) a-=2*pi; return a; }
	static bool argClose(double a,double b){ immutable double d=argNorm(a-b); return std.math.abs(d)<1e-6||std.math.abs(d-2*pi)<1e-6; }
	static double absOf(Amp a){ return std.math.hypot(0.0+a.re,0.0+a.im); }
	static double argOf(Amp a){ return std.math.atan2(0.0+a.im,0.0+a.re); }
	immutable double arg1=argNorm(0.0+pi);
	bool anyArg=false;
	double maxAbs=0;
	foreach(i;order){
		immutable a=absOf(qA[i]);
		if(a>maxAbs) maxAbs=a;
		immutable th=argOf(qA[i]);
		if(!(argClose(0.0,th)||argClose(arg1,th))) anyArg=true;
	}
	double scale=1.0;
	string suffix="";
	immutable maxSq=maxAbs*maxAbs;
	if(maxSq>0.0){
		immutable ex=cast(int)std.math.floor(-std.math.log10(maxSq));
		if(ex>0){ scale=std.math.pow(10.0,ex); suffix=format("e-%s",ex); }
	}
	// (What the terms have in common is taken from all of them, also if only the largest are printed.)
	bool truncated=false;
	if(qFmtTop){
		order.sort!((a,b)=>absOf(qA[a])>absOf(qA[b]),SwapStrategy.stable);
		if(qFmtTerms<order.length){ order=order[0..qFmtTerms]; truncated=true; }
	}
	void put(string s){ fwrite(s.ptr,1,s.length,stdout); }
	void pad(size_t count){ foreach(_;0..count) cputchar(' '); }
	string basis(size_t i){
		slqCapture=true; show(i); slqCapture=false;
		auto r="|"~slqBuf.idup~"⟩";
		slqBuf.length=0; slqBuf.assumeSafeAppend();
		return r;
	}
	string[] c1,c2,c3;
	if(qFmtCartesian) foreach(k,i;order){
		immutable re=0.0+qA[i].re, im=0.0+qA[i].im;
		c1~=format("%s(%s%s%si)",k?"+":" ",re,std.math.signbit(im)?"":"+",im);
		c2~="";
		c3~=basis(i);
	}else foreach(k,i;order){
		immutable double r=absOf(qA[i]);
		double va=argNorm(argOf(qA[i]));
		bool neg=false;
		if(va>pi/2+1e-15){ neg=true; va-=pi; }
		else if(va<=-pi/2+1e-15){ neg=true; va+=pi; }
		if(!anyArg&&std.math.abs(va)<1e-5) va=0;
		c1~=(neg?"-":k==0?" ":"+")~format("√%.07f%s",(r*r)*scale,suffix);
		c2~=anyArg?format("%.7f",va):"";
		c3~=basis(i);
	}
	if(qFmtCompact){
		foreach(k;0..c1.length){
			put(k==0&&c1[k][0]==' '?null:c1[k][0..1]);
			put(c2[k].length?"("~c1[k][1..$]~"∠"~c2[k]~")":c1[k][1..$]);
			put("·"); put(c3[k]);
		}
		if(truncated) put(c1.length?"+⋯":"⋯");
		return;
	}
	foreach(ref c;c3) c=" · "~c;
	size_t w1,w2,w3;
	foreach(k;0..c1.length){
		if(c1[k].length>w1) w1=c1[k].length;
		if(c2[k].length>w2) w2=c2[k].length;
		if(c3[k].length>w3) w3=c3[k].length;
	}
	foreach(k;0..c1.length){
		pad(w1-c1[k].length); put(c1[k]);
		if(w2>0){ put("∠"); pad(w2-c2[k].length); put(c2[k]); }
		put(c3[k]); pad(w3-c3[k].length);
		if(k+1<c1.length) cputchar('\n');
	}
	if(truncated) put(c1.length?"\n+⋯":"⋯");
}
EOD";
// What a program has beside the runtime if it is built for `--print-format=json-stream`: an event a line.
immutable string jsonRuntime=q"EOD
void slqJson(double x){
	import std.format : format;
	import std.math : isFinite;
	import std.algorithm : canFind;
	if(!isFinite(x)){ slqPut("null"); return; }
	auto s=format("%.18g",x);
	slqPut(s.canFind('.')||s.canFind('e')?s:s~".0");
}
void slqJson(Z x){
	immutable small=Z(long.min)<=x&&x<=Z(long.max);
	auto s=x.toString();
	slqPut(small?s:'"'~s~'"');
}
void slqJson(Q x){ slqPut(`{"d":"`~x.den.toString()~`","n":"`~x.num.toString()~`","type":"rational"}`); }
// (A real number that is still exact is written as an integer if it is one: whether it was made as a fraction is not kept.)
void slqJson(R x){ if(x.flt) slqJson(x.f); else if(x.q.den==Z(1)) slqJson(x.q.num); else slqJson(x.q); }
void slqJson(X x){
	if(!x.cx){ slqJson(x.r); return; }
	slqPut(`{"im":`); slqJson(x.im); slqPut(`,"re":`); slqJson(x.re); slqPut(`,"type":"complex"}`);
}
void slqJsonState(size_t values,scope void delegate(size_t) show,scope bool delegate(size_t,size_t) less){
	import std.algorithm : max;
	slqPut(`{"entries":[`);
	real total=0;
	qPlain();
	// (A classical value is the same in every row.)
	foreach(k,i;values<qN?[size_t(0)]:qInOrder(less)){
		immutable double re=0.0+qA[i].re, im=0.0+qA[i].im;
		total+=re*re+im*im;
		slqPut(k?`,{"amplitude":[`:`{"amplitude":[`); slqJson(re); slqPut(","); slqJson(im); slqPut(`],"basis_state":`);
		show(i); slqPut("}");
	}
	slqPut(`],"error_probability":`); slqJson(qProjecting?max(0.0,cast(double)(1.0L-total)):0.0); slqPut(`,"event":"finished"}`);
}
EOD";

// What the build baked in: the Silq library directory and the D compiler of
// the Silq checkout slq2d was compiled with (see the Makefile).
immutable string[] buildConfig=import("slq2d_config.txt").splitLines;
enum defaultLibrary=buildConfig[0];
enum defaultCompiler=buildConfig.length>1?buildConfig[1]:"ldmd2";

immutable string usage=`Silq to D compiler and runner
Usage: slq2d [OPTION]... [FILE]...

Translates Silq to D, builds the result with the D compiler of the Silq
checkout slq2d was built with, and runs it. The options of the Silq simulator
mean what they mean there; without any of the --run options the main function
of FILE is run.

--run                 run the main function (the default)
--run-on=exp          run the main function on the argument given by exp
--run-on-each=exp     run the main function on each element of exp
--run=exp             run expression exp; FILEs, if any, are imported
--and-run=exp         run one more expression in the same program; may be repeated
--main-function=name  the function to call main (default: main)
--root=name           also compile function name, without running it; may be repeated
--repeat=n            repeat the run n times
--seed=n              use a fixed random seed (not the outcomes silq gives for it)
--check               have the frontend check what it made of each function of FILE
--project-forget      'forget(x=v)' keeps the basis states where that is so, and
                      the probability of the others is printed after the result

--fmt=style-coords    how quantum states are printed: both of the next two
--style=style         compact, or pretty (default: a term per line)
--coords=coords       amplitudes: cartesian, or polar (default)
--top[=k]             the terms with the largest amplitudes first [only k]
--print-format=format what a run prints: pretty (default), or json-stream
                      (JSON, an event per line)

--emit-d[=file]       print the D program, or write it to file, instead of running it
                      (with nothing to run, only --roots, it has no main: it
                      is a module for a program that has one)
--exe=file            build the program as file instead of running it
--dc=cmd              D compiler (default: $DC, else the one slq2d was built with)
--dflags=flags        flags for building the D program (default: -O3 -mcpu=native,
                      which is optimized, for this machine's processor, and
                      keeps bounds checks and assertions; on x86 they come
                      after -disable-slp-vectorization, as LLVM makes wrong
                      code in that pass)
--yolo                build without those checks: -O3 -release -boundscheck=off
                      -mcpu=native. A program that would have failed one of
                      them does something undefined instead.
--no-cache            build the program even if the same one was built before
--clear-cache         remove every build from the cache first (see below)
--threads=n           threads for large superpositions (default: one per CPU)
--parallel-rows=n     state size from which threads are used (default: 4096)

--library=dir         Silq library directory
--inference-limit=n   use at most n iterations for inferring fixed points
--error-json[=file]   print diagnostics in json format
--stdin               read the file from the standard input
--stdin-as=name       the same, with the name that messages give it
--summarize=[key,...] print these of each function and run nothing (name,
                      arg-arity, ret-arity)
--compile[=name]      print Silq's HQIR of the functions, or of one, and run nothing
--output=file         where to (default: the standard output)
--lsp                 run as Silq's language server
--help                display this help and exit

Builds are kept in $SLQ2D_CACHE (default: $XDG_CACHE_HOME/slq2d, else
~/.cache/slq2d), named by a hash of what they were built from: the D program
that the Silq files were translated to, the flags and the compiler. The files
are read and translated on every run, so a build is found there only if they
still mean the same program. A build makes room: programs that were not run
for 30 days go, and all but the 200 that were run last; so does what every
program of one slq2d, compiler and set of flags shares, 30 days after the last
program was built with it, and all but the 4 used last.

Recognized file extensions: *.slq
`;

// The driver's error handler: it prints as the simulator's does, in colours on
// a terminal, except while what the frontend says is collected, to be said
// when the program gets to what it was said about.
final class DriverHandler: FormattingErrorHandler{
	string* capture;
	bool coloured;
	this(){ import util.terminal: isATTy; coloured=isATTy(stderr); }
protected:
	override void highlight(int column,int ntabs,string rep){
		if(capture||!coloured) return VerboseErrorHandler.highlight(column,ntabs,rep);
		super.highlight(column,ntabs,rep);
	}
	override void write(ErrorType ty,string source,int line,int column,string error){
		if(!capture&&!coloured) return VerboseErrorHandler.write(ty,source,line,column,error);
		if(!capture) return super.write(ty,source,line,column,error);
		string kind;
		final switch(ty){
			case ErrorType.error,ErrorType.run_error: kind="error: "; break;
			case ErrorType.warning: kind="warning: "; break;
			case ErrorType.note: kind="note: "; break;
			case ErrorType.message: kind=""; break;
		}
		*capture~=text(source,':',line,':',column,": ",kind,error,"\n");
	}
	override void display(string line){
		if(!capture) return super.display(line);
		*capture~=line~"\n";
	}
	override void writeIndent(int column,int ntabs){
		if(!capture) return super.writeIndent(column,ntabs);
		foreach(i;0..ntabs) *capture~="\t";
		foreach(i;0..column-ntabs*getTabsize()) *capture~=" ";
	}
	override void writeUnderline(string rep,int column){
		if(!capture) return super.writeUnderline(rep,column);
		import std.utf: byChar;
		auto n=rep.byChar.countUntil('\n');
		if(n>=0) rep=rep[0..n];
		*capture~=underlineArrow;
		foreach(i;0..displayWidth(rep,getTabsize(),column)-1) *capture~=underlineStroke;
		*capture~="\n";
	}
}
__gshared DriverHandler driverHandler;
// Renders a run-time error the way the interpreter's error handler prints it.
final class RenderHandler: VerboseErrorHandler{
	string buf;
protected:
	override void write(ErrorType ty,string source,int line,int column,string error){
		buf~=text(source,':',line,':',column,": error: ",error,"\n");
	}
	override void display(string line){ buf~=line~"\n"; }
	override void writeIndent(int column,int ntabs){
		foreach(i;0..ntabs) buf~="\t";
		foreach(i;0..column-ntabs*getTabsize()) buf~=" ";
	}
	override void writeUnderline(string rep,int column){
		import std.utf: byChar;
		auto n=rep.byChar.countUntil('\n');
		if(n>=0) rep=rep[0..n];
		buf~=underlineArrow;
		foreach(i;0..displayWidth(rep,getTabsize(),column)-1) buf~=underlineStroke;
		buf~="\n";
	}
}
string renderError(string message,Location loc){
	auto h=new RenderHandler;
	h.run_error(message,loc);
	return h.buf.length?h.buf:"error: "~message~"\n";
}
string dString(string s){ return format("%(%s%)",[s]); }

struct Cli{
	string runExp, runOn, runOnEach;
	string[] andRun, roots, programArgs;
	string mainFunction="main";
	bool emit; string emitPath;
	string exePath, dc, dflags="-O3 -mcpu=native", library, jsonOut;
	bool noCache, clearCache;
	bool projectForget; // --project-forget: `forget(x=v)` keeps the basis states where that is so
	bool trace; // --trace: every statement prints the state and itself before it runs
	bool json; // --print-format=json-stream: what is printed is an event a line
	bool useStdin; string stdinName="stdin"; // --stdin, --stdin-as=name: the file comes from the standard input
	string[] summary; // --summarize=[…]: what to say of each function instead of running anything
	bool compile; string compileFunction, output; // --compile[=name], --output=file: the frontend's HQIR instead of running anything
	bool languageServer; // --lsp
	bool check; // --check: the frontend looks over what it made of each function, as in the simulator
}

// What code built for "this processor" depends on, for the names in the
// cache: a home directory can be shared by machines with other processors,
// and a program with instructions that one of them lacks dies there. On Linux
// the processor's name and feature flags; elsewhere what the compiler calls it.
string hostProcessor(string dc){
	import std.file, std.process, std.string : lineSplitter, startsWith, strip;
	string found;
	try{
		if(exists("/proc/cpuinfo")){
			bool name, features;
			foreach(line;(cast(string)read("/proc/cpuinfo")).lineSplitter){
				if(!name&&line.startsWith("model name")){ found~=line~"\n"; name=true; }
				if(!features&&(line.startsWith("flags")||line.startsWith("Features"))){ found~=line~"\n"; features=true; }
				if(name&&features) break;
			}
		}
		if(!found.length){
			auto r=execute([dc,"--version"]);
			if(r.status==0) foreach(line;r.output.lineSplitter) if(line.strip.startsWith("Host CPU")) found=line.strip.idup;
		}
	}catch(Exception){}
	return found;
}
// Where builds are kept. A variable that is set but empty counts as not set.
string cacheDirectory(){
	import std.file: tempDir;
	import std.path: buildPath;
	import std.process: environment;
	static string env(string name){ auto v=environment.get(name,""); return v.length?v:null; }
	if(auto d=env("SLQ2D_CACHE")) return d;
	if(auto d=env("XDG_CACHE_HOME")) return buildPath(d,"slq2d");
	auto home=env("HOME");
	return buildPath(home?home:tempDir(),".cache","slq2d");
}
// What slq2d keeps in its cache, told by the name: a program under the hash
// of what it was built from, the runtime of generated programs in a directory
// `rt-` and the hash of what that was built from, and while one of them is
// built, files and a directory with the number of the process after the hash.
// Nothing else in that directory is ever touched, whatever $SLQ2D_CACHE names.
enum Kept{ no, program, runtime, unfinished }
Kept keptAs(string name,bool isDir){
	static bool hash(string s){ return s.length==40&&s.all!(c=>(c>='0'&&c<='9')||(c>='A'&&c<='F')); }
	static bool number(string s){ return s.length&&s.all!(c=>c>='0'&&c<='9'); }
	if(isDir){
		if(!name.startsWith("rt-")) return Kept.no;
		auto rest=name[3..$];
		if(hash(rest)) return Kept.runtime;
		return rest.length>41&&hash(rest[0..40])&&rest[40]=='.'&&number(rest[41..$])?Kept.unfinished:Kept.no;
	}
	if(hash(name)) return Kept.program;
	if(name.length>41&&hash(name[0..40])&&name[40]=='.'){
		auto rest=name[41..$];
		foreach(ext;[".tmp.o",".tmp",".d",".o"]) if(rest.endsWith(ext)) return number(rest[0..$-ext.length])?Kept.unfinished:Kept.no;
	}
	return Kept.no;
}
struct CacheEntry{
	string path;
	Kept kind;
	import std.datetime.systime: SysTime;
	SysTime used; // a program: when it was run last; a runtime: when a program was built with it last
	ulong bytes;
}
// What is in the cache. A symbolic link is not followed and not listed.
CacheEntry[] cacheEntries(string base){
	import std.file, std.path: baseName;
	CacheEntry[] r;
	try{
		if(!exists(base)||!isDir(base)) return r;
		foreach(e;dirEntries(base,SpanMode.shallow,false)){
			try{
				if(e.isSymlink) continue;
				auto kind=keptAs(baseName(e.name),e.isDir);
				if(kind==Kept.no) continue;
				ulong bytes=0;
				if(e.isDir){ foreach(f;dirEntries(e.name,SpanMode.shallow,false)) if(!f.isSymlink&&f.isFile) bytes+=f.size; }
				else bytes=e.size;
				r~=CacheEntry(e.name,kind,e.timeLastModified,bytes);
			}catch(Exception){} // gone meanwhile: another slq2d is cleaning too
		}
	}catch(Exception){}
	return r;
}
bool discardEntry(ref CacheEntry e){
	import std.file;
	try{
		if(e.kind==Kept.program||!isDir(e.path)) remove(e.path);
		else rmdirRecurse(e.path);
		return true;
	}catch(Exception){ return false; }
}
// How much is kept: see the usage text.
enum cachePrograms=200, cacheRuntimes=4;
// Makes room in the cache, for `adding` more programs: called when something
// is built, so the cache of somebody who only runs what is there stays as it is.
void cleanCache(string base,size_t adding){
	import std.datetime: days, hours;
	import std.datetime.systime: Clock;
	auto now=Clock.currTime();
	auto entries=cacheEntries(base);
	// Newest first. A program or a runtime that another slq2d is using right now
	// was marked as used when that began, so it is among the first.
	entries.sort!((a,b)=>a.used>b.used);
	size_t programs, runtimes;
	foreach(ref e;entries){
		auto age=now-e.used;
		final switch(e.kind){
			case Kept.no: break;
			case Kept.program: if(++programs+adding>cachePrograms||age>30.days) discardEntry(e); break;
			// Never one that a build may be reading: the runtime takes a few seconds to build.
			case Kept.runtime: if((++runtimes>cacheRuntimes||age>30.days)&&age>1.hours) discardEntry(e); break;
			// What a build left behind when it was interrupted; a build in progress is younger.
			case Kept.unfinished: if(age>1.hours) discardEntry(e); break;
		}
	}
}
// `--clear-cache`: every build goes, and it is said from where.
void clearCache(){
	auto base=cacheDirectory();
	size_t programs, runtimes; ulong bytes;
	foreach(ref e;cacheEntries(base)) if(discardEntry(e)){
		bytes+=e.bytes;
		if(e.kind==Kept.program) programs++;
		else if(e.kind==Kept.runtime) runtimes++;
	}
	string size=bytes>=1<<20?format("%.1f MiB",bytes/1048576.0):bytes>=1<<10?format("%.1f KiB",bytes/1024.0):text(bytes," bytes");
	stderr.writefln("slq2d: removed %s program%s and %s runtime%s (%s) from %s",programs,programs==1?"":"s",runtimes,runtimes==1?"":"s",size,base);
}
// What tells a compiler from the one that was at the same path before: an
// object that its predecessor built is not handed to an upgraded compiler,
// and a program that the predecessor built is not run for one it would build.
string compilerIdentity(string dc){
	import std.file, std.path, std.process;
	auto path=dc;
	try{
		if(baseName(dc)==dc){ // found through PATH, as the system will find it
			string[] names=[dc];
			version(Windows) if(!dc.endsWith(".exe")) names~=dc~".exe";
			search: foreach(dir;environment.get("PATH","").split(pathSeparator)) foreach(n;names){
				auto p=buildPath(dir,n);
				if(exists(p)&&isFile(p)){ path=p; break search; }
			}
		}
		auto e=DirEntry(path);
		return text(absolutePath(path),"\0",e.size,"\0",e.timeLastModified.stdTime);
	}catch(Exception){ return path; }
}
// Builds `source` with the D compiler unless the same program was built
// before, and returns the path of the executable (null after an error).
// How programs are built: the compiler and its flags, and where.
struct Toolchain{
	import std.path: baseName, buildPath;
	string dc, cache;
	string[] flags;
	string built; // part of what names a build in the cache
	this(ref Cli cli){
		import std.process: environment;
		dc=cli.dc.length?cli.dc:environment.get("DC","");
		if(!dc.length) dc=defaultCompiler; // also for a DC that is set but empty
		// Run from the cache: link the D runtime dynamically, which is quicker
		// and keeps the cache small. A program built to keep is self-contained.
		// (The table of lines changes nothing in the code. It is for telling the calls that an error happened in.)
		immutable ldc=baseName(dc).canFind("ldc")||baseName(dc).canFind("ldmd");
		// LLVM makes wrong code of vectors that its SLP pass puts together out of
		// different operations: the lanes of a `vpsravd` or `vpsravq` (AVX2 and
		// AVX-512) that nothing uses are taken to be zero, and they are not
		// (llvm/llvm-project#241253; LLVM 21 and 22, that is, LDC 1.42 and 1.43,
		// were seen to do it). Fields of a word that are shifted down with their
		// sign are enough. So that pass is off, unless the flags given turn it on.
		// What gains by it in the runtime is written as vectors (see `QMatrix`).
		version(X86) enum x86=true; else version(X86_64) enum x86=true; else enum x86=false;
		flags=(ldc&&x86?["-disable-slp-vectorization"]:[])~cli.dflags.split~(ldc?["-gline-tables-only"]:[])~(cli.exePath.length?[]:["--link-defaultlib-shared"]);
		built=flags.join(" ")~"\0"~compilerIdentity(dc);
		if(flags.canFind!(f=>f.endsWith("=native"))) built~="\0"~hostProcessor(dc);
		cache=cacheDirectory();
	}
	string runtimeSource(){ return "// Generated by slq2d; do not edit.\nmodule slqrt;\n"~runtime; }
}
void discard(string f){ import std.file; try{ if(exists(f)) remove(f); }catch(Exception){} }
// For the cache: something that is in it has been used now.
void used(string f){
	import std.file: setTimes;
	import std.datetime.systime: Clock;
	try setTimes(f,Clock.currTime(),Clock.currTime()); catch(Exception){}
}
// A program that is to be built, or has been: what the translation leaves for
// the rest. Nothing else of it is needed then, see `translatedApart`.
struct Program{
	string exe;   // what is built
	string dFile; // out of what; none if it is there
}
// (`tables`: what stands after the program. It can be long, so it is not joined with it.)
bool writeProgram(string source,string[] tables,ref Cli cli,out Program r){
	import std.file, std.path, std.process, std.digest.sha: SHA1, toHexString;
	auto t=Toolchain(cli);
	try mkdirRecurse(t.cache);
	catch(Exception){ stderr.writeln("slq2d: cannot create the cache directory ",t.cache); return false; }
	if(cli.exePath.length) r.exe=absolutePath(cli.exePath);
	else{
		// The same program built against another runtime is another program.
		SHA1 all;
		all.start();
		void add(string part){ all.put(cast(const(ubyte)[])part); all.put(cast(ubyte)0); }
		add(source);
		foreach(table;tables) add(table);
		foreach(part;[runtime,t.dc,t.built]) add(part);
		auto digest=all.finish();
		r.exe=buildPath(t.cache,toHexString(digest).idup);
		if(!cli.noCache&&exists(r.exe)){
			used(r.exe);
			return true;
		}
	}
	r.dFile=r.exe~"."~text(thisProcessID)~".d";
	auto to=File(r.dFile,"w");
	to.write("// Generated by slq2d; do not edit.\nmodule slqmain;\nimport slqrt;\n",source);
	foreach(table;tables) to.write("\n",table);
	return true;
}
// Runs the D compiler where the program is not there yet.
bool buildProgram(Program p,ref Cli cli){
	import std.file, std.path, std.process, std.digest.sha: sha1Of, toHexString;
	if(!p.dFile.length) return true;
	auto t=Toolchain(cli);
	auto stem=p.dFile[0..$-2];
	scope(exit) foreach(f;[p.dFile,stem~".o",stem~".tmp",stem~".tmp.o"]) discard(f);
	// The runtime is compiled once per compiler and flags and kept beside the programs.
	auto rtSource=t.runtimeSource;
	auto rtDir=buildPath(t.cache,"rt-"~toHexString(sha1Of(rtSource~"\0"~t.dc~"\0"~t.built)).idup);
	used(rtDir); // before it is looked at: no other slq2d removes it now
	if(!exists(buildPath(rtDir,"slqrt.o"))){
		auto tmp=rtDir~"."~text(thisProcessID);
		mkdirRecurse(tmp);
		static void discardDir(string d){ try{ if(exists(d)) rmdirRecurse(d); }catch(Exception){} }
		scope(exit) discardDir(tmp);
		std.file.write(buildPath(tmp,"slqrt.d"),rtSource);
		// (Without its table of lines: the calls that an error is told with are calls in the program.)
		auto r=execute([t.dc]~t.flags.filter!(f=>f!="-gline-tables-only").array~["-c","-of="~buildPath(tmp,"slqrt.o"),buildPath(tmp,"slqrt.d")]);
		if(r.status!=0){
			stderr.writeln("slq2d: the D compiler failed on the runtime of generated programs; this is a bug in slq2d.");
			stderr.write(r.output);
			return false;
		}
		// Another slq2d may have built it meanwhile: either copy will do.
		try rename(tmp,rtDir); catch(Exception){}
		if(!exists(buildPath(rtDir,"slqrt.o"))){ stderr.writeln("slq2d: cannot write to the cache directory ",t.cache); return false; }
		used(rtDir);
	}
	cleanCache(t.cache,cli.exePath.length?0:1);
	auto r=execute([t.dc]~t.flags~["-I"~rtDir,"-of="~stem~".tmp","-od="~dirName(stem),p.dFile,buildPath(rtDir,"slqrt.o")]);
	if(r.status!=0){
		stderr.writeln("slq2d: the D compiler failed on the generated program; this is a bug in slq2d.");
		stderr.write(r.output);
		return false;
	}
	rename(stem~".tmp",p.exe);
	return true;
}
int buildAndRun(Program p,ref Cli cli){
	import std.process: spawnProcess, wait;
	if(!buildProgram(p,cli)) return 4;
	if(cli.exePath.length) return 0;
	stdout.flush();
	return wait(spawnProcess([p.exe]~cli.programArgs));
}

// The frontend keeps all that it makes, soon a gigabyte or more. It is needed
// until the program is written, and not while the D compiler, which needs as
// much for a large program, and the program itself run. So the translation is
// done in a process of its own, which ends before those start.
// (On Linux, where it ends too if this one is stopped.)
version(linux){
	enum Apart{ here, ended, translated }
	// `here`: this is the one that translates, and tells `told` what it has written, if that is not -1.
	Apart translateApart(out int told,out Program p,out int status){
		import core.sys.posix.unistd: pipe, fork, close, read, getpid, getppid, _exit;
		import core.sys.posix.fcntl: fcntl, F_SETFD, FD_CLOEXEC;
		import core.sys.posix.signal: SIGTERM;
		import core.sys.posix.sys.wait: waitpid, WIFSIGNALED, WTERMSIG, WEXITSTATUS;
		import core.sys.linux.sys.prctl: prctl, PR_SET_PDEATHSIG;
		import core.stdc.errno: errno, EINTR;
		told=-1;
		int[2] ends;
		if(pipe(ends)!=0) return Apart.here;
		stdout.flush();
		stderr.flush();
		immutable self=getpid();
		immutable other=fork();
		if(other==0){
			prctl(PR_SET_PDEATHSIG,SIGTERM,0,0,0);
			if(getppid()!=self) _exit(1);
			close(ends[0]);
			fcntl(ends[1],F_SETFD,FD_CLOEXEC);
			told=ends[1];
			return Apart.here;
		}
		close(ends[1]);
		scope(exit) close(ends[0]);
		if(other<0) return Apart.here;
		string said;
		for(char[4096] part;;){
			auto n=read(ends[0],part.ptr,part.length);
			if(n<0&&errno==EINTR) continue;
			if(n<=0) break;
			said~=part[0..n];
		}
		int how;
		while(waitpid(other,&how,0)<0) if(errno!=EINTR) break;
		if(WIFSIGNALED(how)){
			stderr.writeln("slq2d: the translation was stopped by signal ",WTERMSIG(how));
			status=128+WTERMSIG(how);
			return Apart.ended;
		}
		status=WEXITSTATUS(how);
		auto parts=said.split('\0');
		if(status!=0||parts.length!=3) return Apart.ended;
		p=Program(parts[0],parts[1]);
		return Apart.translated;
	}
	// In the process that translates, at its end.
	int tell(int told,Program p){
		import core.sys.posix.unistd: write, close;
		import core.stdc.errno: errno, EINTR;
		auto said=p.exe~"\0"~p.dFile~"\0";
		while(said.length){
			auto n=write(told,said.ptr,said.length);
			if(n<0&&errno==EINTR) continue;
			if(n<=0) return 4;
			said=said[n..$];
		}
		close(told);
		return 0;
	}
}

extern(C) __gshared string[] rt_options=["gcopt=cleanup:none"]; // (nothing is collected at the end)
int main(string[] args){
	import util.optparse;
	import std.file: exists;
	import std.path: extension;
	import std.process: spawnProcess, wait, environment;
	Cli cli;
	static immutable styles=["compact","pretty"], coordinates=["cartesian","polar"];
	bool unsupportedOption=false;
	int flag(string name){
		stderr.writeln("slq2d: --",name," is not supported");
		unsupportedOption=true;
		return 1;
	}
	int r=OptParser()
		.add!("help")((){
			auto dc=environment.get("DC","");
			stdout.write(usage);
			stdout.writefln("\nHere builds are kept in %s\nand the D compiler is %s",cacheDirectory(),dc.length?dc:defaultCompiler);
			return -1;
		})
		// (What comes last counts, one of these or `--compile`.)
		.addOptional!("run")((string arg){
			cli.compile=false;
			if(arg.length){ cli.runExp=arg; cli.runOn=cli.runOnEach=null; }
			return 0;
		})
		.add!("run-on")((string arg){ cli.compile=false; cli.runOn=arg; cli.runExp=cli.runOnEach=null; return 0; })
		.add!("run-on-each")((string arg){ cli.compile=false; cli.runOnEach=arg; cli.runExp=cli.runOn=null; return 0; })
		.add!("and-run")((string arg){ cli.andRun~=arg; return 0; })
		.add!("main-function")((string arg){ cli.mainFunction=arg; return 0; })
		.add!("root")((string arg){ cli.roots~=arg; return 0; })
		.add!("repeat")((string arg){ cli.compile=false; cli.programArgs~="--repeat="~arg; return 0; })
		.add!("seed")((string arg){
			try to!uint(arg);
			catch(Exception){ stderr.writeln("error: random seed must be 32-bit unsigned integer"); return 1; }
			cli.programArgs~="--seed="~arg;
			return 0;
		})
		// How states are printed is for the program to know.
		.add!("fmt")((string arg){
			bool known=true;
			foreach(a;arg.split("-")){
				if(styles.canFind(a)) cli.programArgs~="--style="~a;
				else if(coordinates.canFind(a)) cli.programArgs~="--coords="~a;
				else{ stderr.writeln("error: unknown formatting option `",a,"`"); known=false; }
			}
			return known?0:1;
		})
		.add!("style")((string arg){
			if(styles.canFind(arg)){ cli.programArgs~="--style="~arg; return 0; }
			stderr.writeln("error: unknown quantum state style `",arg,"` (valid options are: ",styles.join(" | "),")");
			return 1;
		})
		.add!("coords")((string arg){
			if(coordinates.canFind(arg)){ cli.programArgs~="--coords="~arg; return 0; }
			stderr.writeln("error: unknown amplitude format `",arg,"` (valid options are: ",coordinates.join(" | "),")");
			return 1;
		})
		.addOptional!("top")((string arg){
			if(arg.length){
				try to!size_t(arg);
				catch(Exception){
					stderr.writeln("error: k for top-k must be integer in range 0..2^",size_t.sizeof*8);
					return 1;
				}
			}
			cli.programArgs~=arg.length?"--top="~arg:"--top";
			return 0;
		})
		.add!("threads")((string arg){ cli.programArgs~="--threads="~arg; return 0; })
		.add!("parallel-rows")((string arg){ cli.programArgs~="--parallel-rows="~arg; return 0; })
		.addOptional!("emit-d")((string arg){ cli.emit=true; cli.emitPath=arg; return 0; })
		.add!("exe")((string arg){ cli.exePath=arg; return 0; })
		.add!("dc")((string arg){ cli.dc=arg; return 0; })
		.add!("dflags")((string arg){ cli.dflags=arg; return 0; })
		.add!("yolo")((){ cli.dflags="-O3 -release -boundscheck=off -mcpu=native"; return 0; })
		.add!("no-cache")((){ cli.noCache=true; return 0; })
		.add!("clear-cache")((){ cli.clearCache=true; return 0; })
		.add!("library")((string arg){ cli.library=arg; return 0; })
		.add!("inference-limit")((string v){ astopt.inferenceLimit=to!int(v); return 0; })
		.add!("unsafe-capture-const")((bool v){ astopt.allowUnsafeCaptureConst=v; return 0; })
		.add!("remove-loops")((bool v){ astopt.removeLoops=v; return 0; })
		.add!("split-components")((bool v){ astopt.splitComponents=v; return 0; })
		.add!("arithmetic-default")((){ astopt.arithmetic=astopt.Arithmetic.default_; return 0; })
		.add!("arithmetic-mbu")((){ astopt.arithmetic=astopt.Arithmetic.mbu; return 0; })
		.add!("arithmetic-no-mbu")((){ astopt.arithmetic=astopt.Arithmetic.noMbu; return 0; })
		.add!("dump-reverse")((bool v){ astopt.dumpReverse=v; return 0; })
		.add!("dump-loops")((bool v){ astopt.dumpLoops=v; return 0; })
		.add!("noboundscheck")((){ stderr.writeln("warning: --noboundscheck is deprecated and has no effect"); return 0; })
		.addOptional!("error-json",'j')((string path){ cli.jsonOut=path is null?"/dev/stderr":path; return 0; })
		.add!("trace")((bool v){ cli.trace=v; return 0; })
		.add!("print-format")((string v){
			if(v=="pretty"||v=="json-stream"){ cli.json=v=="json-stream"; return 0; }
			stderr.writeln("error: unknown print format `",v,"` (valid options are: pretty | json-stream)");
			return 1;
		})
		.add!("project-forget")((bool v){ cli.projectForget=v; return 0; })
		.add!("summarize")((string v){
			import std.regex: matchFirst;
			if(matchFirst(v,r"^\[(([-a-z])*,)*([-a-z])*,?\]$").empty){
				stderr.writeln("error: summary specification needs to be of format [key1,key2,...]");
				return 1;
			}
			cli.summary=(v.endsWith(",]")?v[1..$-2]:v[1..$-1]).split(',');
			return 0;
		})
		.add!("lsp")((bool v){ cli.languageServer=v; return 0; })
		.add!("stdio")((bool v){ return 0; }) // (editors add it to what they call a language server with)
		.add!("stdin")((bool v){ cli.useStdin=true; return 0; })
		.add!("stdin-as")((string v){ cli.useStdin=true; cli.stdinName=v; return 0; })
		.addOptional!("compile")((string v){ cli.compile=true; cli.compileFunction=v; astopt.removeLoops=true; return 0; })
		.add!("output",'o')((string v){ cli.output=v; return 0; })
		.add!("check")((bool v){ cli.check=v; return 0; })
		.parse(args);
	if(r) return r<0?0:unsupportedOption?3:1;
	auto files=args[1..$];
	if(cli.clearCache){
		clearCache();
		// That may be all that was asked for.
		if(!files.length&&!cli.useStdin&&!cli.runExp.length&&!cli.runOn.length&&!cli.runOnEach.length&&!cli.andRun.length) return 0;
	}
	astopt.importPath~=cli.library.length?cli.library:environment.get("SILQ_LIBRARY",defaultLibrary);
	if(cli.languageServer){
		static import lsp;
		return lsp.runLanguageServer();
	}
	version(linux){
		int told=-1;
		if(!cli.emit&&!cli.summary.length&&!cli.compile){
			Program written; int status;
			final switch(translateApart(told,written,status)){
				case Apart.here: break;
				case Apart.ended: return status;
				case Apart.translated: return buildAndRun(written,cli);
			}
		}
	}
	ErrorHandler err;
	if(!cli.jsonOut.length) err=driverHandler=new DriverHandler();
	else if(cli.jsonOut=="-") err=new JSONErrorHandler(stdout,false);
	else if(cli.jsonOut=="/dev/stderr") err=new JSONErrorHandler();
	else err=new JSONErrorHandler(File(cli.jsonOut,"w"),true);
	scope(exit) err.finalize();
	foreach(path;files) if(!path.startsWith("/dev/")&&path.extension!=".slq"){
		stderr.writeln(path~": unrecognized extension: "~path.extension);
		return 1;
	}

	// The functions to run, built as the Silq driver builds them.
	import ast.semantic_: makeLambdaBody, semantic;
	FunctionDef[] entries, roots;
	Expression[FunctionDef] printTypes;
	bool[FunctionDef] direct; // run as `main` itself, not as the value of an expression
	FunctionDef[string] byName;
	void collect(Expression[] exprs){
		foreach(e;exprs) if(auto fd=cast(FunctionDef)e) if(fd.name) byName[fd.name.name]=fd;
		// (For work on slq2d itself: SLQ2D_SHOW=all prints every function as the frontend left it.)
		if(environment.get("SLQ2D_SHOW","")=="all") foreach(e;exprs) if(auto fd=cast(FunctionDef)e) stderr.writeln("// ",fd.name?fd.name.name:"λ","\n",fd.toString());
	}
	auto mainId(Location loc){ auto id=new Identifier(Id.intern(cli.mainFunction)); id.loc=loc; return id; }
	// `--summarize` and `--compile` say something about the functions of a
	// file, or an expression, and run nothing. It is Silq that says it.
	immutable runs=!cli.summary.length&&!cli.compile;
	int describe(Expression[] exprs,FunctionDef fun){
		import util: MapSX;
		static import hqir;
		import ast.summarize: getSummary;
		MapSX!(string,FunctionDef) functions;
		foreach(e;exprs) if(auto fd=cast(FunctionDef)e){
			if(fd.name.name=="main") fd.isMain=true;
			functions[fd.name.name]=fd;
		}
		if(cli.summary.length){
			try foreach(fd;functions) writeln(getSummary(fd,cli.summary).join(","));
			catch(Exception e){ stderr.writeln("error: ",e.msg); return 1; }
			return 0;
		}
		File file=stdout;
		if(cli.output.startsWith("/dev/fd/")) file.fdopen(to!int(cli.output["/dev/fd/".length..$]),"w");
		else if(cli.output.length&&cli.output!="-") file=File(cli.output,"w");
		auto writer=new hqir.Writer(file,hqir.Options.init);
		if(!fun) if(auto p=functions.getPtr(cli.compileFunction)) fun=*p;
		writer.dump(fun?[fun]:functions.byValue().array);
		return err.nerrors?1:0;
	}
	CompoundExp[] bodies;
	Expression[] printed; // the expression whose type the result is printed by, if any
	Location[] locs;
	void fromExp(Expression exp){
		bodies~=makeLambdaBody(exp,exp.loc); printed~=exp; locs~=exp.loc;
	}
	if(cli.runExp.length){
		auto exp=parseExpression(new Source(".cli",cli.runExp~"\0\0\0\0"),err);
		if(!exp) return 1;
		fromExp(exp); // (also if it did not parse: the simulator goes on to say what it is not)
	}else if(cli.runOn.length){
		auto arg=parseExpression(new Source(".cli",cli.runOn~"\0\0\0\0"),err);
		if(!arg) return 1;
		auto ce=new CallExp(mainId(arg.loc),arg,false,false);
		ce.loc=arg.loc;
		fromExp(ce);
	}else if(cli.runOnEach.length){
		auto arg=parseExpression(new Source(".cli",cli.runOnEach~"\0\0\0\0"),err);
		if(!arg) return 1;
		auto id=new Identifier(Id.s!"args");
		id.loc=arg.loc;
		auto def=new DefineExp(id,arg);
		def.loc=arg.loc;
		auto scaffolding=new Source("`--run-on-each=` scaffolding","{\nn := args.length;\nresults := ();\nfor i in 0..n {\n	(arg,) ~ args := args;\n	results ~= ("~cli.mainFunction~"(arg),);\n}\n() := args;\nreturn results;\n}\0\0\0\0");
		auto body_=parseCompoundExp(scaffolding,err);
		if(!body_) return 1;
		body_.s=def~body_.s;
		bodies~=body_; printed~=null; locs~=arg.loc;
	}
	foreach(extra;cli.andRun){
		auto exp=parseExpression(new Source(".cli",extra~"\0\0\0\0"),err);
		if(err.nerrors||!exp) return 1;
		fromExp(exp);
	}
	if(bodies.length){
		auto sc=new TopScope(".cli",err);
		sc.import_(getPreludeScope(err,locs[0]));
		foreach(path;files){
			Expression[] exprs; TopScope tsc;
			if(auto e=importModule(path,err,exprs,tsc,locs[0])) return e;
			if(tsc) sc.import_(tsc);
			collect(exprs);
		}
		foreach(i,body_;bodies){
			auto toRun=new FunctionDef(new Identifier(Id.intern(i?text("`main",i):"`main")),[],true,null,body_);
			toRun.loc=locs[i];
			auto analyzed=semantic([cast(Expression)toRun],sc);
			if(err.nerrors) return 1;
			if(!runs) return describe(analyzed,toRun);
			entries~=toRun;
			// The interpreter prints a tuple by the type it was built with,
			// which the type of the expression matches more often than the
			// (normalised) result type of the function wrapped around it.
			printTypes[toRun]=printed[i]&&printed[i].type?printed[i].type:toRun.ftype.cod;
		}
	}else{
		if(!files.length&&!cli.useStdin){ stderr.writeln("error: no input files"); return 1; }
		if(runs&&files.length+cli.useStdin>1){ stderr.writeln("error: can only run one file at a time"); return 1; }
		Expression[] exprs;
		foreach(k;0..files.length+cli.useStdin){
			TopScope sc;
			if(k==0&&cli.useStdin){
				ubyte[] data;
				foreach(chunk;stdin.byChunk(1<<16)) data~=chunk;
				if(auto e=importModule(new Source(cli.stdinName,cast(string)data~"\0\0\0\0"),err,exprs,sc,Location.init)) return e;
			}else if(auto e=importModule(files[k-cli.useStdin],err,exprs,sc,Location.init)) return e;
			if(err.nerrors) return 1;
			foreach(e;exprs) if(!cast(ErrorExp)e&&!cast(Declaration)e&&!cast(DefineExp)e&&!cast(CommaExp)e) sc.error("top level expression must be declaration",e.loc);
			// (`--check`: the frontend's own check of what it made of the functions of the file, where the simulator runs it.)
			if(cli.check) foreach(e;exprs) if(auto fd=cast(FunctionDef)e){
				import ast.checker: checkFunction;
				checkFunction(fd);
			}
			if(err.nerrors) return 1;
			if(!runs) if(auto e=describe(exprs,null)) return e;
		}
		if(!runs) return 0;
		collect(exprs);
		if(auto pfd=cli.mainFunction in byName){
			auto fd=*pfd;
			if(fd.params.length&&!fd.params.all!(p=>Emitter.isUnit(p.vtype))){
				err.run_error("use `--run-on=args` or `--run-on-each=[args_1,...,args_n]` to run main function with parameters",fd.loc);
				return 1;
			}
			entries~=fd; direct[fd]=true;
			// A single trailing `return e` gives the type the value was built with.
			Expression last=fd.body_&&fd.body_.s.length?fd.body_.s[$-1]:null;
			while(auto ce=cast(CompoundExp)last) last=ce.s.length?ce.s[$-1]:null;
			auto re=cast(ReturnExp)last;
			printTypes[fd]=re&&re.e&&re.e.type&&!cast(CallExp)re.e&&!Emitter.valueless(re.e.type)?re.e.type:fd.ftype.cod;
		}
	}
	foreach(name;cli.roots){
		auto pfd=name in byName;
		if(!pfd){ stderr.writeln("error: no function `",name,"` to compile"); return 1; }
		roots~=*pfd;
	}
	if(!entries.length&&!roots.length) return 0; // as the simulator: nothing to run

	auto em=new Emitter;
	em.knownWidths=environment.get("SLQ2D_WIDTHS","1")!="0";
	em.roundsKnown=em.knownWidths;
	em.projectForget=cli.projectForget;
	em.trace=cli.trace;
	em.onStates=environment.get("SLQ2D_STATES","0")!="0";
	em.json=cli.json;
	string program;
	try{
		// A function that is run or translated on its own is given no types or functions.
		Inst top(FunctionDef fd){
			foreach(p;fd.params) if(p.vtype&&(Emitter.typeLike(p.vtype)||Emitter.isFunTy(p.vtype))) unsupported(fd,"parameter that is a type or a function, in a function that is not called");
			return em.instanceOf(fd);
		}
		// Which functions the variables hold is found over the whole program
		// first, round after round until nothing is added: a loop can give
		// a variable a function that a statement before it in the loop
		// calls, and a function can be given back by a function that is
		// looked at later.
		for(int round=0;;round++){
			em.newRound();
			// (A program that prints its state has one, whether it applies a gate or not.)
			foreach(fd;entries~roots) if(em.effect(top(fd))&(9|32)) em.hasGates=true;
			if(em.projectForget||em.printsReferences||em.saysUnderQuantumCondition()) em.hasGates=true;
			if(!em.changed) break;
			if(round>64) unsupported(null,"functions as values that do not settle");
		}
		em.frozen=true;
		string[] names;
		// The functions first, then what prints the results: a function that a result holds is
		// printed by what was found out where it is made (see `Emitter.madeAs`).
		void emitPending(){
			do{
				while(em.pending.length||em.pendingHanded.length){
					if(em.pending.length){
						auto inst=em.pending[0];
						em.pending=em.pending[1..$];
						em.emit(inst);
					}else{
						auto h=em.pendingHanded[0];
						em.pendingHanded=em.pendingHanded[1..$];
						em.emit(h.inst,h);
					}
				}
			}while(em.settleHanded()||em.refine());
		}
		foreach(fd;entries~roots){ auto inst=top(fd); em.entered[inst]=true; em.request(inst); }
		emitPending();
		foreach(i,fd;entries){
			auto inst=top(fd);
			if(environment.get("SLQ2D_SHOW","").length) stderr.writeln("// result of ",fd.name?fd.name.name:"λ",": ",fd.ftype.cod," printed as ",printTypes[fd]," (",Emitter.pkey(printTypes[fd]),")");
			em.entered[inst]=true;
			em.request(inst);
			auto t=em.retCTy(inst,fd);
			// (The functions inside a result are those that the instance returns.)
			em.shapeSource=(long[] place)=>em.retShapeAt(inst,place);
			scope(exit) em.shapeSource=null;
			auto inBranch=em.needsBranch(inst);
			auto call=inBranch?format("qKept(%s())",inst.name):inst.name~"()";
			auto n=t.cname();
			auto name=format("slqEntry%s",i);
			names~="&"~name;
			// The value in every row, what prints one of them, and which of two comes first;
			// or, of a result that is classical, the value and what prints it.
			string rows, show, less="false", plain="false", plainShow;
			if(Emitter.isFunTy(fd.ftype.cod)){
				auto rs=em.retShape(inst);
				// A function that holds quantum variables is printed as a state.
				// (Also where nothing is in superposition: one term, as the simulator prints what is not measured.)
				immutable quantum=rs&&em.holdsQuantum(rs)&&Emitter.isQuantum(fd.ftype.cod);
				if(quantum&&inBranch){ rows=format("qRowValues!(%s,%s)(%s)",n,em.qrep(t),call); less=em.lessClosure(rs,"a","b"); }
				else if(quantum) rows="["~call~"]";
				if(!cli.json) show=em.printClosure(rs,quantum?"v":"r",Emitter.spentFn(fd.ftype.cod));
			}else if(Emitter.isQuantum(fd.ftype.cod)){
				rows=inBranch?em.givesColumn(t)?format("qValues!(%s)(%s,%s)",n,call,t.kind==Emitter.K.wide&&t.signed):format("qRowValues!(%s,%s)(%s)",n,em.qrep(t),call):"["~call~"]";
				less=em.lessCode(fd.ftype.cod,"a","b");
				if(!cli.json){
					// An unmeasured result is printed as a state, unless it has no
					// quantum component at all (an empty array of qubits). (Where its type is a union, as that of
					// anything with an array in it is, the simulator goes by the types of the values, which in a
					// basis state are classical all; else by the type of the result, where `!𝔹` is not `𝔹`.)
					plain=em.componentless(fd.ftype.cod,"r[0]");
					plainShow=em.printer(fd.ftype.cod,"r[0]");
					show=em.printer(cast(UnionTy)fd.ftype.cod?fd.ftype.cod:printTypes[fd],"v",!cast(UnionTy)fd.ftype.cod);
				}
			}else if(!cli.json) show=em.printer(fd.ftype.cod,"r");
			auto order=less=="false"?"(size_t ia,size_t ib)=>false":format("(size_t ia,size_t ib){ auto a=r[ia], b=r[ib]; return %s; }",less);
			if(cli.json) program~=format("void %s(){ qReset(); %s[] r = %s; slqJsonState(r.length,(size_t i){ auto v=r[i]; %s },%s); putchar('\\n'); }\n",
				name,n,rows?rows:"["~call~"]",em.jsonPrinter(fd.ftype.cod,"v"),order);
			else if(!rows) program~=format("void %s(){ qReset(); %s r = %s; %s putchar('\\n'); }\n",name,n,call,show);
			else{
				auto state=format("qPrintState((size_t i){ auto v=r[i]; %s },%s);",show,order);
				program~=format("void %s(){ qReset(); %s[] r = %s; %s putchar('\\n'); }\n",name,n,rows,plain=="false"?state:"if("~plain~"){ "~plainShow~" }else "~state);
			}
		}
		emitPending();
		if(em.sitePlaces.length) program~="shared static this(){ slqPlaces="~dString(em.sitePlaces.join("\n"))~"; slqLines="~dString(em.siteLines.join("\n"))~"; }\n";
		program=em.structDecls.join("\n")~"\n"~em.widenings.byValue.array.sort.join("\n")~"\n"~em.settledBodies()~program;
		// A D program that is only written out, of functions that are only
		// translated (`--emit-d` with `--root`s and nothing to run), is a
		// module for another program, which has the `main`.
		if(cli.json) program=jsonRuntime~program;
		if(entries.length||!cli.emit) program~="int main(string[] args){ "~(em.projectForget?"qProjecting=true; ":"")~(em.printsState?"qWhole=true; ":"")~(cli.json?"slqJsonStream=true; ":"")~"return slqMain(args,["~names.join(",")~"]); }\n";
	}catch(Exception ex){
		// (SLQ2D_SHOW: with where in slq2d it was refused.)
		if(environment.get("SLQ2D_SHOW","").length) stderr.writeln(ex.toString());
		else stderr.writeln(ex.msg);
		return 3;
	}
	if(cli.emit){
		auto to=cli.emitPath.length&&cli.emitPath!="-"?File(cli.emitPath,"w"):stdout;
		to.write("// Generated by slq2d; do not edit.\nmodule slqmain;\n",runtime,Emitter.laidOut(program,false,0));
		foreach(table;em.globalDecls) to.write(table,"\n");
		return 0;
	}
	Program translated;
	if(!writeProgram(Emitter.laidOut(program,true,3),em.globalDecls,cli,translated)) return 4; // (after three lines: see there)
	version(linux) if(told!=-1) return tell(told,translated);
	return buildAndRun(translated,cli);
}
