#!/usr/bin/env python3
"""Random Silq functions from much of the language, compared with the simulator.

    python3 tests/random_programs.py SILQ SLQ2D FIRST COUNT [KEEP]

Makes COUNT batches of functions, numbered from FIRST. The generator knows
the types of its variables only roughly: a function that Silq refuses is
dropped from its batch (most are fine). Of the others, each is run by
the simulator and by slq2d, and what they print has to be the same to the last
character; where the simulator reports an error, slq2d has to report one with
the same message. Functions that slq2d refuses are counted by the reason.

No function measures anything that is in a superposition, so every output is
determined. With KEEP, a directory, the batches in which something differs are
written there.

Batches from 10000 on also have functions as values (that hold variables, in
arrays, given other values in loops, changing places), generic functions that
are handed functions, functions that are run backwards, and functions that
return under conditions, inside loops too. Those from 20000 on also have gates
and functions that change their argument as values, values of union types,
variables that end with their block, and functions that return more than one
of the values that they are handed before they are at their end. Those from
30000 on are like those, with integers whose widths only the running program
knows, and those from 40000 on also with vectors of such lengths. Those from
50000 on do many things to few variables, under conditions inside conditions
(in every other batch, widths and lengths are computed there as well). Those
from 60000 on are about arrays that functions are handed, copy and change (from
65000 on, names of variables that have gone are given to others), those from
70000 on about integers that are small, or look like it, and those from 80000
on about rational, real and complex numbers and residues, and the functions of
the prelude on them (from 85000 on, also vectors and arrays of them that become
one another, and unions of these). Those from 90000 on are like those from 60000
on, with parameters that are not all `const`, functions that hold arrays, and
loops and comprehensions that go through them.

Those from 100000 on are like those 100000 before them, up to 59999, but they
measure: wherever a classical value can be, there can be the outcome of
measuring a quantum one, and a variable can go on as what was found. No gate
in them makes a superposition, so that every outcome is known, and the
functions are always called beside qubits that are in one.

In every fourth batch the functions are called in a superposition of qubits
that have nothing to do with them, so that whatever they do is done for
several basis states, one after the other. (BYSTANDERS=1: in every batch,
BYSTANDERS=0: in none.)
"""
import collections
import os
import random
import re
import resource
import subprocess
import sys
import tempfile
from pathlib import Path

PER_BATCH = 24
EXTENDED = 10000
WIDER = 20000
COMPUTED = 30000
LENGTHS = 40000
FOCUSED = 50000
HANDED = 60000
COUNTED = 70000
NUMBERS = 80000
LENT = 90000
MEASURING = 100000
WIDTHS = (1, 2, 3, 4, 8)
# What the functions of an extended batch can call besides their own.
LIBRARY = """
def g_app[σ:*,τ:*](const f:const σ!→lifted τ,const x:σ)lifted:τ⇒f(x);
def g_twice[σ:*](const f:const σ!→lifted σ,const x:σ)lifted:σ⇒f(f(x));
def g_pick[τ:*](const b:!𝔹,const x:τ,const y:τ)lifted:τ⇒if b then dup(x) else dup(y);
def g_rev[τ:*](const x:τ[])lifted:τ[]⇒[dup(x[x.length sub 1 sub i]) for i in 0..x.length];
def g_map[σ:*,τ:*](const f:const σ!→lifted τ,const x:σ[])lifted:τ[]⇒[f(x[i]) for i in 0..x.length];
def g_fold[σ:*,τ:*](const f:const !τ×const σ!→lifted !τ,const z:!τ,const x:σ[])lifted:!τ{ r:=z; for i in 0..x.length { r=f(r,x[i]); } return r; }
def g_first[τ:*,n:!ℕ](const x:τ^(n+1))lifted:τ⇒dup(x[0]);
def g_comp[ρ:*,σ:*,τ:*](const f:const σ!→lifted τ,const g:const ρ!→lifted σ)⇒λ(const x:ρ)lifted⇒f(g(x));
def g_len(k:!ℕ)lifted:⋃[n:!ℕ]. !ℕ^(n+1)⇒vector(k+1,k);
def g_wide(k:!ℕ)lifted:⋃[n:!ℕ]. !int[n+2]⇒1:!int[k+2];
""".strip().splitlines()
WIDER_LIBRARY = """
def g_apply[σ:*,τ:*](f:σ!→mfree τ,x:σ)mfree:τ⇒f(x);
def g_each[τ:*](f:τ!→mfree τ,x:τ[])mfree:τ[]{ for i in 0..x.length { x[i]:=f(x[i]); } return x; }
def g_power[τ:*](f:τ!→mfree τ,k:!ℕ,x:τ)mfree:τ{ repeat k { x:=f(x); } return x; }
def g_after[ρ:*,σ:*,τ:*](f:σ!→mfree τ,g:ρ!→mfree σ)⇒λ(x:ρ)mfree⇒f(g(x));
def g_back[σ:qtype,τ:qtype](f:σ!→mfree τ)⇒λ(x:τ)mfree⇒reverse(f)(x);
def g_swap[τ:*](x:τ,y:τ)mfree:τ×τ⇒(y,x);
def g_under[τ:qtype](const c:𝔹,f:τ!→mfree τ,x:τ)mfree:τ{ if c { x:=f(x); } return x; }
def g_qlen(k:!ℕ,const x:𝔹)lifted:⋃[n:!ℕ]. 𝔹^(n+1)⇒vector(k+1,dup(x));
def g_total[n:!ℕ](const x:!ℕ^(n+1))lifted:!ℕ{ s:=0:!ℕ; for i in 0..n+1 { s+=x[i]; } return s; }
def g_parity[n:!ℕ](const x:𝔹^(n+1))lifted:𝔹{ s:=0:𝔹; for i in 0..n+1 { s⊕=x[i]; } return s; }
""".strip().splitlines()
MEASURING_LIBRARY = """
def g_look[τ:*](const x:τ)⇒measure(dup(x));
def g_found[τ:*](x:τ[])⇒[measure(y) for y in x];
""".strip().splitlines()
FLAGS = "--dflags=-O0"  # (what matters is what slq2d writes, and that builds in half a second this way)


# ---- Types ----
# ("B",) a bit, ("N",) ℕ, ("Z",) ℤ, ("Q",) ℚ, ("I", n) and ("U", n) integers of
# n bits, ("T", …) a tuple, ("V", t, n) a vector, ("A", t) an array. A type is
# paired with whether it is quantum: a pair (type, quantum) for what has no
# components, and components have their own.
class Ty:
    lengths = str  # how the length of a vector is written

    def __init__(self, kind, args=(), quantum=False):
        self.kind, self.args, self.quantum = kind, tuple(args), quantum

    def __repr__(self):
        bang = "" if self.quantum else "!"
        if self.kind == "T":
            return "(" + "×".join(map(repr, self.args)) + ")" if self.args else "𝟙"
        if self.kind == "V":
            return f"({self.args[0]!r})^{Ty.lengths(self.args[1])}"
        if self.kind == "A":
            return f"({self.args[0]!r})[]"
        if self.kind == "F":
            return "(" + "×".join(f"const {x!r}" for x in self.args[:-1]) + f"!→lifted {self.args[-1]!r})"
        if self.kind == "M":
            return f"({self.args[0]!r}!→mfree {self.args[0]!r})"
        if self.kind in UNIONS:
            return UNIONS[self.kind]
        return bang + {"B": "𝔹", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "I": f"int[{(self.args or [0])[0]}]", "U": f"uint[{(self.args or [0])[0]}]"}[self.kind]

    def __eq__(self, other):
        return isinstance(other, Ty) and repr(self) == repr(other)

    def __hash__(self):
        return hash(repr(self))

    @property
    def classical(self):
        if self.kind == "T":
            return all(x.classical for x in self.args)
        if self.kind in "VA":
            return self.args[0].classical
        if self.kind in "FMLW":
            return True
        return not self.quantum and self.kind != "K"

    def turned(self, quantum):
        """The same with every component quantum, or none."""
        if self.kind == "T":
            return Ty("T", [x.turned(quantum) for x in self.args])
        if self.kind == "V":
            return Ty("V", [self.args[0].turned(quantum), self.args[1]])
        if self.kind == "A":
            return Ty("A", [self.args[0].turned(quantum)])
        if self.kind in "FMLWK":
            return self
        return Ty(self.kind, self.args, quantum and self.kind in "BIU")


# (Values of union types: numbers, an integer of some width, qubits; ("M", t) is a function that makes a `t` of a `t`.)
UNIONS = {"L": "(⋃[n:!ℕ]. !ℕ^(n+1))", "W": "(⋃[n:!ℕ]. !int[n+2])", "K": "(⋃[n:!ℕ]. 𝔹^(n+1))"}
BIT, QUBIT = Ty("B"), Ty("B", quantum=True)
NAT, INT, RAT = Ty("N"), Ty("Z"), Ty("Q")


class Function:
    """One function `t<k>` with the functions that it uses."""

    def __init__(self, rng, name, extended=False, wider=False, focused=False, measuring=False):
        self.rng, self.name, self.extended, self.wider, self.focused = rng, name, extended, wider, focused
        self.measuring, self.sealed = measuring, 0  # (`sealed`: inside functions that cannot measure)
        self.many = []         # helpers that give back more than one value: (name, types consumed, types read)
        self.invertible = set()  # helpers that can be run backwards
        self.counter = 0
        self.helpers = []      # (name, parameters [(type, const)], result, lifted)
        self.text = []
        self.reading = []      # variables that quantum conditions around read
        self.under = 0         # quantum conditions around
        self.loops = 0

    def fresh(self, prefix="v"):
        self.counter += 1
        return f"{prefix}{self.counter}"

    def pick(self, *options):
        return self.rng.choice(options)

    def chance(self, p):
        return self.rng.random() < p

    # ---- Types ----
    def scalar(self, quantum):
        kind = self.rng.choice(["B", "B", "B", "U", "I"] if quantum else ["B", "N", "N", "Z", "U", "I", "Q"])
        return Ty(kind, [self.pick(2, 3, 4, 8)] if kind in "UI" else [], quantum)

    def type(self, quantum, depth=2):
        if self.wider and depth and self.chance(0.07):
            return Ty("K") if quantum else Ty(self.pick("L", "W"))
        kind = self.rng.random()
        if depth == 0 or kind < 0.6:
            return self.scalar(quantum)
        if kind < 0.75:
            return Ty("T", [self.type(quantum and self.chance(0.7), depth - 1) for _ in range(self.pick(2, 2, 3))])
        if kind < 0.88:
            return Ty("V", [self.type(quantum, depth - 1), self.pick(1, 2, 3)])
        return Ty("A", [self.type(quantum, depth - 1)])

    def function_type(self):
        quantum = self.chance(0.5)
        parameters = [self.type(quantum, self.pick(0, 0, 1)) for _ in range(self.pick(1, 1, 2))]
        result = parameters[0] if self.chance(0.5) else self.type(quantum and self.chance(0.7), 0)
        return Ty("F", parameters + [result])

    def function(self, env, t, depth):
        """A function that holds the classical variables that it uses."""
        parameters = [self.fresh("x") for _ in t.args[:-1]]
        scope = {n: u for n, u in env.items() if u.classical and self.chance(0.7)}
        scope.update(zip(parameters, t.args[:-1]))
        self.sealed += 1
        value = self.expression(scope, t.args[-1], depth)
        self.sealed -= 1
        return f"(λ({','.join(f'const {n}:{u!r}' for n, u in zip(parameters, t.args))})lifted⇒{value})"

    def transform(self, env, t, depth):
        """A function that changes what it is handed."""
        if t == QUBIT and self.chance(0.4):
            return self.pick("H", "X", "Y", "Z", "(λ(x:𝔹)mfree⇒rotY(π/3,x))", "(λ(x:𝔹)mfree⇒rotZ(1/3,x))")
        if depth > 0 and self.chance(0.15):
            return f"g_after({self.transform(env, t, depth - 1)},{self.transform(env, t, depth - 1)})"
        if depth > 0 and not t.classical and self.chance(0.1):
            return f"g_back({self.transform(env, t, depth - 1)})"
        held = [p for p in self.places(env, Ty("M", [t]))]
        if held and self.chance(0.3):
            return self.rng.choice(held)
        own = self.fresh("x")
        around = {n: u for n, u in env.items() if u.classical and self.chance(0.6)}
        saved = self.reading, self.under
        self.reading, self.under = list(around), 0
        self.sealed += 1
        scope = {**around, own: t}
        body = " ".join(x for _ in range(self.pick(1, 1, 2)) for x in self.statement(scope, max(depth - 1, 0), inside=True))
        self.reading, self.under = saved
        self.sealed -= 1
        return f"(λ({own}:{t!r})mfree{{ {body} return {own}; }})"

    def callable(self, env, t):
        """Calls of functions that variables hold which give the type: (what is called, its parameters)."""
        found = []
        for name, u in env.items():
            if u.kind == "F" and u.args[-1] == t:
                found.append((name, u.args[:-1]))
            elif u.kind == "A" and u.args[0].kind == "F" and u.args[0].args[-1] == t:
                found.append((f"{name}[{self.pick('0', f'{name}.length sub 1', self.integer({}, True))}]", u.args[0].args[:-1]))
            elif u.kind == "V" and u.args[0].kind == "F" and u.args[0].args[-1] == t and u.args[1]:
                found.append((f"{name}[{self.rng.randrange(u.args[1])}]", u.args[0].args[:-1]))
        return found

    def generic(self, env, t, depth):
        """A call of a generic function of the library that gives the type, or None."""
        const = lambda u: self.const(env, u)
        choice = self.rng.randrange(7)
        if choice == 0:
            u = self.type(not t.classical, 0) if self.chance(0.5) else t
            return f"g_app({self.function(env, Ty('F', [u, t]), depth)},{const(u)})"
        if choice == 1:
            return f"g_twice({self.function(env, Ty('F', [t, t]), depth)},{const(t)})"
        if choice == 2:
            return f"g_pick({self.expression(env, BIT, 1)},{const(t)},{const(t)})"
        if choice == 3 and t.kind == "A":
            return f"g_rev({const(t)})"
        if choice == 4 and t.kind == "A":
            u = self.type(not t.classical, 0)
            return f"g_map({self.function(env, Ty('F', [u, t.args[0]]), depth)},{const(Ty('A', [u]))})"
        if choice == 5 and t.classical and t.kind != "F":
            u = self.type(False, 0)
            return f"g_fold({self.function(env, Ty('F', [t, u, t]), depth)},{const(t)},{const(Ty('A', [u]))})"
        if choice == 6:
            u, w = self.type(not t.classical, 0), self.type(not t.classical, 0)
            return f"g_comp({self.function(env, Ty('F', [u, t]), depth)},{self.function(env, Ty('F', [w, u]), depth)})({const(w)})"
        return None

    @staticmethod
    def vector_as():
        """What makes a vector that is written out one of the type: a length that is computed is another type to Silq."""
        return ":" if Ty.lengths is str else " coerce "

    # ---- Expressions ----
    def literal(self, t):
        if t.kind == "F":
            return self.function({}, t, 1)
        if t.kind == "M":
            return self.transform({}, t.args[0], 0)
        if t.kind in UNIONS:
            return f"g_{'len' if t.kind == 'L' else 'wide' if t.kind == 'W' else 'qlen'}({self.rng.randrange(3)}{f',({self.pick(0, 1)}:𝔹)' if t.kind == 'K' else ''})"
        if t.kind == "B":
            return f"({self.pick(0, 1)}:{t!r})"
        if t.kind == "N":
            return f"({self.rng.randrange(6)}:!ℕ)"
        if t.kind == "Z":
            return f"({self.rng.randrange(-5, 6)}:!ℤ)"
        if t.kind == "Q":
            return f"(({self.rng.randrange(-5, 6)}:!ℤ)/({self.rng.randrange(1, 5)}:!ℤ))"
        if t.kind in "UI":
            n = t.args[0]
            lo, hi = (0, 2 ** n) if t.kind == "U" else (-2 ** (n - 1), 2 ** (n - 1))
            return f"({self.rng.randrange(lo, hi)}:{t!r})"
        if t.kind == "T":
            return "(" + ",".join(self.literal(x) for x in t.args) + ("," if len(t.args) == 1 else "") + ")"
        if t.kind == "V":
            if self.chance(0.3):
                return f"vector({Ty.lengths(t.args[1])},{self.literal(t.args[0])})"
            return f"([{','.join(self.literal(t.args[0]) for _ in range(t.args[1]))}]{self.vector_as()}{t!r})"
        return f"([{','.join(self.literal(t.args[0]) for _ in range(self.pick(0, 1, 2, 3)))}]:{t!r})"

    def places(self, env, t):
        """Reads of variables and of components of them that have the type."""
        found = []

        def inside(text, u, depth):
            if u == t:
                found.append(text)
            if depth == 0:
                return
            if u.kind == "T":
                for i, x in enumerate(u.args):
                    inside(f"{text}[{i}]", x, depth - 1)
            elif u.kind == "V" and u.args[1]:
                inside(f"{text}[{self.rng.randrange(u.args[1])}]", u.args[0], depth - 1)
        for name, u in env.items():
            inside(name, u, 2)
            # (Only a variable of a union type can be indexed, not a component of that type.)
            if u.kind == "L" and t == NAT:
                found += [f"{name}[0]", f"{name}[{name}.length sub 1]"]
            if u.kind == "K" and t == QUBIT:
                found += [f"{name}[0]", f"{name}[{name}.length sub 1]"]
        return found

    def read(self, env, t):
        """A value of the type that leaves the variables as they are."""
        places = self.places(env, t)
        if places:
            place = self.rng.choice(places)
            return place if t.classical else f"dup({place})"
        return self.literal(t)

    def const(self, env, t):
        """The same where the value is only looked at."""
        places = self.places(env, t)
        return self.rng.choice(places) if places and self.chance(0.9) else self.literal(t)

    def integer(self, env, small=False):
        """A classical ℕ."""
        if small:
            return str(self.pick(0, 1, 1, 2, 2, 3))
        return self.expression(env, NAT, 1)

    def let(self, env, t, depth):
        """A value from a block with a variable of its own, which can print what it does."""
        name, u = self.fresh("l"), self.type(self.chance(0.3) and not t.classical, self.pick(0, 0, 1))
        body = [f"{name}:={self.expression(env, u, depth - 1)};"]
        inner = {**env, name: u}
        if u.classical and self.chance(0.3):
            body.append(f"{name}={self.expression(inner, u, depth - 1)};")
        if self.chance(0.3):
            body.append(f"print({self.expression({n: v for n, v in inner.items() if v.classical}, NAT, 1)});")
        return f"(let {{ {' '.join(body)} }} in {self.expression(inner, t, depth - 1)})"

    def expression(self, env, t, depth=2):
        """A value of the type, from what the variables have; lifted."""
        rng = self.rng
        if self.measuring and not self.sealed and not self.under and depth and t.kind in "BUITVA" and t.classical and self.chance(0.3):
            u = t.turned(True)
            if not u.classical:
                if t.kind == "A" and self.chance(0.4):
                    return f"g_found({self.expression(env, u, depth - 1)})"
                return f"g_look({self.const(env, u)})" if self.chance(0.5) else f"measure({self.expression(env, u, depth - 1)})"
        if depth == 0 or self.chance(0.25):
            return self.read(env, t)
        if self.focused and t.kind not in "MFLWK" and self.chance(0.1):
            return self.let(env, t, depth)
        sub = lambda u: self.expression(env, u, depth - 1)
        look = lambda u: self.const(env, u) if self.chance(0.5) else sub(u)
        usable = [h for h in self.helpers if h[2] == t and h[3] and all(c for _, c in h[1])]
        if usable and self.chance(0.35):
            name, parameters, _, _ = rng.choice(usable)
            return f"{name}({','.join(look(u) for u, _ in parameters)})"
        if self.extended:
            held = self.callable(env, t)
            if held and self.chance(0.4):
                name, parameters = rng.choice(held)
                return f"{name}({','.join(look(u) for u in parameters)})"
            if t.kind != "F" and self.chance(0.12):
                text = self.generic(env, t, depth - 1)
                if text:
                    return text
            if t.kind == "N" and self.chance(0.05):
                return f"g_len({sub(NAT)}){self.pick('.length', '[0]')}"
            if t.kind == "Z" and self.chance(0.05):
                return f"((g_wide({self.pick(0, 1, 2, 3)}){self.pick('+', '-', '·')}{rng.randrange(0, 9)}) as !ℤ)"
            if self.wider and self.chance(0.1):
                named = [n for n, u in env.items() if u.kind == {"N": "L", "Z": "W", "B": "K"}.get(t.kind, "?")]
                if named and (t.kind != "B" or t.quantum):
                    name = rng.choice(named)
                    return {"N": f"g_total({name})", "Z": f"({name} as !ℤ)", "B": f"g_parity({name})"}[t.kind]
        if t.kind == "M":
            return self.transform(env, t.args[0], depth - 1)
        if t.kind in "LWK":
            if self.chance(0.4):
                return self.read(env, t)
            if self.chance(0.2):
                return f"(if {sub(BIT)} then {sub(t)} else {sub(t)})"
            size = f"({sub(NAT)}%4)"
            return f"g_len({size})" if t.kind == "L" else f"g_wide({size})" if t.kind == "W" else f"g_qlen({size},{look(QUBIT)})"
        if t.kind == "F":
            return self.function(env, t, depth - 1) if self.chance(0.7) else self.read(env, t)
        if self.chance(0.08) and not t.kind == "Q":
            return f"(if {sub(BIT)} then {sub(t)} else {sub(t)})"
        if t.kind == "B":
            choice = rng.randrange(8)
            u = QUBIT if t.quantum and self.chance(0.8) else BIT
            if choice == 0:
                return f"(¬{look(t)})"
            if choice == 1:
                return f"({look(t)}⊕{look(u)})"
            if choice == 2:
                return f"({look(t)}&&{look(u)})"
            if choice == 3:
                return f"({look(u)}||{look(t)})"
            if choice in (4, 5):
                w = self.scalar(t.quantum)
                if t.quantum or w.kind in "BUI" or self.chance(0.7):
                    return f"({look(w)}{self.pick('==', '≠', '<', '≤', '>', '≥')}{look(w if self.chance(0.7) else w.turned(False))})"
            if choice == 6 and t.quantum:
                w = Ty("U", [self.pick(2, 3, 4)], True)
                return f"{self.const(env, w)}[{rng.randrange(w.args[0])}]" if self.places(env, w) else sub(t)
            return self.read(env, t)
        if t.kind in "NZ":
            choice = rng.randrange(9)
            if choice == 0:
                return f"({sub(t)}+{sub(t)})"
            if choice == 1:
                return f"({sub(t)}·{sub(t)})"
            if choice == 2:
                return f"({sub(t)} {'sub' if t.kind == 'N' else '-'} {sub(NAT)})"
            if choice == 3:
                return f"({sub(t)} div {rng.randrange(1, 5)})"
            if choice == 4:
                return f"({sub(t)}%{rng.randrange(1, 5)})"
            if choice == 5:
                arrays = [name for name, u in env.items() if u.kind in "AV"]
                if arrays:
                    return f"{rng.choice(arrays)}.length"
            if choice == 6 and t.kind == "N":
                return f"({sub(Ty('U', [self.pick(2, 3, 4)]))} as !ℕ)"
            if choice == 7:
                return f"({sub(NAT)}^{rng.randrange(0, 4)})"
            return self.read(env, t)
        if t.kind == "Q":
            return f"({sub(t)}{self.pick('+', '-', '·')}{sub(t if self.chance(0.6) else INT)})"
        if t.kind in "UI":
            choice = rng.randrange(7)
            u = t if self.chance(0.7) else t.turned(False)
            if choice in (0, 1):
                return f"({look(t)}{self.pick('+', '-', '·', '⊕', '&', '|')}{look(u)})"
            if choice == 2:
                return f"(~{look(t)})"
            if choice == 3 and t.quantum:
                return f"({look(t)}{self.pick('+', '-', '·')}{rng.randrange(0, 4)})"
            if choice == 4 and not t.quantum and t.kind == "U":
                return f"({look(t)} {self.pick('div', '%')} {rng.randrange(1, min(4, 2 ** t.args[0]))})"
            return self.read(env, t)
        if t.kind == "T":
            return "(" + ",".join(sub(x) for x in t.args) + ("," if len(t.args) == 1 else "") + ")"
        if t.kind == "V":
            element, n = t.args
            if self.chance(0.3):
                return f"vector({Ty.lengths(n)},{look(element)})"
            if self.chance(0.3):
                i = self.fresh("i")
                return f"([{self.expression({**env, i: NAT}, element, depth - 1)} for {i} in 0..{Ty.lengths(n)}]:{t!r})"
            return f"([{','.join(sub(element) for _ in range(n))}]{self.vector_as()}{t!r})"
        element = t.args[0]
        choice = rng.randrange(5)
        if choice == 0:
            return f"({sub(t)}~{sub(t)})"
        if choice == 1:
            i = self.fresh("i")
            return f"([{self.expression({**env, i: NAT}, element, depth - 1)} for {i} in 0..{self.pick(0, 1, 2, 3)}]:{t!r})"
        if choice == 2 and self.places(env, t):
            place = self.const(env, t)
            return f"({'dup(' if not t.classical else ''}{place}[{self.pick(0, 0, 1)}..{place}.length]{')' if not t.classical else ''}:{t!r})"
        if choice == 3:
            return f"array({self.pick(0, 1, 2, 3)},{look(element)})"
        return f"([{','.join(sub(element) for _ in range(self.pick(0, 1, 2)))}]:{t!r})"

    # ---- Statements ----
    def block(self, env, count, depth):
        """Statements that leave the same variables behind, of the same types."""
        inner = dict(env)
        lines = []
        for _ in range(count):
            lines += self.statement(inner, depth, inside=True)
        for name in [name for name in inner if name not in env]:
            # What the block made ends in it.
            lines += [f"measure({name});" if False else ""]
        return " ".join(x for x in lines if x)

    def changeable(self, env, quantum=None):
        return [name for name, t in env.items() if name not in self.reading and (quantum is None or t.classical != quantum)]

    def statement(self, env, depth, inside=False):
        rng = self.rng
        kinds = ["gate"] * 5 + ["update"] * 5 + ["component"] * 3 + ["call"] * 3 + ["phase", "swap", "with"]
        if not self.under:
            kinds += ["print", "assign", "assign", "assign"]
        else:
            kinds += ["print"]
        if not inside:
            kinds += ["define"] * 4 + ["define classical"] * 3 + ["function", "unpack", "append", "append", "undo"]
        if depth > 0:
            kinds += ["if classical"] * 2 + ["if quantum"] * 3 + ["for"] * 2 + ["while", "repeat"]
        if self.extended:
            if not inside:
                kinds += ["define function"] * 3 + ["define functions"] * 2
            if not self.under:
                kinds += ["wrap function"] * 3 + ["exchange"] * 2
            kinds += ["undo call"] * 3
        if self.wider:
            if not inside:
                kinds += ["define transform"] * 3 + ["define transforms"] * 2
            if not self.under:
                kinds += ["wrap transform"] * 2
            kinds += ["apply"] * 5 + ["temporary"] * 3 + ["call many"] * 4 + ["union"] * 3 + ["swap call"]
        if self.focused:
            kinds = ["gate"] * 3 + ["component"] * 5 + ["update"] * 2 + ["call"] * 4 + ["apply"] * 3 + ["undo call"] * 2 + ["swap"] * 2 \
                + ["swap call"] + ["call many"] * 3 + ["whole"] * 5 + ["temporary", "with", "phase", "print"]
            if depth > 0:
                kinds += ["if quantum"] * 12 + ["if classical"] * 3 + ["for"] * 4 + ["repeat"]
            if not self.under:
                kinds += ["assign", "exchange"]
        if self.measuring and not self.sealed and not self.under:
            kinds += ["measure"] * 4
        kind = rng.choice(kinds)
        quantum = self.changeable(env, True)
        if kind == "measure" and not quantum:
            kind = "print"
        if kind == "measure":
            name = rng.choice(quantum)
            if inside or env[name].kind == "K" or self.chance(0.4):
                return [f"{name}:=(measure({name}):{env[name]!r});"]
            env[name] = env[name].turned(False)
            return [f"{name}:=measure({name});"]
        classical = [name for name in self.changeable(env, False)] if not self.under else []
        if kind == "define":
            name, t = self.fresh(), self.type(True)
            text = f"{name}:={self.expression(env, t)};"
            env[name] = t
            return [text]
        if kind == "define classical":
            name, t = self.fresh("c"), self.type(False)
            text = f"{name}:={self.expression(env, t)};"
            env[name] = t
            return [text]
        if kind == "define function":
            name, t = self.fresh("g"), self.function_type()
            text = f"{name}:={self.function(env, t, 2)};"
            env[name] = t
            return [text]
        if kind == "define functions":
            name, t, n = self.fresh("g"), self.function_type(), self.pick(1, 2, 2, 3)
            array = self.chance(0.6)
            text = f"{name}:=[{','.join(self.function(env, t, 1) for _ in range(n))}]{f':{Ty(chr(65), [t])!r}' if array else ''};"
            env[name] = Ty("A", [t]) if array else Ty("V", [t, n])
            return [text]
        if kind == "wrap function":
            # A variable, or a component, is given a function that uses what it held.
            names = [n for n in classical if env[n].kind == "F" or env[n].kind in "AV" and env[n].args[0].kind == "F" and (env[n].kind == "A" or env[n].args[1])]
            if not names:
                return []
            name = rng.choice(names)
            t, place = env[name], name
            if t.kind != "F":
                place, t = f"{name}[{rng.randrange(t.args[1]) if t.kind == 'V' else 0}]", t.args[0]
            old = self.fresh("o")
            inner = dict(env)
            if self.chance(0.8):
                inner[old] = t
            guard = f"if {name}.length>0" if env[name].kind == "A" else "repeat 1"
            return [f"{guard} {{ {old}:={place}; {place}={self.function(inner, t, 2)}; }}"]
        if kind == "define transform":
            name, t = self.fresh("m"), Ty("M", [self.type(True, self.pick(0, 0, 1))])
            text = f"{name}:={self.transform(env, t.args[0], 2)};"
            env[name] = t
            return [text]
        if kind == "define transforms":
            name, t, n = self.fresh("m"), Ty("M", [self.type(True, self.pick(0, 0, 1))]), self.pick(1, 2, 2, 3)
            text = f"{name}:=[{','.join(self.transform(env, t.args[0], 1) for _ in range(n))}]{self.vector_as()}{Ty('V', [t, n])!r};"
            env[name] = Ty("V", [t, n])
            return [text]
        if kind == "wrap transform":
            names = [n for n in classical if env[n].kind == "M" or env[n].kind == "V" and env[n].args[0].kind == "M" and env[n].args[1]]
            if not names:
                return []
            name = rng.choice(names)
            t, place = env[name], name
            if t.kind != "M":
                place, t = f"{name}[{rng.randrange(t.args[1])}]", t.args[0]
            old, x = self.fresh("o"), self.fresh("x")
            inner = self.transform({**env, old: t}, t.args[0], 1)
            again = f"(λ({x}:{t.args[0]!r})mfree⇒{self.pick(f'{old}({x})', f'reverse({old})({x})', f'{old}({inner}({x}))', f'{inner}({old}({x}))')})"
            return [f"repeat {self.pick(1, 1, 2)} {{ {old}:={place}; {place}={again}; }}"]
        if kind == "apply":
            # A function that is a value is applied to a variable, perhaps under a condition or in a loop.
            places = [(n, env[n]) for n in quantum] + [(p, QUBIT) for n in quantum for p in self.places({n: env[n]}, QUBIT)]
            if not places:
                return []
            place, t = rng.choice(places)
            others = {n: u for n, u in env.items() if not re.match(rf"{n}\b", place)}
            if t.kind == "A":
                return [f"{place}:=g_each({self.transform(others, t.args[0], 1)},{place});"]
            f = self.transform(others, t, 1)
            form = rng.randrange(6)
            if form == 0:
                return [f"{place}:=g_power({f},{self.pick(0, 1, 2, 3)},{place});"]
            if form == 1:
                return [f"{place}:=g_under({self.const(others, QUBIT)},{f},{place});"]
            if form == 2:
                return [f"{place}:=reverse({f})({place});"]
            if form == 3:
                return [f"{place}:=g_apply({f},{place});"]
            return [f"{place}:={f}({place});"]
        if kind == "temporary":
            # A variable that ends with its block: what it holds is uncomputed.
            name, t = self.fresh("w"), self.type(True, 1)
            value = self.expression(env, t, 1)
            read = [n for n in env if re.search(rf"\b{n}\b", value)] + [name]
            self.reading += read
            body = " ".join(x for _ in range(self.pick(1, 2)) for x in self.statement({**env, name: t}, 0, inside=True))
            del self.reading[len(self.reading) - len(read):]
            return [f"{self.pick('repeat 1', 'if (1:!𝔹)', f'if {self.expression(env, BIT, 1)}', f'for {self.fresh(chr(105))} in 0..2')} {{ {name}:={value}; {body} }}"]
        if kind == "swap call":
            pairs = [(a, b) for a in quantum for b in quantum if a < b and env[a] == env[b]]
            if pairs:
                a, b = rng.choice(pairs)
                return [f"({a},{b}):=g_swap({a},{b});"]
            return []
        if kind == "union":
            names = [n for n in quantum + classical if env[n].kind in "LWK"]
            if not names:
                return []
            name = rng.choice(names)
            t = env[name]
            others = {n: u for n, u in env.items() if n != name}
            if t.kind == "W":
                return [f"{name}{self.pick('+=', '-=')}{rng.randrange(4)};" if self.chance(0.6) else f"{name}={self.expression(env, t, 1)};"]
            index = self.pick("0", f"{name}.length sub 1")
            if t.kind == "L":
                return [f"{name}[{index}]{self.pick('=', '+=')}{self.expression(others, NAT, 1)};" if self.chance(0.6) else f"{name}={self.expression(env, t, 1)};"]
            return [f"{name}[{index}]:={self.pick('H', 'X', 'Z')}({name}[{index}]);" if self.chance(0.6) else f"{name}[{index}]⊕={self.expression(others, QUBIT, 1)};"]
        if kind == "whole":
            # The variable is defined as a whole: by itself, by its components, or as one of two values.
            if not quantum:
                return []
            name = rng.choice(quantum)
            t = env[name]
            if t.kind in "TV" and self.chance(0.6):
                parts = t.args if t.kind == "T" else [t.args[0]] * t.args[1]
                if parts:
                    new = [self.fresh("e") for _ in parts]
                    inner = {**{n: u for n, u in env.items() if n != name}, **dict(zip(new, parts))}
                    body = " ".join(x for _ in range(self.pick(0, 1, 1, 2)) for x in self.statement(inner, 0, inside=True))
                    made = f"({','.join(new)}{',' if len(new) == 1 else ''})"
                    return [f"{made}:={name}; {body} {name}:={made if t.kind == 'T' else made + self.vector_as() + repr(t)};"]
            if self.chance(0.3):
                return [f"{name}:=if {self.expression({n: u for n, u in env.items() if n != name}, BIT, 1)} then {name} else {self.transform({}, t, 1)}({name});"]
            return [f"{name}:={self.pick(name, f'(λ(x:{t!r})mfree⇒x)({name})')};"]
        if kind == "call many":
            usable = list(self.many)
            rng.shuffle(usable)
            for name, own, extra in usable:
                chosen = []
                for t in own:
                    names = [n for n in quantum if env[n] == t and n not in chosen]
                    if not names:
                        break
                    chosen.append(rng.choice(names))
                if len(chosen) < len(own):
                    continue
                others = {n: x for n, x in env.items() if n not in chosen}
                arguments = ",".join(chosen + [self.const(others, u) for u in extra])
                targets = "(" + ",".join(chosen) + ("," if len(chosen) == 1 else "") + ")"
                back = f" {targets}:=reverse({name})({targets if len(chosen) == 1 or extra else ','.join(chosen)}{''.join(',' + a for a in arguments.split(',')[len(chosen):])});" if name in self.invertible and self.chance(0.3) and all("," not in self.literal(u) for u in extra) else ""
                return [f"{targets}:={name}({arguments});{back}"]
            return []
        if kind == "exchange":
            names = [n for n in classical if env[n].kind == "V" and env[n].args[1] > 1 or env[n].kind == "T" and len(env[n].args) > 1 and env[n].args[0] == env[n].args[1]]
            if names and self.chance(0.7):
                name = rng.choice(names)
                i, j = rng.sample(range(env[name].args[1]), 2) if env[name].kind == "V" else (0, 1)
                return [f"({name}[{i}],{name}[{j}]):=({name}[{j}],{name}[{i}]);"]
            pairs = [(a, b) for a in classical for b in classical if a < b and env[a] == env[b]]
            if pairs:
                a, b = rng.choice(pairs)
                return [f"({a},{b}):=({b},{a});"]
            return []
        if kind == "undo call":
            # A function is run, and then backwards, or only backwards.
            usable = [h for h in self.helpers if h[0] in self.invertible]
            rng.shuffle(usable)
            for name, parameters, result, _ in usable:
                names = [n for n in quantum if env[n] == parameters[0][0]]
                if not names:
                    continue
                variable = rng.choice(names)
                others = {n: x for n, x in env.items() if n != variable}
                rest = "".join("," + self.const(others, u) for u, _ in parameters[1:])
                back = f"{variable}:=reverse({name})({variable}{rest});"
                if self.chance(0.3):
                    new = self.fresh("b")
                    back = f"{name}({new}{rest}):={variable}; {variable}:={new};"
                between = " ".join(self.statement(dict(others), 0, inside=True)) if self.chance(0.4) and rest == "" else ""
                return [f"{variable}:={name}({variable}{rest}); {between} {back}" if self.chance(0.6) else back]
            return []
        if kind == "gate":
            qubits = [p for n in quantum for p in self.places({n: env[n]}, QUBIT)]
            if not qubits:
                return []
            place = rng.choice(qubits)
            gate = self.pick("H", "H", "X", "Y", "Z", "rotY(π/3,", "rotX(1/2,", "rotZ(1/3,")
            return [f"{place}:={gate}{'' if gate.endswith(',') else '('}{place});"]
        if kind == "phase":
            condition = self.expression(env, QUBIT, 1)
            return [f"if {condition} {{ phase({self.pick('π', 'π/2', 'π/3', '1/2')}); }}"]
        if kind == "update":
            names = [n for n in quantum + classical if env[n].kind in "BUINZ"]
            if not names:
                return []
            name = rng.choice(names)
            t = env[name]
            others = {n: u for n, u in env.items() if n != name}
            value = self.expression(others, t if t.quantum and self.chance(0.6) else t.turned(False), 1)
            if t.kind == "B":
                return [f"{name}⊕={value};"]
            if t.kind == "N":
                return [f"{name}{self.pick('+=', '·=')}{value};"]
            return [f"{name}{self.pick('+=', '-=') if t.kind in 'UI' or self.chance(0.7) else '·='}{value};"]
        if kind == "component":
            names = [n for n in quantum + classical if env[n].kind in "TV"]
            if not names:
                return []
            name = rng.choice(names)
            t = env[name]
            index = rng.randrange(len(t.args) if t.kind == "T" else t.args[1])
            u = t.args[index] if t.kind == "T" else t.args[0]
            others = {n: x for n, x in env.items() if n != name}
            if u.kind == "B" and (u.quantum or not self.under):
                return [f"{name}[{index}]⊕={self.expression(others, u.turned(False) if not u.quantum or self.chance(0.4) else u, 1)};"]
            if u.kind in "UIZ" and (u.quantum or not self.under):
                return [f"{name}[{index}]{self.pick('+=', '-=')}{self.expression(others, u.turned(False) if not u.quantum or self.chance(0.4) else u, 1)};"]
            if u.classical and not self.under:
                return [f"{name}[{index}]={self.expression(env, u, 1)};"]
            return []
        if kind == "assign":
            if not classical:
                return []
            name = rng.choice(classical)
            return [f"{name}={self.expression(env, env[name])};"]
        if kind == "print":
            t = self.type(False, 1)
            return [f"print({self.expression(env, t, 1)});"]
        if kind == "swap":
            names = [n for n in quantum if env[n].kind == "V" and env[n].args[1] > 1]
            if names and self.chance(0.6):
                name = rng.choice(names)
                i, j = rng.sample(range(env[name].args[1]), 2)
                return [f"({name}[{i}],{name}[{j}]):=({name}[{j}],{name}[{i}]);"]
            pairs = [(a, b) for a in quantum for b in quantum if a < b and env[a] == env[b]]
            if pairs:
                a, b = rng.choice(pairs)
                return [f"({a},{b}):=({b},{a});"]
            return []
        if kind == "with":
            qubits = [n for n in quantum if env[n] == QUBIT]
            if len(qubits) < 1:
                return []
            name = self.fresh("w")
            source = self.expression(env, QUBIT, 1)
            target = rng.choice(qubits)
            if target in source:
                return []
            return [f"with {{ {name}:={source}; }} do {{ if {name} {{ {target}:={self.pick('H', 'X', 'Z')}({target}); }} }}"]
        if kind == "call":
            usable = [h for h in self.helpers if h[2] is not None and any(not c for _, c in h[1])]
            rng.shuffle(usable)
            for name, parameters, result, _ in usable:
                # (A parameter that is consumed comes back as the result.)
                target = [i for i, (_, c) in enumerate(parameters) if not c][0]
                names = [n for n in quantum + classical if env[n] == parameters[target][0]]
                if not names:
                    continue
                variable = rng.choice(names)
                others = {n: x for n, x in env.items() if n != variable}
                arguments = [variable if i == target else self.const(others, u) for i, (u, _) in enumerate(parameters)]
                return [f"{variable}:={name}({','.join(arguments)});"]
            return []
        if kind == "function":
            return self.nested(env)
        if kind == "unpack":
            names = [n for n in self.changeable(env) if env[n].kind in "TV" and (len(env[n].args) if env[n].kind == "T" else env[n].args[1])]
            if not names:
                return []
            name = rng.choice(names)
            t = env.pop(name)
            parts = t.args if t.kind == "T" else [t.args[0]] * t.args[1]
            new = [self.fresh() for _ in parts]
            env.update(zip(new, parts))
            return [f"({','.join(new)}{',' if len(new) == 1 else ''}):={name};"]
        if kind == "append":
            names = [n for n in self.changeable(env) if env[n].kind == "A"]
            if not names:
                return []
            name = rng.choice(names)
            others = {n: x for n, x in env.items() if n != name}
            element = env[name].args[0]
            if self.chance(0.5):
                return [f"{name}~=[{self.expression(others, element, 1)}];"]
            return [f"for {self.fresh('i')} in 0..{self.pick(1, 2)} {{ {name}~=[{self.expression(others, element, 1)}]; }}"]
        if kind == "undo":
            # A value that is made and forgotten again.
            name, t = self.fresh("u"), self.type(True, 1)
            value = self.expression(env, t, 1)
            return [f"{name}:={value};", f"forget({name}={value});"]
        if kind == "if classical":
            condition = self.expression(env, BIT)
            then = self.block(env, self.pick(1, 2, 3), depth - 1)
            other = self.block(env, self.pick(1, 2), depth - 1) if self.chance(0.4) else None
            return [f"if {condition} {{ {then} }}" + (f" else {{ {other} }}" if other is not None else "")]
        if kind == "if quantum":
            condition = self.expression(env, QUBIT, self.pick(0, 1, 1, 2))
            read = [n for n in env if re.search(rf"\b{n}\b", condition)]
            self.reading += read
            self.under += 1
            then = self.block(env, self.pick(1, 2, 3), depth - 1)
            other = self.block(env, self.pick(1, 2), depth - 1) if self.chance(0.8 if self.focused else 0.4) else None
            self.under -= 1
            del self.reading[len(self.reading) - len(read):]
            return [f"if {condition} {{ {then} }}" + (f" else {{ {other} }}" if other is not None else "")]
        if kind == "for":
            i = self.fresh("i")
            lo, hi = self.pick(0, 0, 1), self.pick(1, 2, 3)
            body = self.block({**env, i: NAT}, self.pick(1, 2, 3), depth - 1) if False else self.loop(env, i, depth)
            return [f"for {i} in {self.pick(f'{lo}..{hi}', f'[{lo}..{hi})', f'({hi}..-1..{lo}]')} {{ {body} }}"]
        if kind == "repeat":
            return [f"repeat {self.pick(1, 2, 3)} {{ {self.block(env, self.pick(1, 2, 3), depth - 1)} }}"]
        if kind == "while":
            if self.under or inside:
                return []
            k = self.fresh("k")
            body = self.block(env, self.pick(1, 2), depth - 1)
            env[k] = NAT
            return [f"{k}:=0:!ℕ;", f"while {k}<{self.pick(1, 2, 3)} {{ {body} {k}+=1; }}"]
        raise AssertionError(kind)

    def loop(self, env, i, depth):
        self.reading.append(i)
        text = self.block({**env, i: NAT}, self.pick(1, 2, 3), depth - 1)
        self.reading.pop()
        return text

    # ---- Functions ----
    def helper(self, env=None, of=None):
        # (It can say that it is lifted or can be run backwards.)
        self.sealed += 1
        made = self.make_helper(env, of)
        self.sealed -= 1
        return made

    def make_helper(self, env=None, of=None):
        """A function: one that gives a value made from what it looks at, or one
        that changes what it is handed (always for the type `of`, if one is
        given). With `env` it can use those variables."""
        rng = self.rng
        name = self.fresh("f")
        around = env or {}
        if of is None and self.chance(0.5):
            parameters = [(self.type(self.chance(0.6), 1), True) for _ in range(self.pick(1, 2, 2))]
            names = [self.fresh("p") for _ in parameters]
            quantum = any(not t.classical for t, _ in parameters)
            result = self.type(quantum and self.chance(0.8), 1)
            scope = {**around, **{n: t for n, (t, _) in zip(names, parameters)}}
            head = ",".join(f"const {n}:{t!r}" for n, (t, _) in zip(names, parameters))
            say = f"print({self.expression({n: t for n, t in scope.items() if t.classical}, NAT, 1)}); " if self.chance(0.25) else ""
            text = f"def {name}({head})lifted:{result!r}{{ {say}return {self.expression(scope, result)}; }}"
            return text, (name, parameters, result, True)
        t = of or self.type(True, 1)
        extra = [(self.type(self.chance(0.6), 0), True) for _ in range(self.pick(0, 1, 1))]
        own, names = self.fresh("p"), [self.fresh("p") for _ in extra]
        scope = {**around, own: t, **{n: u for n, (u, _) in zip(names, extra)}}
        saved = self.reading, self.under
        self.reading, self.under = list(around) + names, 0
        body = " ".join(x for _ in range(self.pick(1, 2, 3)) for x in self.statement(scope, 1, inside=True))
        if self.extended and self.chance(0.35):
            # It can return before the end: under a condition, in a loop.
            others = {n: u for n, u in scope.items() if n != own}
            early = lambda: f"if {self.expression(others, QUBIT if self.chance(0.7) else BIT, 1)} {{ {' '.join(self.statement(dict(scope), 0, inside=True))} return {own}; }}"
            if self.chance(0.6):
                i = self.fresh("i")
                others = {**others, i: NAT}
                body += f" for {i} in 0..{self.pick(1, 2, 3)} {{ {early()} {' '.join(self.statement(dict(scope), 1, inside=True))} }}"
            else:
                body += f" {early()} {' '.join(self.statement(dict(scope), 1, inside=True))}"
        self.reading, self.under = saved
        head = ",".join([f"{own}:{t!r}"] + [f"const {n}:{u!r}" for n, (u, _) in zip(names, extra)])
        text = f"def {name}({head}){self.pick('mfree', 'mfree', '')}{{ {body} return {own}; }}"
        if ")mfree{" in text:
            self.invertible.add(name)
        return text, (name, [(t, False)] + extra, t, False)

    def many_values(self, env=None, of=None):
        """A function that is handed some values, looks at others, and gives those back, perhaps before its end."""
        self.sealed += 1
        made = self.make_many_values(env, of)
        self.sealed -= 1
        return made

    def make_many_values(self, env, of):
        name, around = self.fresh("h"), env or {}
        own = [self.type(True, self.pick(0, 0, 1)) for _ in range(self.pick(1, 2, 2, 3))] if of is None else [of, self.pick(of, QUBIT)][:self.pick(1, 2)]
        extra = [self.type(self.chance(0.7), 0) for _ in range(self.pick(1, 1, 2))]
        owned, read = [self.fresh("p") for _ in own], [self.fresh("p") for _ in extra]
        scope = {**around, **dict(zip(owned, own)), **dict(zip(read, extra))}
        saved = self.reading, self.under
        self.reading, self.under = list(around) + read, 0
        result = "(" + ",".join(owned) + ("," if len(owned) == 1 else "") + ")"

        def some(count, depth, more={}):
            return " ".join(x for _ in range(count) for x in self.statement({**scope, **more}, depth, inside=True))

        def early(more={}):
            seen = {**{n: u for n, u in scope.items() if n not in owned}, **more}
            return f"if {self.expression(seen, QUBIT if self.chance(0.75) else BIT, 1)} {{ {some(self.pick(0, 1, 2), 0, more)} return {result}; }}"

        def loop(depth, more={}):
            i = self.fresh("i")
            inner = {**more, i: NAT}
            self.reading.append(i)
            parts = [self.pick(early, early, lambda m: some(1, 1, m))(inner) for _ in range(self.pick(1, 2))]
            if depth and self.chance(0.4):
                parts.insert(self.pick(0, 1), loop(depth - 1, inner))
            parts.append(some(self.pick(0, 1), 1, inner))
            self.reading.remove(i)
            return f"for {i} in 0..{self.pick(1, 2, 2, 3)} {{ {' '.join(parts)} }}"
        body = [some(self.pick(0, 1, 2), 1)]
        for _ in range(self.pick(1, 1, 2)):
            body.append(loop(1) if self.chance(0.6) else early())
            body.append(some(self.pick(0, 1), 1))
        self.reading, self.under = saved
        head = ",".join([f"{n}:{t!r}" for n, t in zip(owned, own)] + [f"const {n}:{t!r}" for n, t in zip(read, extra)])
        mfree = self.pick("mfree", "mfree", "")
        return f"def {name}({head}){mfree}{{ {' '.join(x for x in body if x)} return {result}; }}", (name, own, extra)

    def nested(self, env):
        visible = {n: t for n, t in env.items() if self.chance(0.5) and n not in self.reading}
        text, helper = self.helper({n: t for n, t in visible.items()})
        self.helpers.append(helper)
        return [text]

    def make_focused(self):
        """A few variables, most of them of one type, and what happens to them."""
        lines, env, body = [], {}, []
        while True:
            # (Mostly without classical components, which no early return can give back, and without lengths that a block can change.)
            t = self.type(True, self.pick(1, 2, 2))
            if "!" in repr(t) and self.chance(0.8) or re.search(r"\[\]|⋃", repr(t)) and self.chance(0.75):
                continue
            if not t.classical and (t.kind in "TA" or t.kind == "V" and t.args[1] > 1 or t.kind in "UIK" and self.chance(0.3)):
                break
        for text, helper, to in [(*self.helper(of=t), self.helpers) for _ in range(self.pick(1, 2, 2))] + [(*self.many_values(of=t), self.many) for _ in range(self.pick(0, 1, 1))]:
            helper_name = f"{self.name}_{helper[0]}"
            lines.append(re.sub(rf"\b{helper[0]}\b", helper_name, text))
            to.append((helper_name,) + helper[1:])
            if helper[0] in self.invertible:
                self.invertible.add(helper_name)
        for _ in range(self.pick(1, 1, 2)):
            name = self.fresh()
            body.append(f"{name}:={self.literal(t)};")
            env[name] = t
        for _ in range(self.pick(1, 2, 2, 3)):
            name = self.fresh("q")
            body.append(f"{name}:={self.pick('H(', 'H(', 'rotY(π/3,')}0:𝔹);")
            env[name] = QUBIT
        if self.chance(0.3):
            name, u = self.fresh("c"), self.type(False, 1)
            body.append(f"{name}:={self.literal(u)};")
            env[name] = u
        for _ in range(self.rng.randrange(2, 8)):
            body += self.statement(env, self.pick(1, 2, 2, 3))
        lines.append(f"def {self.name}(){{ {' '.join(x for x in body if x)} return ({','.join(env)}{',' if len(env) == 1 else ''}); }}")
        return lines

    def make(self):
        if self.focused:
            return self.make_focused()
        rng = self.rng
        lines = []
        for _ in range(self.pick(0, 1, 2, 2)):
            text, helper = self.helper()
            helper_name = f"{self.name}_{helper[0]}"
            lines.append(re.sub(rf"\b{helper[0]}\b", helper_name, text))
            self.helpers.append((helper_name,) + helper[1:])
            if helper[0] in self.invertible:
                self.invertible.add(helper_name)
        for _ in range(self.pick(1, 1, 2) if self.wider else 0):
            text, helper = self.many_values()
            helper_name = f"{self.name}_{helper[0]}"
            lines.append(re.sub(rf"\b{helper[0]}\b", helper_name, text))
            self.many.append((helper_name,) + helper[1:])
        env = {}
        body = []
        for _ in range(self.pick(1, 2, 3)):
            name, t = self.fresh(), self.type(True)
            body.append(f"{name}:={self.literal(t)};")
            env[name] = t
        if self.chance(0.7):
            name = self.fresh("q")
            body.append(f"{name}:=H(0:𝔹);")
            env[name] = QUBIT
        for _ in range(rng.randrange(3, 12)):
            body += self.statement(env, 2)
        # (Functions are printed too, but seldom: with what they hold.)
        names = [n for n, t in env.items() if "→" not in repr(t) or self.chance(0.1)] or list(env)
        lines.append(f"def {self.name}(){{ {' '.join(x for x in body if x)} return ({','.join(names)}{',' if len(names) == 1 else ''}); }}")
        return lines


class Handing:
    """Functions that are handed arrays, copy them, change what they have
    copied, and hand it on, as a program does that has a large state: `w` in
    `w=f(w)` is not used any more after that, in `v:=f(w); return (v,w);` it
    is. What is alive at the end is returned. With `more`, parameters are not
    all `const`, and arrays are gone through, looked at in comprehensions, and
    held by functions that are defined on the way."""

    def __init__(self, rng, name, again=False, more=False):
        self.rng, self.name, self.again, self.more = rng, name, again, more
        self.gone = set()  # names of variables of blocks that have ended
        self.number = rng.choice(["!ℕ", "!int[16]", "!ℤ", "int[16]"] if more else ["!ℕ", "!int[16]", "int[16]", "int[16]", "!ℤ"])
        flat, fixed, nested = ("array",), ("vector",), ("array", ("array",))
        pair = ("tuple", rng.choice([flat, fixed]), rng.choice([flat, fixed, nested]))
        self.types = [flat, fixed, nested, pair, pair, ("tuple", fixed, flat, rng.choice([nested, pair])), ("array", pair)]
        self.types = rng.sample(self.types, 4) + [pair]
        self.functions = []
        self.made = 0

    def spell(self, t):
        if t[0] == "number":
            return self.number
        if t[0] == "vector":
            return f"{self.number}^4"
        if t[0] == "array":
            inside = self.spell(t[1]) if len(t) > 1 else self.number
            return f"({inside})[]" if "×" in inside else f"{inside}[]"
        return "×".join(f"({self.spell(x)})" if x[0] == "tuple" else self.spell(x) for x in t[1:])

    def inside(self, t):
        return t[1] if len(t) > 1 else ("number",)

    def fresh(self, prefix="v", scope=None):
        if self.again and scope and self.chance(0.6):
            free = sorted(self.gone - set(scope.variables) - set(scope.indices))
            if free:
                name = self.rng.choice(free)
                self.gone.discard(name)
                return name
        self.made += 1
        return f"{prefix}{self.made}"

    def chance(self, p):
        return self.rng.random() < p

    def index(self, scope):
        return self.rng.choice(scope.indices + [str(self.rng.randrange(4))])

    def places(self, scope, of=None, changed=False):
        """What can be named: the variables, and components of them. (`changed`: only what can be assigned to.)"""
        found = []

        def go(text, t, depth):
            if of is None or t == of:
                found.append((text, t))
            if depth == 3 or t[0] == "number":
                return
            if t[0] == "tuple":
                for k, x in enumerate(t[1:]):
                    go(f"{text}[{k}]", x, depth + 1)
            elif t[0] == "vector":
                go(f"{text}[{self.index(scope)}%4]", ("number",), depth + 1)
            else:
                go(f"{text}[{self.index(scope)}%{text}.length]", self.inside(t), depth + 1)
        for name, t in scope.variables.items():
            if not (changed and name in scope.lent):
                go(name, t, 0)
        return found

    def settled(self, text):
        """What a component is called once the places in arrays that it mentions have
        names, and the definitions of those: an array cannot be asked for its
        length while a component of it is replaced."""
        done, rest = re.match(r"(\w+)(.*)", text).groups()
        said, made = done, []
        while rest:
            depth = 0
            for end, c in enumerate(rest):
                depth += (c == "[") - (c == "]")
                if not depth:
                    break
            index, rest = rest[1:end], rest[end + 1:]
            place = index
            if ".length" in index:
                place = self.fresh("j")
                made.append(f"{place}:={index.replace(said, done)};")
            said, done = f"{said}[{index}]", f"{done}[{place}]"
        return " ".join(made), done

    def amount(self, scope):
        """A number."""
        rng = self.rng
        if self.more and self.chance(0.3):
            local = [f for f in scope.functions if f[1] == ("number",)]
            if local and self.chance(0.7):
                return f"{rng.choice(local)[0]}({self.index(scope)})"
            arrays = [text for text, t in self.places(scope) if t == ("array",)]
            if arrays and self.chance(0.4):
                return f"{self.name}_total([x+{rng.randrange(3)} for x in {rng.choice(arrays)}])"
            if self.chance(0.5):
                j = self.fresh("j")
                return f"{self.name}_sum(λ({j}:!ℕ){'lifted' if self.number == 'int[16]' else ''}⇒{self.amount(Scope(scope.variables, scope.lent, scope.indices + [j], scope.functions))},{rng.randrange(4)})"
        found = self.places(scope, ("number",))
        if found and self.chance(0.6):
            return rng.choice(found)[0]
        if self.chance(0.2):
            whole = self.places(scope)
            text, t = rng.choice(whole) if whole else ("", ("number",))
            if t[0] in ("array", "vector") and len(t) == 1:
                return f"{self.name}_total({text})" if t[0] == "array" else f"({text}[0]+{text}[3])"
        return f"({rng.randrange(9)}:{self.number})"

    def literal(self, t):
        rng = self.rng
        if t[0] == "number":
            return f"({rng.randrange(9)}:{self.number})"
        if t[0] == "vector":
            return f"(({','.join(str(rng.randrange(9)) for _ in range(4))}):{self.number}^4)"
        if t[0] == "array":
            return f"([{','.join(self.literal(self.inside(t)) for _ in range(rng.randrange(1, 4)))}]:{self.spell(t)})"
        return f"({','.join(self.literal(x) for x in t[1:])})"

    def value(self, scope, t, depth=0):
        """An expression of a type."""
        rng = self.rng
        kinds = ["place"] * 4 + ["dup"] * 3 + ["literal"]
        if depth < 3:
            kinds += ["call"] * 6 + (["parts"] * 3 if t[0] == "tuple" else []) + ["pick"] + (["join", "slice"] if t[0] == "array" else [])
            kinds += ["fill"] * 3 if self.again and t[0] == "array" and len(t) > 1 else []
            kinds += ["local"] * 4 + ["part"] * 3 + ["each"] * 3 if self.more else []
        for _ in range(8):
            kind = rng.choice(kinds)
            if kind == "local":
                found = [f for f in scope.functions if f[1] == t]
                if found:
                    return f"{rng.choice(found)[0]}({self.index(scope)})"
            elif kind == "part":
                found = [(f, k) for f in self.functions if f[2][0] == "tuple" for k, x in enumerate(f[2][1:]) if x == t]
                if found:
                    f, k = rng.choice(found)
                    return f"{self.call(scope, f, depth + 1)}[{k}]"
            elif kind == "each" and t[0] == "array":
                inside = self.inside(t)
                if self.chance(0.5):
                    found = self.places(scope, t)
                    if found:
                        x = self.fresh("x")
                        within = Scope({**scope.variables, x: inside}, scope.lent | {x}, scope.indices, scope.functions)
                        return f"[{self.amount(within) if inside == ('number',) else self.owned(within, inside, depth + 1)} for {x} in {rng.choice(found)[0]}]"
                j = self.fresh("j")
                within = Scope(scope.variables, scope.lent, scope.indices + [j], scope.functions)
                return f"([{self.amount(within) if inside == ('number',) else self.owned(within, inside, depth + 1)} for {j} in 0..{rng.randrange(1, 4)}]:{self.spell(t)})"
            elif kind in ("place", "dup"):
                found = self.places(scope, t)
                if found:
                    text = rng.choice(found)[0]
                    return text if kind == "place" else f"dup({text})"
            elif kind == "call":
                known = [f for f in self.functions if f[2] == t]
                if known:
                    return self.call(scope, rng.choice(known), depth + 1)
            elif kind == "parts":
                return f"(({','.join(self.value(scope, x, depth + 1) for x in t[1:])}):{self.spell(t)})"
            elif kind == "pick":
                return f"(if {self.condition(scope)} then {self.owned(scope, t, depth + 1)} else {self.owned(scope, t, depth + 1)})"
            elif kind == "fill":
                return f"{rng.choice(['array', 'vector'])}({rng.randrange(1, 4)},{self.value(scope, t[1], depth + 1)})"
            elif kind == "join":
                found = self.places(scope, t)
                if len(found) > 1:
                    a, b = rng.choice(found)[0], rng.choice(found)[0]
                    return f"({a}[0..1]~{b}[0..1])"
            elif kind == "slice":
                found = self.places(scope, t)
                if found:
                    text = rng.choice(found)[0]
                    # (With `more`, not up to a part of its own length: the simulator loses count of that where it is given back to the variable.)
                    return f"({text}[0..1])" if self.more else f"({text}[0..1+{self.index(scope)}%{text}.length])"
        return self.literal(t)

    def owned(self, scope, t, depth):
        """One that is a value of its own in any case."""
        text = self.value(scope, t, depth)
        return f"dup({text})" if re.fullmatch(r"\w+(\[.*\])?", text) else text

    def call(self, scope, function, depth=0):
        name, parameters, _ = function
        arguments = [self.value(scope, t, depth) if t[0] != "index" else self.index(scope) for t in parameters]
        return f"{name}({','.join(self.separate(arguments))})"

    def separate(self, arguments):
        """The arguments without two that are the same array: where one of them is changed, the simulator changes both."""
        if not self.more:
            return arguments
        used = [set(re.findall(r"\w+", text)) for text in arguments]
        return [f"dup({text})" if re.fullmatch(r"\w+(\[.*\])?", text) and any(re.match(r"\w+", text)[0] in names for j, names in enumerate(used) if j != i) else text
                for i, text in enumerate(arguments)]

    def condition(self, scope):
        rng = self.rng
        k = rng.randrange(4)
        arrays = [text for text, t in self.places(scope) if t[0] == "array"]
        if k == 0 and arrays:
            return f"{rng.choice(arrays)}.length>{rng.randrange(1, 4)}"
        if k == 1 and self.number.startswith("!"):
            return f"{self.amount(scope)}>{self.amount(scope)}"
        return f"{self.index(scope)}%{rng.randrange(2, 4)}={rng.randrange(2)}"

    def statement(self, scope, depth, result=None):
        rng = self.rng
        if self.more and self.chance(0.25):
            if self.chance(0.6):
                name, j = self.fresh("f"), self.fresh("j")
                t = rng.choice([("number",), ("number",), rng.choice(self.types)])
                within = Scope(scope.variables, scope.lent, scope.indices + [j], scope.functions)
                value = self.amount(within) if t == ("number",) else self.owned(within, t, 1)
                scope.functions.append((name, t))
                return f"def {name}({j}:!ℕ){'lifted' if self.number == 'int[16]' else ''}:{self.spell(t)}⇒{value};"
            found = [(x, t) for x, t in self.places(scope) if t[0] == "array"]
            if found and depth:
                text, t = rng.choice(found)
                x = self.fresh("x")
                within = Scope({**scope.variables, x: self.inside(t)}, scope.lent | ({x} if self.chance(0.7) else set()), scope.indices, scope.functions[:])
                return f"for {x} in {text} {{ {' '.join(self.statement(within, depth - 1, result) for _ in range(rng.randrange(1, 4)))} }}"
        kind = rng.choice(["define"] * 4 + ["update"] * 5 + ["change"] * 6 + ["append"] * 2 + ["split"] * 2 + ["join"] * 2 + (["if", "for", "for", "repeat", "while"] if depth else []) + (["return"] if result and depth < 2 else []))
        if kind == "define":
            t = rng.choice(self.types)
            given = self.owned(scope, t, 0) if self.again else None
            text = self.fresh("v", scope)
            made = f"{text}:={given or self.owned(scope, t, 0)};"
            scope.variables[text] = t
            return made
        if kind == "update":
            found = [(n, t) for n, t in scope.variables.items() if n not in scope.lent]
            if not found:
                return ""
            text, t = rng.choice(found)
            known = [f for f in self.functions if f[2] == t]
            if known and self.chance(0.7):
                # `w=f(w,…)`, or the same with a part of it
                function = rng.choice(known)
                name, parameters, _ = function
                arguments = [text if p == t and self.chance(0.7) else self.value(scope, p, 1) if p[0] != "index" else self.index(scope) for p in parameters]
                return f"{text}={name}({','.join(self.separate(arguments))});"
            return f"{text}={self.owned(scope, t, 0)};"
        if kind == "change":
            found = self.places(scope, ("number",), True)
            if not found:
                return ""
            before, text = self.settled(rng.choice(found)[0])
            given = self.amount(scope)
            if re.match(r"\w", given):
                m = self.fresh("m")
                before, given = f"{m}:=dup({given}); {before}", m
            return f"{before} {text}{rng.choice(['=', '+='])}{given};"
        if kind == "append":
            found = [(x, t) for x, t in self.places(scope, None, True) if t[0] == "array"]
            if not found:
                return ""
            text, t = rng.choice(found)
            before, text = self.settled(text)
            m = self.fresh("m")
            if t == ("array",):
                return f"{before} if {text}.length<6 {{ {m}:=dup({self.amount(scope)}); {text}~=[{m}]; }}"
            return f"{before} if {text}.length<4 {{ {m}:={self.owned(scope, self.inside(t), 1)}; {text}~=[{m}]; }}"
        if kind == "split":
            found = [t for t in self.types if t[0] == "tuple"]
            t = rng.choice(found)
            names = [self.fresh("p", scope) for _ in t[1:]]
            made = f"({','.join(names)}):={self.owned(scope, t, 0)};"
            scope.variables.update(zip(names, t[1:]))
            return made
        if kind == "join":
            found = [(n, t) for n, t in scope.variables.items() if t[0] == "tuple" and n not in scope.lent]
            if not found:
                return ""
            text, t = rng.choice(found)
            parts = [self.fresh("p") for _ in t[1:]]
            changes = Scope({**scope.variables, **dict(zip(parts, t[1:]))}, scope.lent, scope.indices, scope.functions)
            inner = [self.statement(changes, 0) for _ in range(rng.randrange(1, 4))]
            whole = f"(({','.join(parts)}):{self.spell(t)})"
            known = [f for f in self.functions if f[2] == t and t in f[1]]
            if known and self.chance(0.5):
                name, parameters, _ = rng.choice(known)
                at = parameters.index(t)
                whole = f"{name}({','.join(self.separate([whole if k == at else self.value(changes, p, 1) if p[0] != 'index' else self.index(scope) for k, p in enumerate(parameters)]))})"
            scope.variables.update(changes.variables)
            return f"({','.join(parts)}):=dup({text}); {' '.join(inner)} {text}={whole};"
        if kind == "return":
            return f"if {self.condition(scope)} {{ return {self.owned(scope, result, 1)}; }}"

        def block(indices=()):
            within = Scope(dict(scope.variables), scope.lent, scope.indices + list(indices), scope.functions[:])
            text = " ".join(self.statement(within, depth - 1, result) for _ in range(rng.randrange(1, 4)))
            self.gone |= set(within.variables) - set(scope.variables)
            return text
        if kind == "if":
            return f"if {self.condition(scope)} {{ {block()} }} else {{ {block() if self.chance(0.7) else ''} }}"
        if kind == "for":
            i = self.fresh("i")
            return f"for {i} in 0..{rng.randrange(1, 4)} {{ {block([i])} }}"
        if kind == "repeat":
            return f"repeat {rng.randrange(1, 4)} {{ {block()} }}"
        i = self.fresh("n")
        return f"{i}:=0:!ℕ; while {i}<{rng.randrange(1, 4)} {{ {i}+=1; {block()} }}"

    def function(self, k):
        rng = self.rng
        self.gone = set()
        result = rng.choice(self.types)
        parameters = [rng.choice(self.types + [result] * 3) for _ in range(rng.choice([1, 1, 2, 2, 3]))] + [("index",)]
        names = [f"a{j}" for j in range(len(parameters) - 1)] + ["k"]
        lent = {n for n in names if n == "k" or not self.more or self.number == "int[16]" or self.chance(0.4)}
        scope = Scope({n: t for n, t in zip(names, parameters) if t[0] != "index"}, lent, ["k"])
        body = []
        first = [n for n, t in scope.variables.items() if t == result]
        if first and self.chance(0.8):
            n = self.fresh()
            if result[0] == "tuple" and self.chance(0.5):
                parts = [self.fresh("p") for _ in result[1:]]
                body.append(f"({','.join(parts)}):=dup({rng.choice(first)});")
                scope.variables.update(zip(parts, result[1:]))
            else:
                body.append(f"{n}:=dup({rng.choice(first)});")
                scope.variables[n] = result
        body += [self.statement(scope, 1, result) for _ in range(rng.randrange(1, 6))]
        at_end = [n for n, t in scope.variables.items() if t == result and n not in scope.lent]
        body.append(f"return {rng.choice(at_end) if at_end and self.chance(0.7) else self.owned(scope, result, 0)};")
        given = ",".join(f"{'const ' if n in lent else ''}{n}:{self.spell(t) if t[0] != 'index' else '!ℕ'}" for n, t in zip(names, parameters))
        name = f"{self.name}_h{k}"
        text = f"def {name}({given}){'lifted' if len(lent) == len(names) else ''}:{self.spell(result)}{{ {' '.join(x for x in body if x)} }}"
        self.functions.append((name, parameters, result))
        return text

    def make(self):
        rng = self.rng
        lines = [f"def {self.name}_total(const x:{self.number}[])lifted:{self.number}{{ s:=0:{self.number}; for i in 0..x.length {{ s+=x[i]; }} return s; }}"]
        if self.more:
            lines.append(f"def {self.name}_sum(const f:!ℕ{'→lifted ' if self.number == 'int[16]' else '→'}{self.number},n:!ℕ){'lifted' if self.number == 'int[16]' else ''}:{self.number}{{ s:=0:{self.number}; for i in 0..n {{ s+=f(i); }} return s; }}")
        lines += [self.function(k) for k in range(rng.randrange(2, 6))]
        scope = Scope({}, set(), ["k"])
        body = [f"k:={rng.randrange(9)}:!ℕ;"]
        for t in rng.sample(self.types, rng.randrange(2, 5)):
            name = self.fresh()
            body.append(f"{name}:={self.literal(t)};")
            scope.variables[name] = t
        body += [self.statement(scope, 2) for _ in range(rng.randrange(4, 12))]
        names = list(scope.variables)
        rng.shuffle(names)
        names = names[:rng.randrange(1, len(names) + 1)]
        lines.append(f"def {self.name}(){'' if self.more and self.number != 'int[16]' else 'lifted'}{{ {' '.join(x for x in body if x)} return ({','.join(names)}{',' if len(names) == 1 else ''}); }}")
        return lines


class Counting:
    """Functions that count: loops of all kinds, integers of any size that are
    small most of the time and sometimes just not, a few names that are used
    again and again for counters, variables and parameters, and parameters
    that are given few different numbers or a single one."""

    NAMES = "ijknmsx"
    EDGES = (7, 8, 15, 16, 31, 32, 47, 48, 56, 61, 61, 62, 62, 62, 63, 64, 100)
    WORDS = ("!int[8]", "!uint[8]", "!int[32]", "!uint[32]", "!int[62]", "!uint[62]", "!int[63]", "!int[64]", "!uint[64]")
    MOST = 1500  # rounds of all loops in one call, about

    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.functions = []  # name, types of the parameters, type of the result, rounds
        self.rounds = 0      # so far, in the function that is being made
        self.load = 1        # those of the loops around, multiplied
        self.bounded = set()  # what a `while` counts with

    def chance(self, p):
        return self.rng.random() < p

    def literal(self):
        rng = self.rng
        if self.chance(0.75):
            return str(rng.choice([rng.randrange(1, 10), rng.randrange(10), rng.randrange(300)]))
        b = rng.choice(self.EDGES)
        return rng.choice([str((1 << b) + rng.choice([-1, 0, 1])), str(1 << b), f"2^{b}", f"(2^{b}+{rng.randrange(4)})", f"(2^{b} sub {rng.randrange(4)})"])

    def named(self, scope, types):
        return [n for n, t in scope.items() if t in types]

    def number(self, scope, depth=0, natural=True):
        """An expression of type !ℕ, or of !ℤ if it need not be `natural`."""
        rng = self.rng
        kinds = ["literal"] * 2 + ["variable"] * 7
        if depth < 3:
            kinds += ["add"] * 4 + ["times"] * 2 + ["rem"] * 4 + ["quotient"] * 4 + ["sub"] + ["pick"] * 2 + ["entry"] * 2 + ["length"] + ["call"] * 4 + ["word"] * 2 + ["let"]
            kinds += [] if natural else ["minus"] * 4 + ["negative"] * 2
        deeper = lambda n=natural: self.number(scope, depth + 1, n)
        for _ in range(12):
            kind = rng.choice(kinds)
            if kind == "variable":
                found = self.named(scope, ("!ℕ", "!𝔹") if natural else ("!ℕ", "!𝔹", "!ℤ", "!ℤ"))
                if found:
                    return rng.choice(found)
            elif kind == "add":
                return f"({deeper()}+{deeper()})"
            elif kind == "times":
                return f"({deeper()}*{rng.choice([deeper(), str(rng.randrange(2, 9))])})"
            elif kind in ("rem", "quotient"):
                by = rng.choice([str(rng.randrange(1, 12)), str(1 << rng.randrange(1, 9)), f"({deeper(True)}+1)", f"({deeper(True)}%{rng.randrange(1, 9)}+1)"])
                if self.chance(0.05):  # (which can be 0)
                    by = rng.choice([self.literal(), deeper(True)])
                return f"({deeper()}{'%' if kind == 'rem' else ' div '}{by})"
            elif kind == "sub":
                a = deeper(True)
                less = [f"({a} div {rng.randrange(1, 5)})", f"{a}%{rng.randrange(1, 9)}"]
                return f"({a} sub {rng.choice(less if self.chance(0.9) else [self.literal(), deeper(True)])})"
            elif kind == "minus":
                return f"({deeper()}-{deeper()})"
            elif kind == "negative":
                return f"(-{deeper()})"
            elif kind == "pick":
                return f"(if {self.condition(scope, depth + 1)} then {deeper()} else {deeper()})"
            elif kind == "entry":
                found = self.named(scope, ("!ℕ[]",) if natural else ("!ℕ[]", "!ℤ[]"))
                if found:
                    a = rng.choice(found)
                    return f"{a}[{self.place(scope, a, depth + 1)}]"
            elif kind == "length":
                found = self.named(scope, ("!ℕ[]", "!ℤ[]"))
                if found:
                    return f"{rng.choice(found)}.length"
            elif kind == "word":
                found = [(n, t) for n, t in scope.items() if t in self.WORDS and (not natural or t.startswith("!u"))]
                if found:
                    n, t = rng.choice(found)
                    return f"({n} as {'!ℕ' if t.startswith('!u') else '!ℤ'})"
            elif kind == "call":
                found = [f for f in self.functions if (f[2] == "!ℕ" or not natural and f[2] == "!ℤ") and self.rounds + self.load * f[3] <= self.MOST]
                if found:
                    return self.call(scope, rng.choice(found), depth + 1)
            elif kind == "let":
                name = self.unused(scope)
                if name:
                    given = deeper()
                    return f"(let {name}:={given} in {self.number({**scope, name: '!ℕ' if natural else '!ℤ'}, depth + 1, natural)})"
            else:
                break
        return self.literal()

    def call(self, scope, function, depth):
        name, parameters, _, rounds = function
        self.rounds += self.load * rounds
        # (Often a number that is written out, and often the same.)
        few = self.chance(0.5)
        return f"{name}({','.join((self.literal() if few and self.chance(0.7) else self.number(scope, depth, t == '!ℕ')) if t in ('!ℕ', '!ℤ') else self.condition(scope, depth) if t == '!𝔹' else self.word(scope, t, depth) for t in parameters)})"

    def word(self, scope, t, depth):
        rng = self.rng
        found = self.named(scope, (t,))
        if found and self.chance(0.4):
            return rng.choice(found)
        if found and self.chance(0.6):
            a, b = rng.choice(found), rng.choice(found)
            op = rng.choice(["+", "-", "*", "%", " div ", "+", "-"])
            return f"({a}{op}{b})" if op in "+-*" else f"({a}{op}({b}{rng.choice(['+', '*', '⊕'])}({rng.randrange(1, 300)}:{t})))"
        return f"({self.number(scope, depth + 1, self.chance(0.5))} coerce {t})"

    def place(self, scope, a, depth):
        return self.rng.choice([f"{self.number(scope, depth)}%{a}.length"] * 8 + ["0", f"{a}.length sub 1", str(self.rng.randrange(3))])

    def condition(self, scope, depth=1):
        natural = self.chance(0.5)
        op = self.rng.choice(["<", "≤", ">", "≥", "==", "≠"])
        return f"({self.number(scope, depth + 1, natural)}{op}{self.number(scope, depth + 1, natural)})"

    def unused(self, scope):
        found = [n for n in self.NAMES if n not in scope]
        return self.rng.choice(found) if found else None

    def range(self, scope):
        """What a loop goes through, how many rounds that is at most, and whether it is of natural numbers."""
        rng = self.rng
        n = rng.randrange(1, 7)
        kind = rng.randrange(9)
        if kind < 3:
            return f"0..{n}", n, True
        if kind == 3:
            return rng.choice([f"-{n}..{n}", f"[-{n}..{n})", f"(-{n}..{n}]"]), 2 * n, False
        if kind == 4:
            return f"[{self.number(scope, 2)}%{n}..{n})", n, True
        if kind == 5:
            b = rng.choice(self.EDGES)
            return f"[2^{b} sub {rng.randrange(3)}..2^{b}+{n}{rng.choice(')]')}", n + 3, True
        if kind == 6:
            k, start = rng.randrange(2, 5), rng.randrange(9)
            return f"[{start}..{k}..{start + n * k}{rng.choice(')]')}", n + 1, True
        if kind == 7:
            k, start = rng.randrange(1, 5), rng.randrange(9)
            return f"[{start + n * k}..-{k}..{start}{rng.choice(')]')}", n + 1, False
        found = self.named(scope, ("!ℕ[]", "!ℤ[]"))
        return (f"0..{rng.choice(found)}.length" if found else f"0..{n}"), 9, True

    def statement(self, scope, depth, result):
        rng = self.rng
        kind = rng.choice(["define"] * 4 + ["update"] * 5 + ["set"] * 3 + ["array"] + (["for"] * 5 + ["while"] * 2 + ["repeat", "if", "if"] if depth else []) + (["return"] if result else []))
        if kind == "define":
            name = self.unused(scope)
            if not name:
                return ""
            t = rng.choice(["!ℕ"] * 4 + ["!ℤ"] * 3 + ["!𝔹", rng.choice(self.WORDS)])
            given = self.condition(scope) if t == "!𝔹" else self.word(scope, t, 1) if t in self.WORDS else f"({self.number(scope, 0, t == '!ℕ')}) as {t}"
            scope[name] = t
            return f"{name}:={given};"
        if kind == "array":
            name = self.unused(scope)
            if not name:
                return ""
            t = rng.choice(["!ℕ", "!ℤ"])
            given = f"[{','.join(self.number(scope, 2, t == '!ℕ') for _ in range(rng.randrange(1, 5)))}]:{t}[]"
            scope[name] = f"{t}[]"
            return f"{name}:={given};"
        if kind == "update":
            found = [n for n in self.named(scope, ("!ℕ", "!ℤ", *self.WORDS)) if n not in self.bounded]
            if not found:
                return ""
            name = rng.choice(found)
            t = scope[name]
            if t in self.WORDS:
                return f"{name}{rng.choice(['=', '+=', '-=', '*='])}{self.word(scope, t, 1)};"
            natural = t == "!ℕ"
            op = rng.choice(["=", "=", "=", "+=", "+=", "*=", "%=", "div=", "sub="] + ([] if natural else ["-=", "-="]))
            if op == "=":
                # (What a loop multiplies again and again does not grow without end.)
                return f"{name}=({self.number(scope, 0, natural)}{'%' + rng.choice(['2^70', '2^63', '2^62', '1000']) if self.load > 1 else ''}) as {t};"
            if op == "*=":
                return f"{name}*={rng.randrange(1, 9)};"
            if op in ("%=", "div="):
                return f"{name} {op} {rng.choice([str(rng.randrange(1, 9)), f'({self.number(scope, 1)}+1)', self.literal()])};"
            if op == "sub=":
                return f"{name} sub= {name}%{rng.randrange(1, 9)};" if natural else ""
            return f"{name}{op}{self.number(scope, 1, natural)};"
        if kind == "set":
            found = [n for n in scope if scope[n] in ("!ℕ[]", "!ℤ[]") and n not in self.bounded]
            if not found:
                return ""
            a = rng.choice(found)
            return f"{a}[{self.place(scope, a, 1)}]{rng.choice(['=', '=', '+='])}{self.number(scope, 1, scope[a] == '!ℕ[]')};"
        if kind == "return":
            return f"if {self.condition(scope)} {{ return {self.result(scope, result)}; }}"

        def block(more=(), rounds=1):
            within = {**scope, **dict(more)}
            load, self.load = self.load, self.load * rounds
            text = " ".join(self.statement(within, depth - 1, result) for _ in range(rng.randrange(1, 4)))
            self.load = load
            self.rounds += load * rounds
            return text
        if kind == "if":
            return f"if {self.condition(scope)} {{ {block()} }} else {{ {block() if self.chance(0.7) else ''} }}"
        name = self.unused(scope)
        text, rounds, natural = self.range(scope)
        if not name or self.rounds + self.load * rounds * 3 > self.MOST:
            return ""
        if kind == "for":
            return f"for {name} in {text} {{ {block([(name, '!ℕ' if natural else '!ℤ')], rounds)} }}"
        if kind == "repeat":
            return f"repeat {rng.randrange(1, 4)} {{ {block((), 3)} }}"
        bounded = self.bounded
        self.bounded = bounded | {name}
        scope[name] = "!ℕ"
        made = f"{name}:={rng.randrange(3)}:!ℕ; while {name}<{rng.randrange(1, 6)} {{ {name}+=1; {block((), 5)} }}"
        self.bounded = bounded
        return made

    def result(self, scope, t):
        return self.condition(scope) if t == "!𝔹" else self.word(scope, t, 1) if t in self.WORDS else f"({self.number(scope, 0, t == '!ℕ')}) as {t}"

    def function(self, k):
        rng = self.rng
        name = f"{self.name}_c{k}"
        result = rng.choice(["!ℕ"] * 3 + ["!ℤ"] * 2 + ["!𝔹", rng.choice(self.WORDS)])
        types = [rng.choice(["!ℕ"] * 4 + ["!ℤ"] * 2 + ["!𝔹", rng.choice(self.WORDS)]) for _ in range(rng.choice([1, 1, 2, 2, 3]))]
        names = rng.sample(self.NAMES, len(types))
        scope = dict(zip(names, types))
        self.rounds, self.load, self.bounded = 1, 1, set()
        body = []
        # One that calls itself, with a number that gets smaller, and others that stay or do not.
        if types[0] == "!ℕ" and self.chance(0.3):
            again = [n if self.chance(0.6) else self.number(scope, 2, t == "!ℕ") if t in ("!ℕ", "!ℤ") else n for n, t in list(scope.items())[1:]]
            n = names[0]
            body.append(f"if {n}%8==0 {{ return {self.result(scope, result)}; }}")
            given = self.unused(scope)
            body.append(f"{given}:={name}({','.join([f'({n}%8) sub 1', *again])});")
            scope[given] = result
            self.rounds, self.load = 8, 8
        body += [self.statement(scope, 2, result) for _ in range(rng.randrange(1, 5))]
        body.append(f"return {self.result(scope, result)};")
        parameters = ",".join(f"{n}:{t}" for n, t in zip(names, types))
        self.functions.append((name, types, result, self.rounds))
        return f"def {name}({parameters}):{result}{{ {' '.join(x for x in body if x)} }}"

    def make(self):
        rng = self.rng
        lines = [self.function(k) for k in range(rng.randrange(1, 5))]
        self.rounds, self.load, self.bounded = 1, 1, set()
        scope = {}
        body = [self.statement(scope, 2, None) for _ in range(rng.randrange(4, 10))]
        names = [n for n in scope if self.chance(0.8)] or list(scope)
        given = names + [self.number(scope, 1, False) for _ in range(rng.randrange(1, 3))]
        lines.append(f"def {self.name}(){{ {' '.join(x for x in body if x)} return ({','.join(given)}{',' if len(given) == 1 else ''}); }}")
        return lines


class Numbers:
    """Functions of numbers of all kinds: exact ones and floats, where a value
    that has the type `!ℝ` can be either, what makes the one of the other, and
    residues. The types are named by letters: natural numbers, integers,
    rationals, reals, complex numbers, residues and units modulo `m`, bits, and
    integers of a width; `[R` is an array of reals, `^R` a pair of them and
    `(QR` a tuple. With `unions`, `#R` is a vector of reals of some length,
    `=R` a pair and `~R` an array of something, and arrays become vectors and
    pairs become arrays: which of them is converted decides what is printed."""

    TYPES = {"N": "!ℕ", "Z": "!ℤ", "Q": "!ℚ", "R": "!ℝ", "C": "!ℂ", "M": "!ℤmod[{}]", "S": "!ℤstar[{}]", "B": "!𝔹", "W": "!int[9]", "U": "!uint[7]"}
    BELOW = {"N": "N", "Z": "NNZZZ", "Q": "NZQQQQ", "R": "NZQQRRRRR", "C": "ZQRRCCCCC"}  # what can stand for one
    ONE = ("sqrt", "cbrt", "exp", "exp2", "expm1", "log", "log1p", "log10", "log2", "sin", "asin", "cos", "acos", "tan", "atan", "sinh", "asinh", "cosh", "acosh", "tanh", "atanh", "erf", "erfc", "tgamma", "lgamma", "abs", "abs", "abs")
    COMPLEX = ("conj", "conj", "cinv", "cexp", "csqrt", "clog", "csin", "ccos", "ctan", "csinh", "ccosh", "ctanh", "cexpm1", "clog1p", "casin", "cacos", "catan", "casinh", "cacosh", "catanh", "cexpi", "csqrt1pm1")
    KINDS = {"N": ["add", "times", "rem"], "Z": ["add", "minus", "times", "div", "rem", "floor", "floor", "negative", "power"],
             "Q": ["add", "minus", "times", "over", "over", "negative", "power", "rem"],
             "R": ["add", "minus", "times", "over", "over", "negative", "power", "root", "function", "function", "two", "two", "complex", "rem"],
             "C": ["add", "minus", "times", "over", "negative", "power", "function", "function", "make"], "M": ["add", "minus", "times", "negative", "make"],
             "S": ["times", "over", "power"], "B": ["compare"] * 4, "W": ["add", "minus", "times", "make"], "U": ["add", "minus", "times", "make"]}

    def __init__(self, rng, name, unions=False):
        self.rng, self.name, self.unions = rng, name, unions
        self.m = rng.choice([2, 7, 10, 15, 97, 1 << 40])
        self.functions, self.made, self.loops = [], 0, 0
        self.fixed = set()

    def chance(self, p):
        return self.rng.random() < p

    def spell(self, t):
        if t[0] == "[":
            return self.spell(t[1:]) + "[]"
        if t[0] == "^":
            return self.spell(t[1:]) + "^2"
        if t[0] in "#=~":
            return {"#": f"⋃[n:!ℕ]. {self.spell(t[1:])}^n", "=": "⋃[a:*]. a^2", "~": "⋃[a:*]. a[]"}[t[0]]
        if t[0] == "(":
            return "(" + "×".join(self.spell(x) for x in t[1:]) + ")"
        return self.TYPES[t].format(self.m)

    def literal(self, t):
        rng = self.rng
        if t[0] in "[^(#=~":
            return self.value({}, t, 3)
        if t == "N":
            return str(rng.choice([rng.randrange(4), rng.randrange(20), rng.randrange(300)]))
        if t == "Z":
            return rng.choice(["{}", "(-{})"]).format(rng.randrange(20))
        if t == "Q":
            return rng.choice([f"({rng.randrange(1, 20)}/{rng.randrange(1, 9)})", f"(-{rng.randrange(1, 9)}/{rng.randrange(1, 9)})", f"{rng.randrange(9)}.{rng.randrange(100)}", f"{rng.randrange(1, 9)}e-{rng.randrange(1, 4)}"])
        if t == "R":
            return rng.choice(["π", f"sqrt({rng.randrange(2, 9)})", f"({rng.randrange(1, 9)}:!ℝ)", f"({self.literal('Q')} as !ℝ)"])
        if t == "C":
            return rng.choice(["𝑖", f"({rng.randrange(9)}+{rng.randrange(1, 9)}·𝑖)", f"({self.literal('Q')}+{self.literal('Q')}·𝑖)", f"({rng.randrange(9)}:!ℂ)"])
        if t == "M":
            return f"({rng.randrange(-20, 200)} coerce {self.spell(t)})"
        if t == "S":
            return f"(1 coerce {self.spell(t)})"
        if t == "W":
            return f"({rng.randrange(-256, 256)}:{self.spell(t)})"
        if t == "U":
            return f"({rng.randrange(128)}:{self.spell(t)})"
        return f"({rng.randrange(2)}:!𝔹)"

    def value(self, scope, t, depth=0):
        """An expression of a type, or of one that can stand for it."""
        rng = self.rng
        if t[0] in "[^":
            found = [n for n, u in scope.items() if u == t]
            if found and self.chance(0.6):
                return rng.choice(found)
            if self.unions and depth < 3 and self.chance(0.5):
                other = self.value(scope, rng.choice("[^") + t[1:], depth + 1)
                return f"({other} {'coerce' if t[0] == '^' else rng.choice(['as', 'coerce'])} {self.spell(t)})"
            return f"([{','.join(self.value(scope, t[1:], depth + 1) for _ in range(2 if t[0] == '^' else rng.randrange(1, 4)))}]:{self.spell(t)})"
        if t[0] in "#=~":
            found = [n for n, u in scope.items() if u == t]
            if found and self.chance(0.6):
                return rng.choice(found)
            given = self.value(scope, ("[" if t[0] == "~" and self.chance(0.7) else "^") + t[1:], depth + 1)
            return f"({given}:{self.spell(t)})"
        if t[0] == "(":
            return f"(({','.join(self.value(scope, x, depth + 1) for x in t[1:])}):{self.spell(t)})"
        given = rng.choice(self.BELOW.get(t, t))
        if given != t:
            return self.value(scope, given, depth + 1)

        def go(u=t):
            return self.value(scope, u, depth + 1)
        kinds = ["variable"] * 6 + ["literal"] * 2
        if depth < 3:
            kinds += ["pick", "entry", "part", "call", "call", "call"] + self.KINDS[t] * 2
        for _ in range(9):
            kind = rng.choice(kinds)
            if kind == "variable":
                found = [n for n, u in scope.items() if u == t]
                if found:
                    return rng.choice(found)
            elif kind == "literal":
                return self.literal(t)
            elif kind == "entry":
                found = [n for n, u in scope.items() if u in (f"[{t}", f"^{t}", f"#{t}")]
                if found:
                    return f"{rng.choice(found)}[{rng.randrange(2) if self.chance(0.3) else 0}]"
            elif kind == "part":
                found = [(n, u) for n, u in scope.items() if u[0] == "(" and t in u]
                if found:
                    n, u = rng.choice(found)
                    return f"{n}[{u.index(t) - 1}]"
            elif kind == "call":
                found = [f for f in self.functions if f[2] == t]
                if found:
                    return self.call(scope, rng.choice(found), depth + 1)
            elif kind == "pick":
                return f"(if {go('B')} then {go()} else {go()})"
            elif kind in ("add", "minus", "times"):
                return f"({go()}{dict(add='+', minus='-', times='·')[kind]}{go()})"
            elif kind == "over":
                by = go()
                return f"({go()}/{by if self.chance(0.7) or t in 'CS' else f'({by}·{by}+1)'})"
            elif kind == "div":
                return f"({go()} div {rng.randrange(1, 9)})"
            elif kind == "rem":
                return f"({go()}%{rng.randrange(1, 9)})"
            elif kind == "negative":
                return f"(-{go()})"
            elif kind == "power":
                return f"{go()}^{rng.randrange(4) if t in 'NZ' or self.chance(0.7) else f'(-{rng.randrange(1, 4)})'}"
            elif kind == "root":
                return f"abs({go()})^{rng.choice(['0.5', '(1/3)', '1.5', '(-0.5)', '(2:!ℝ)'])}"
            elif kind == "floor":
                return f"{rng.choice(['floor', 'ceil', 'round', 'sign'])}({go('R')})" if self.chance(0.7) else f"({go(rng.choice('QR'))} coerce !ℤ)"
            elif kind == "function":
                if t == "C":
                    return f"{rng.choice(self.COMPLEX)}({go()})"
                x = go()
                return f"{rng.choice(self.ONE)}({x if self.chance(0.4) else f'abs({x})' if self.chance(0.5) else f'({x})%1'})"
            elif kind == "two":
                if self.chance(0.3):
                    return f"{rng.choice(['atan2', 'hypot'])}({go()},{go()})"
                return f"{rng.choice(['min', 'max'])}({','.join(go() for _ in range(rng.randrange(2, 4)))})"
            elif kind == "complex":
                return f"{rng.choice(['creal', 'cimag', 'cabs', 'carg'])}({go('C')})"
            elif kind == "make":
                return f"(({go('Z')}) coerce {self.spell(t)})" if t in "MWU" else rng.choice(["({}+{}·𝑖)", "cfromri({},{})", "cfromrt({},{})"]).format(go("R"), go("R"))
            elif kind == "compare":
                u = rng.choice("NZQRRRCMWU")
                return f"({go(u)}{rng.choice(['==', '≠'] if u in 'CM' else ['<', '≤', '>', '≥', '==', '≠'])}{go(u)})"
        return self.literal(t)

    def call(self, scope, function, depth):
        name, parameters, _ = function
        return f"{name}({','.join(self.value(scope, t, depth) for t in parameters)})"

    def fresh(self):
        self.made += 1
        return f"v{self.made}"

    def some(self):
        rng = self.rng
        t = rng.choice("NZQQRRRRCCMSBWU")
        if self.unions and self.chance(0.6):
            return rng.choice("[[^^#=~") + rng.choice("QRRRRC")
        if self.chance(0.2):
            return rng.choice("[^") + rng.choice("ZQRRRC")
        return "(" + t + rng.choice("QRC") if self.chance(0.1) else t

    def statement(self, scope, depth, result):
        rng = self.rng
        kind = rng.choice(["define"] * 5 + ["update"] * 4 + ["change"] * 3 + ["set"] * 2 + ["print"] + (["assert"] if self.chance(0.1) else []) + (["for", "for", "if", "if"] if depth else []) + (["return"] if result else []))
        if kind == "define":
            t = self.some()
            given = self.value(scope, t)
            name = self.fresh()
            scope[name] = t
            return f"{name}:=({given}){rng.choice([' as ', ' as ', ':'])}{self.spell(t)};" if t in self.BELOW else f"{name}:={given};"
        if kind in ("update", "change"):
            found = [(n, t) for n, t in scope.items() if t[0] in "NZQRCMSWU" and n not in self.fixed]
            if not found:
                return ""
            name, t = rng.choice(found)
            if kind == "update":
                # (In a loop, exact numbers that are multiplied by themselves again and again would grow without end.)
                return f"{name}=({self.literal(t) if self.loops and t in 'NZQR' else self.value(scope, t)}) as {self.spell(t)};"
            by = self.literal(rng.choice(self.BELOW.get(t, t))) if self.loops or self.chance(0.5) else self.value(scope, t, 1)
            op = rng.choice({"N": ["+=", "*="], "Z": ["+=", "-=", "*="], "M": ["+=", "-=", "*="], "S": ["*=", "/="], "W": ["+=", "-=", "*="], "U": ["+=", "-=", "*="]}.get(t, ["+=", "-=", "*=", "/="]))
            return f"{name}{op}{by};"
        if kind == "set":
            found = [(n, t) for n, t in scope.items() if t[0] in "[^#"]
            if not found:
                return ""
            name, t = rng.choice(found)
            by = self.literal(t[1:]) if self.loops else self.value(scope, t[1:], 1)
            return f"{name}[0]{rng.choice(['=', '+=', '-='])}{by};"
        if kind == "print":
            return f"print({self.value(scope, self.some(), 1)});"
        if kind == "assert":
            return f"assert({self.value(scope, 'B', 1)});"
        if kind == "return":
            return f"if {self.value(scope, 'B', 2)} {{ return {self.value(scope, result)}; }}"

        def block(more=()):
            within = {**scope, **dict(more)}
            return " ".join(self.statement(within, depth - 1, result) for _ in range(rng.randrange(1, 4)))
        if kind == "if":
            return f"if {self.value(scope, 'B', 1)} {{ {block()} }} else {{ {block() if self.chance(0.7) else ''} }}"
        name = self.fresh()
        self.loops += 1
        self.fixed.add(name)
        text = f"for {name} in 0..{rng.randrange(1, 5)} {{ {block([(name, 'N')])} }}"
        self.loops -= 1
        return text

    def function(self, k):
        rng = self.rng
        types = [self.some() for _ in range(rng.randrange(1, 4))]
        result = self.some()
        scope = {f"a{j}": t for j, t in enumerate(types)}
        parameters = ",".join(f"{n}:{self.spell(t)}" for n, t in scope.items())
        body = [self.statement(scope, 1, result) for _ in range(rng.randrange(0, 4))]
        body.append(f"return {self.value(scope, result)};")
        name = f"{self.name}_n{k}"
        self.functions.append((name, types, result))
        return f"def {name}({parameters}):{self.spell(result)}{{ {' '.join(x for x in body if x)} }}"

    def make(self):
        rng = self.rng
        lines = [self.function(k) for k in range(rng.randrange(0, 4))]
        scope = {}
        body = [self.statement(scope, 2, None) for _ in range(rng.randrange(3, 9))]
        names = [n for n in scope if self.chance(0.8)] or list(scope)
        given = names + [self.value(scope, self.some(), 1) for _ in range(rng.randrange(1, 3))]
        lines.append(f"def {self.name}(){{ {' '.join(x for x in body if x)} return ({','.join(given)}{',' if len(given) == 1 else ''}); }}")
        return lines


class Scope:
    def __init__(self, variables, lent, indices, functions=()):
        self.variables, self.lent, self.indices = variables, lent, indices
        self.functions = functions if isinstance(functions, list) else list(functions)  # what is defined here: a name, and the type of what it gives


def computes(number, since):
    """Whether what a batch from `since` on has computed is computed in this one."""
    number %= MEASURING
    return since <= number < FOCUSED or FOCUSED < number < HANDED and number % 2 == 1


def definite(line):
    """The same without a gate that makes a superposition."""
    return re.sub(r"\bH\b", "X", line).replace("rotY(π/3,", "rotZ(1/3,").replace("rotX(1/2,", "rotZ(1/2,")


def batch(number, measuring=False):
    if number >= MEASURING:
        return [[definite(line) for line in text] for text in batch(number - MEASURING, True)]
    rng = random.Random(number)
    if number >= LENT:
        return [Handing(rng, f"t{k}", number % 2 == 1, True).make() for k in range(PER_BATCH)]
    if number >= NUMBERS:
        return [Numbers(rng, f"t{k}", number >= NUMBERS + 5000).make() for k in range(PER_BATCH)]
    if number >= COUNTED:
        return [Counting(rng, f"t{k}").make() for k in range(PER_BATCH)]
    if number >= HANDED:
        return [Handing(rng, f"t{k}", number >= HANDED + 5000).make() for k in range(PER_BATCH)]
    Ty.lengths = "w{}".format if computes(number, LENGTHS) else str
    extended = number >= EXTENDED
    made = []
    for k in range(PER_BATCH):
        for _ in range(20):
            try:
                made.append(Function(rng, f"t{k}", extended, number >= WIDER, number >= FOCUSED, measuring).make())
                break
            except (IndexError, ValueError):
                continue
    return made


def beside_others(functions, given):
    """The same functions with one each that calls it beside three qubits in superposition."""
    names = ",".join(f"w{n}" for n in WIDTHS) if given else ""
    parameters = ",".join(f"w{n}:!ℕ" for n in WIDTHS) if given else ""
    return [text + [f"def by{k}({parameters}){{ s:=H(0:𝔹); t:=H(0:𝔹); u:=H(0:𝔹); r:=t{k}({names}); return (r,s,t,u); }}"] for k, text in enumerate(functions)]


def with_computed_widths(functions):
    """The same functions with `int[w3]` for `int[3]`, where `w3` is a
    parameter: of the functions that are run, and in square brackets of those
    that they call."""
    names = ",".join(f"w{n}" for n in WIDTHS)
    parameters = ",".join(f"w{n}:!ℕ" for n in WIDTHS)

    def widths(text):
        return re.sub(r"\bint\[(\d+)\]|\buint\[(\d+)\]", lambda m: f"{'int' if m[1] else 'uint'}[w{m[1] or m[2]}]", text)

    def changed(k, line):
        line = widths(line)
        head, rest = line[4:].split("(", 1)
        rest = re.sub(rf"\b(t{k}_\w+)", rf"\1[{names}]", rest)
        return f"def {head}({parameters}){rest[1:]}" if head == f"t{k}" else f"def {head}[{parameters}]({rest}"
    return [[changed(k, line) for line in text] for k, text in enumerate(functions)]


def run(command, cwd, timeout=120, memory=None):
    """What a command prints, and its status. (`memory`: the most that it may ask for, in bytes.)"""
    limit = (lambda: resource.setrlimit(resource.RLIMIT_AS, (memory, memory))) if memory else None
    try:
        done = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout, preexec_fn=limit)
        return done.stdout, done.stderr, done.returncode
    except subprocess.TimeoutExpired:
        return "", "timeout", -1


def well_typed(silq, functions, work, library=()):
    """Those of the functions that Silq accepts."""
    alive = dict(enumerate(functions))
    while alive:
        owner, lines = {}, list(library)
        for k, text in alive.items():
            for line in text:
                lines.append(line)
                owner[len(lines)] = k
        (work / "batch.slq").write_text("\n".join(lines) + "\n")
        out, err, _ = run([silq, "batch.slq"], work)
        bad = {owner.get(int(m[1])) for m in re.finditer(r"^batch\.slq:(\d+):\d+: error", out + err, re.M)}
        if not bad:
            if "rror" in out + err or "ssert" in err:
                return {}, (out + err)[:300]
            return alive, None
        for k in bad:
            alive.pop(k, None)
    return {}, None


def message(err):
    for line in err.splitlines():
        if "error: " in line:
            return line[line.index("error: ") + 7:]
    return None


def same_message(theirs, ours):
    """Whether both say the same went wrong, or both say nothing. (Of `dup(x[1..0])` the simulator computes the type first, in which that is `0 sub 1`.)"""
    return message(theirs) == message(ours) or (
        "(location missing): error: result of sub is negative" in theirs and message(ours) == "slice lower bound exceeds slice upper bound")


def plain(out):
    """What is printed, without the sign of an angle that is zero but for rounding
    (and the space beside it): slq2d multiplies phases in another order than the
    simulator."""
    return re.sub("∠ *", "∠", out).replace("∠-0.0000000", "∠0.0000000")


def compare(silq, slq2d, number, keep, tally):
    functions = batch(number)
    given = ""
    if computes(number, COMPUTED):
        functions, given = with_computed_widths(functions), ",".join(map(str, WIDTHS))
    called = "t"  # what the names of the functions that are run begin with
    if int(os.environ.get("BYSTANDERS", number % 4 == 3 or number >= MEASURING)):
        functions, called = beside_others(functions, given), "by"
    with tempfile.TemporaryDirectory(prefix="slq2d-random-") as directory:
        work = Path(directory)
        library = (LIBRARY if number >= EXTENDED else []) + (WIDER_LIBRARY if number >= WIDER else []) + (MEASURING_LIBRARY if number >= MEASURING else [])
        alive, trouble = well_typed(silq, functions, work, library)
        tally["not Silq"] += len(functions) - len(alive)
        if trouble:
            tally["frontend trouble"] += 1
            print(f"batch {number}: the frontend says: {trouble}")
        names = [f"{called}{k}" for k in alive]
        reference = {}
        for name in names:
            reference[name] = run([silq, f"--run={name}({given})", "batch.slq"], work, memory=3 << 30)
            # (`variable w' not found`, `missing capture w'`: it has functions
            # reversed while the program runs, which can give a variable that
            # one of them holds another name.)
            if reference[name][1] == "timeout" or reference[name][2] < 0 or re.search(r"Internal|AssertError|OutOfMemoryError|variable `[^`]*` not found|missing capture", reference[name][1]):
                tally["simulator gives up"] += 1
                del reference[name]
        names = [name for name in names if name in reference]
        different = []

        def judge(name, ours):
            theirs = reference[name]
            if not same_message(theirs[1], ours[1]) or plain(theirs[0]) != plain(ours[0]) or theirs[2] != ours[2]:
                different.append((name, theirs, ours))
                tally["different"] += 1
            else:
                tally["same error" if message(theirs[1]) else "identical"] += 1

        def alone(name):
            ours = run([slq2d, "--no-cache", FLAGS, f"--run={name}({given})", "batch.slq"], work, 300)
            if ours[2] == 3 or "slq2d: unsupported" in ours[1]:
                reason = re.sub(r"`[^`]*`", "`…`", ours[1].split("slq2d: ", 1)[-1].splitlines()[0])[:110]
                tally["refused"] += 1
                tally["refused: " + re.sub(r"\(ast\..*", "", reason).strip()] += 1
                print(f"batch {number} {name}: refused: {ours[1].splitlines()[0][:230]}")
            else:
                judge(name, ours)

        # All in one program; where that does not work, one by one.
        good = [name for name in names if message(reference[name][1]) is None]
        together = run([slq2d, "--no-cache", FLAGS] + [f"--{'and-run' if k else 'run'}={name}({given})" for k, name in enumerate(good)] + ["batch.slq"], work, 600) if good else ("", "", 0)
        if good and together[2] == 0 and message(together[1]) is None and plain(together[0]) == plain("".join(reference[name][0] for name in good)):
            tally["identical"] += len(good)
        else:
            for name in good:
                alone(name)
        for name in names:
            if name not in good:
                alone(name)
        for name, theirs, ours in different:
            print(f"batch {number} {name}: DIFFERENT")
            for who, what in (("silq", theirs), ("slq2d", ours)):
                print(f"    {who}: {what[0][:300]!r} {what[1][:300]!r} {what[2]}")
            if keep:
                k = int(name[len(called):])
                Path(keep, f"r{number}_{name}.slq").write_text("\n".join(library + alive[k]) + "\n")


def main():
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, count = int(sys.argv[3]), int(sys.argv[4])
    keep = sys.argv[5] if len(sys.argv) > 5 else None
    if keep:
        Path(keep).mkdir(exist_ok=True)
    tally = collections.Counter()
    sys.stdout.reconfigure(line_buffering=True)
    for number in range(first, first + count):
        compare(silq, slq2d, number, keep, tally)
    for what, n in sorted(tally.items(), key=lambda x: (":" in x[0], -x[1])):
        print(f"{n:6} {what}")
    sys.exit(1 if tally["different"] else 0)


if __name__ == "__main__":
    main()
