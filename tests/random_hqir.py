#!/usr/bin/env python3
"""Random Silq programs as programs of HQIR, compared with the simulator.

    python3 tests/random_hqir.py SILQ HQIR SLQ2D FIRST COUNT [KIND…]

takes COUNT programs, numbered from FIRST, of random_conditions.py (KIND `conditions`: gates, calls and loops under
quantum conditions), of random_blocks.py (KIND `blocks`: numbers and arrays that change in such blocks), of random_rounds.py
(KIND `rounds`: sums, products, divisions and residues on a register in superposition) and of its own (KIND `words`: registers
of 2 to 130 qubits, added, compared, shifted and copied, under conditions on themselves; KIND `looks`: tables and vectors that
are read, written and exchanged at indices in a superposition; KIND `arrays`: classical arrays, arrays of these and tuples of
them that change while other variables have them), or of some of these, or of any of them with `X` for every `H`
(`conditions-x`, `rounds-x`, `words-x`: nothing is in superposition, and slq2d runs such a program on the bits of its qubits),
compiles each with `silq --compile` and with `hqir -O3 --dump`, and has slq2d run both. They have to print what `silq --run`
prints for the program, but for the rounding of phases, and fail where it fails. HQIR is the program of that name; `-` leaves
its form out. With HQ_ARITHMETIC="mbu;no-mbu" in the environment, or one of these, slq2d also runs both forms of what `silq --compile`
writes with `--arithmetic-mbu` and `--arithmetic-no-mbu`. With HQ_QASM=1, slq2d also runs the circuit that `hqir -O3 --qasm` writes; and with options in it,
as in HQ_QASM="1;--use-rccx;--use-mbu --lower-mcx", the circuits that it writes with these."""
from __future__ import annotations

import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import random_blocks
import random_conditions
import random_rounds

def words(number: int) -> str:
    """Registers of widths about 64 and small ones: sums, comparisons, shifts, copies and conditions on them, a few qubits in superposition."""
    rng = random.Random(f"words {number}")
    n = rng.choice([2, 3, 5, 8, 13, 32, 63, 64, 65, 66, 97, 128, 130])
    names = ["x", "y", "z"]
    budget = 6
    lines = []

    def value(depth=0, without=()):
        r = rng.choice([v for v in names if v not in without])
        kind = rng.randrange(8 if depth < 2 else 4)
        if kind == 0:
            return f"dup({r})"
        if kind == 1:
            return f"up({r},{rng.randrange(1, n)})"
        if kind == 2:
            return f"down({r},{rng.randrange(1, n)})"
        if kind == 3:
            return f"({rng.getrandbits(rng.choice([1, min(n, 6), n]))}:uint[{n}])"
        if kind == 4:
            return f"({value(depth + 1, without)}+{value(depth + 1, without)})"
        if kind == 5:
            return f"({value(depth + 1, without)}-{value(depth + 1, without)})"
        if kind == 6:
            return f"mixed({value(depth + 1, without)},{value(depth + 1, without)})"
        return f"({value(depth + 1, without)}+{rng.getrandbits(min(n, 5))})"

    def condition(without=()):
        r, s = rng.choice([v for v in names if v not in without]), rng.choice([v for v in names if v not in without])
        kind = rng.randrange(5)
        if kind == 0:
            return f"{r}[{rng.randrange(n)}]"
        if kind == 1:
            return f"{r}<{value(1, without)}"
        if kind == 2:
            return f"{r}=={value(1, without)}"
        if kind == 3:
            return f"{r}<{rng.getrandbits(n)}"
        return f"{r}[{rng.randrange(n)}]⊕{s}[{rng.randrange(n)}]"

    def statement(depth, fixed, indent):
        nonlocal budget
        free = [v for v in names if v not in fixed]
        kind = rng.randrange(10)
        if not free:
            return
        a = rng.choice(free)
        tab = "\t" * indent
        if kind <= 2:
            lines.append(f"{tab}{a}{rng.choice(['+', '-'])}={value(0, (a,))};")
        elif kind == 3:
            lines.append(f"{tab}{a}{rng.choice(['+', '-'])}={rng.getrandbits(n)};")
        elif kind == 4 and budget and depth == 0:
            budget -= 1
            k = rng.randrange(n)
            lines.append(f"{tab}{a}[{k}]:=H({a}[{k}]);")
        elif kind == 5 and len(free) > 1:
            b = rng.choice([v for v in free if v != a])
            lines.append(f"{tab}({a},{b}):=({b},{a});")
        elif kind == 6 and depth < 2:
            # A condition may ask for a register that its block changes only through a copy.
            c = f"c{len(lines)}"
            text = condition()
            lines.append(f"{tab}{c}:={text};")
            before = len(lines)
            asked = [v for v in names if v in text.replace("dup", "").replace("up", "").replace("down", "").replace("uint", "").replace("mixed", "")]
            block(depth + 1, fixed + asked, indent, c)
            lines.append(f"{tab}forget({c}=({text}));")
        elif kind == 7 and depth < 2:
            lines.append(f"{tab}if {condition()}{{ phase({rng.randrange(1, 8)}·π/4); }}")
        elif kind == 8:
            t = f"t{len(lines)}"
            text = value(0)
            lines.append(f"{tab}{t}:={text};")
            asked = [v for v in names if v in text.replace("dup", "").replace("up", "").replace("down", "").replace("uint", "").replace("mixed", "")]
            others = [v for v in names if v not in fixed and v not in asked]
            if others:
                b = rng.choice(others)
                lines.append(f"{tab}{b}{rng.choice(['+', '-'])}={t};")
            lines.append(f"{tab}forget({t}={text});")
        else:
            k = rng.randrange(n)
            lines.append(f"{tab}{a}[{k}]:=X({a}[{k}]);")

    def block(depth, fixed, indent, c):
        tab = "\t" * indent
        lines.append(f"{tab}if {c}{{")
        for _ in range(rng.randrange(1, 4)):
            statement(depth, fixed, indent + 1)
        if rng.randrange(2):
            lines.append(f"{tab}}}else{{")
            for _ in range(rng.randrange(1, 3)):
                statement(depth, fixed, indent + 1)
        lines.append(f"{tab}}}")

    for v in names:
        lines.append(f"\t{v}:={rng.getrandbits(n)}:uint[{n}];")
    for _ in range(rng.randrange(1, 4)):
        v, k = rng.choice(names), rng.randrange(n)
        lines.append(f"\t{v}[{k}]:=H({v}[{k}]);")
    for _ in range(rng.randrange(4, 14)):
        statement(0, [], 1)
    helpers = """def up[n:!ℕ](const x:uint[n],k:!ℕ)lifted:uint[n]{ return ((vector(k,0:𝔹)~((x as 𝔹^n)[0..n sub k])) coerce 𝔹^n) as uint[n]; }
def down[n:!ℕ](const x:uint[n],k:!ℕ)lifted:uint[n]{ return ((((x as 𝔹^n)[k..n])~vector(k,0:𝔹)) coerce 𝔹^n) as uint[n]; }
def mixed[n:!ℕ](const x:uint[n],const y:uint[n])lifted:uint[n]{ z:=dup(x); for i in 0..n{ z[i]⊕=y[i]; } return z; }
"""
    return helpers + "def main(){\n" + "\n".join(lines) + "\n\treturn (x,y,z);\n}\n"


def looks(number: int) -> str:
    """Tables, vectors of registers and of qubits, and indices in superposition: components are read, written and exchanged there."""
    rng = random.Random(f"looks {number}")
    w = rng.choice([1, 2, 2, 3, 3, 4])
    n = 2**w if rng.random() < 0.6 else rng.randint(2, 2**w + 3)
    m = rng.choice([1, 2, 3, 5, 8, 33, 64, 70]) if rng.random() < 0.8 else rng.randint(1, 9)
    lines, loops = [], 0
    vectors = ["a", "b"][:rng.randint(1, 2)]
    indices = ["i", "j"][:rng.randint(1, 2)]
    lines.append(f"\tt:=[{','.join(str(rng.getrandbits(m)) for _ in range(n))}]:{rng.choice([f'!uint[{m}]^{n}', f'!uint[{m}][]'])};")
    lines.append(f"\tu:=[{','.join(str(rng.randrange(2**w)) for _ in range(n))}]:!uint[{w}]^{n};")
    for v in vectors:
        lines.append(f"\t{v}:=[{','.join(str(rng.getrandbits(m)) for _ in range(n))}]:uint[{m}]^{n};")
    lines.append(f"\tc:={rng.randrange(2)}:𝔹; y:={rng.getrandbits(m)}:uint[{m}]; q:=vector({n},{rng.randrange(2)}:𝔹);")
    for x in indices:
        lines.append(f"\t{x}:={rng.randrange(2**w)}:uint[{w}];")
        for k in range(w):
            if rng.random() < 0.6:
                lines.append(f"\t{x}[{k}]:=H({x}[{k}]);")
    if rng.random() < 0.4:
        lines.append(f"\t{vectors[0]}[{rng.randrange(n)}][{rng.randrange(m)}]:=H({vectors[0]}[{rng.randrange(n)}][{rng.randrange(m)}]);" if False else "\tc:=H(c);")
    if rng.random() < 0.3:
        k = rng.randrange(n)
        lines.append(f"\t{vectors[0]}[{k}][{rng.randrange(m)}]⊕=c;")

    def value(x, without=()):
        """A number of `m` bits that is found there."""
        v = rng.choice([v for v in ["t", "t", *vectors] if v not in without])
        k = f"u[{x}]" if rng.random() < 0.2 and v == "t" else x
        return rng.choice([f"{v}[{k}]", f"{v}[{k}]", f"{v}[{k}]", f"({v}[{k}]+{rng.getrandbits(m)})", f"({v}[{k}]⊕t[{x}])"])

    def statement(depth, fixed, indent):
        nonlocal loops
        tab = "\t" * indent
        x, v = rng.choice(indices), rng.choice(vectors)
        kind = rng.randrange(18)
        if kind <= 3:
            lines.append(f"{tab}y{rng.choice(['⊕', '+', '-'])}={value(x)};")
        elif kind >= 16 and depth < 2:  # (nothing looks beyond the end)
            lines.append(f"{tab}if {x}<{n}{{")
            for _ in range(rng.randint(1, 2)):
                statement(depth + 1, [*fixed, x], indent + 1)
            lines.append(f"{tab}}}")
        elif kind <= 5:
            lines.append(f"{tab}{v}[{x}]{rng.choice(['⊕', '+', '-'])}={rng.choice(['y', str(rng.getrandbits(m)), f't[{x}]'])};")
        elif kind == 6:
            lines.append(f"{tab}({v}[{x}],y):=(y,{v}[{x}]);")
        elif kind == 7:
            lines.append(f"{tab}q[{x}]:=X(q[{x}]);")
        elif kind == 8 and "c" not in fixed:
            lines.append(f"{tab}c⊕={rng.choice([f'q[{x}]', f't[{x}]<t[0]', f'{v}[{x}][{rng.randrange(m)}]', f'{v}[{x}]=y'])};")
        elif kind == 9 and x not in fixed:
            lines.append(f"{tab}{x}{rng.choice([f'+={rng.randrange(1, 2**w)}', f'⊕={rng.randrange(1, 2**w)}'] + [f'⊕={o}' for o in indices if o != x])};")
        elif kind == 10 and depth < 2:
            c = rng.choice(["c", f"q[{rng.randrange(n)}]", f"{x}[{rng.randrange(w)}]", f"{x}={rng.randrange(2**w)}"])
            lines.append(f"{tab}if {c}{{")
            for _ in range(rng.randint(1, 2)):
                statement(depth + 1, [*fixed, c[0]], indent + 1)
            if rng.random() < 0.4:
                lines.append(f"{tab}}}else{{")
                statement(depth + 1, [*fixed, c[0]], indent + 1)
            lines.append(f"{tab}}}")
        elif kind == 11 and depth < 2:
            loops += 1
            t = f"s{loops}"
            text = value(x)
            lines.append(f"{tab}{t}:={text};")
            lines.append(f"{tab}y{rng.choice(['+', '⊕'])}={t};" if "y" not in text else f"{tab}c⊕={t}[0];" if "c" not in fixed else f"{tab}if {t}=1{{ phase(0.3); }}")
            lines.append(f"{tab}forget({t}={text});")
        elif kind == 12:
            lines.append(f"{tab}if {rng.choice([f'q[{x}]', f't[{x}]>1', f'{v}[{x}]=y'])}{{ phase({rng.choice(['π', 'π/2', '0.7'])}); }}")
        elif kind == 13:
            k = rng.randrange(n)
            lines.append(f"{tab}{v}[{k}]{rng.choice(['⊕', '+'])}={rng.choice(['y', str(rng.getrandbits(m)), f't[{x}]'])};")
        elif kind == 14 and len(vectors) > 1:
            lines.append(f"{tab}(a[{x}],b[{x}]):=(b[{x}],a[{x}]);")
        else:
            lines.append(f"{tab}{v}[{x}][{rng.randrange(m)}]⊕={rng.choice(['c', '1', f'q[{x}]'])};")

    for _ in range(rng.randrange(2, 9)):
        statement(0, [], 1)
    return "def main(){\n" + "\n".join(lines) + f"\n\treturn ({','.join([*vectors, *indices, 'c', 'y', 'q'])});\n}}\n"


def arrays(number: int) -> str:
    """Classical arrays, arrays of these, vectors and tuples of them, whose components change one at a time while others may still have the array."""
    rng = random.Random(f"arrays {number}")
    k = rng.randint(2, 5)
    kinds = {"a": "one", "b": "one", "c": "two", "d": "two", "v": "vector", "t": "pair"}
    lines, made = [], 0

    def number_(depth=0):
        r = rng.randrange(9 if depth < 2 else 3)
        if r == 0:
            return str(rng.randrange(20))
        if r == 1:
            return "x"
        if r <= 3:
            return f"{array(depth + 1)}.length" if r == 3 else "y"
        if r <= 5:
            a = array(depth + 1)
            return f"{a}[{number_(depth + 1)}%{a}.length]"
        if r == 6:
            return f"v[{rng.randrange(k)}]"
        if r == 7:
            return f"sum({array(depth + 1)})"
        return f"({number_(depth + 1)}+{number_(depth + 1)})%97"

    def array(depth=0):
        r = rng.randrange(6)
        if r <= 2 or depth > 1:
            return rng.choice("ab")
        if r == 3:
            return "t[0]"
        c = rng.choice("cd")
        return f"{c}[{rng.randrange(3)}%{c}.length]"

    def statement(depth, indent):
        nonlocal made
        tab = "\t" * indent

        def first(value):
            """A variable that has a number: an index, or what a component becomes, may not ask for the array while that changes."""
            nonlocal made
            made += 1
            lines.append(f"{tab}n{made}:={value}:!ℕ;")
            return f"n{made}"

        def at(a):
            return first(f"{number_(1)}%{a}.length")

        r = rng.randrange(20)
        a, b = rng.choice(["ab", "ba"])
        c, d = rng.choice(["cd", "dc"])
        i = rng.randrange(3)
        if r <= 3:
            i, v = at(a), first(number_())
            lines.append(f"{tab}{a}[{i}]={v};")
        elif r == 4:
            lines.append(f"{tab}{a}={array()};")
        elif r == 5:
            v = first(number_())
            lines.append(f"{tab}{a}~=[{v}];")
        elif r <= 7:
            i = first(f"{i}%{c}.length")
            j, v = at(f"{c}[{i}]"), first(number_())
            lines.append(f"{tab}{c}[{i}][{j}]={v};")
        elif r == 8:
            i = first(f"{i}%{c}.length")
            made += 1
            lines.append(f"{tab}w{made}:={array()}; {c}[{i}]=w{made};")
        elif r == 9:
            lines.append(f"{tab}({a},{b})=({b},{a});" if rng.randrange(2) else f"{tab}{c}={d};")
        elif r == 10:
            made += 1
            lines.append(f"{tab}w{made}:={array()}; {c}~=[w{made}];")
        elif r == 11:
            i, v = first(f"{number_(1)}%{k}"), first(number_())
            lines.append(f"{tab}v[{i}]={v};")
        elif r == 12:
            i, v = at("t[0]"), first(number_())
            lines.append(f"{tab}t[0][{i}]={v};" if rng.randrange(2) else f"{tab}t=({array()},{v});")
        elif r == 13:
            v = first(number_())
            lines.append(f"{tab}{a}={rng.choice(['put', 'fill', 'twice'])}({array()},{v});")
        elif r == 14:
            v = first(number_())
            lines.append(f"{tab}{rng.choice('xy')}={v};")
        elif r <= 16 and depth < 2:
            made += 1
            j = f"i{made}"
            lines.append(f"{tab}for {j} in 0..{rng.choice([str(rng.randint(0, 5)), f'{a}.length%7'])}{{")
            for _ in range(rng.randint(1, 3)):
                statement(depth + 1, indent + 1)
            if rng.randrange(2):
                made += 1
                lines.append(f"{tab}\tn{made}:={j}%{a}.length; m{made}:={rng.choice([j, f'{b}[{j}%{b}.length]', number_()])}:!ℕ; {a}[n{made}]=m{made};")
            lines.append(f"{tab}}}")
        elif r == 17 and depth < 3:
            lines.append(f"{tab}if {number_()}%2=0{{")
            for _ in range(rng.randint(1, 2)):
                statement(depth + 1, indent + 1)
            if rng.randrange(2):
                lines.append(f"{tab}}}else{{")
                statement(depth + 1, indent + 1)
            lines.append(f"{tab}}}")
        elif r == 18:
            i, v = at(a), first(number_())
            made += 1
            lines.append(f"{tab}old{made}:={array()}; {a}[{i}]={v}; y=sum(old{made});")
        else:
            v = first(number_())
            lines.append(f"{tab}if q{{ phase({v}%8·π/4); }}")

    def list_(n):
        return "[" + ",".join(str(rng.randrange(30)) for _ in range(n)) + "]"

    lines.append(f"\ta:={list_(rng.randint(1, 6))}:!ℕ[]; b:={list_(rng.randint(1, 6))}:!ℕ[]; x:={rng.randrange(9)}:!ℕ; y:={rng.randrange(9)}:!ℕ; q:=H(0:𝔹);")
    lines.append(f"\tc:=[{','.join(list_(rng.randint(1, 4)) for _ in range(rng.randint(1, 3)))}]:!ℕ[][]; d:=[{list_(2)},{list_(3)}]:!ℕ[][]; v:={list_(k)}:!ℕ^{k}; t:=({list_(3)},{rng.randrange(9)}):!ℕ[]×!ℕ;")
    for _ in range(rng.randint(4, 14)):
        statement(0, 1)
    helpers = """def sum(a:!ℕ[])lifted:!ℕ{ r:=0:!ℕ; for i in 0..a.length{ r+=a[i]; } return r%89; }
def put(moved a:!ℕ[],x:!ℕ)qfree:!ℕ[]{ a[x%a.length]=x; return a; }
def fill(moved a:!ℕ[],x:!ℕ)qfree:!ℕ[]{ b:=a; for i in 0..a.length{ if i%2=0{ a[i]=x+i; }else{ b[i]=a[i-1]; } } if x%2=0{ return a; } return b; }
def twice(moved a:!ℕ[],x:!ℕ)qfree:!ℕ[]{ b:=put(a,x); c:=put(b,x+1); c[0]=b[0]+a[0]; return c; }
"""
    return helpers + "def main(){\n" + "\n".join(lines) + "\n\treturn (a,b,c,d,v,t,x,y,q);\n}\n"


KINDS = {"blocks": random_blocks.program, "conditions": random_conditions.program, "rounds": random_rounds.program, "words": words, "looks": looks, "arrays": arrays}
KINDS.update({f"{kind}-x": lambda number, program=program: program(number).replace("H(", "X(") for kind, program in list(KINDS.items())})
# (Silq's library computes the bits that residues need as ceil(log₂(N)) with floating-point numbers: that is one bit too
# few for numbers a little above a power of two, from 2⁴⁹+1 on. In HQIR the residue has only these.)
MODULI = {str(2**70 + 1): str(10**21 + 117)}


def run(command: list[str], work: Path, timeout: int = 120) -> tuple[int | str, str, str]:
    try:
        r = subprocess.run(command, cwd=work, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", "", ""
    return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")


def same(a: str, b: str, circuit: bool = False) -> bool:
    """Whether two states are printed as the same, but for the last digits of the numbers and the width of their columns. (Of a circuit,
    no one says what the phase of the whole state is.)"""
    if a == b:
        return True
    term = re.compile(r"([+-]? ?)√([0-9.e-]+)(?:∠ ?(-?[0-9.]+))? · \|(.*)⟩")
    x, y = term.findall(a), term.findall(b)
    if not x or len(x) != len(y) or term.sub("", a).split() != term.sub("", b).split():
        return False

    def number(t: tuple[str, ...]) -> complex:
        import cmath
        import math
        return (-1 if "-" in t[0] else 1) * math.sqrt(float(t[1])) * cmath.exp(1j * float(t[2] or 0))
    phase = number(y[0]) / number(x[0]) if circuit else 1
    return abs(abs(phase) - 1) < 1e-4 and all(s[3].strip() == t[3].strip() and abs(number(s) * phase - number(t)) < 1e-5 for s, t in zip(x, y))


def compare(silq: str, hqir: str, slq2d: str, kind: str, number: int, work: Path) -> list[str]:
    """What differs."""
    source = work / "p.slq"
    text = KINDS[kind](number)
    for known, other in MODULI.items():
        text = text.replace(known, other)
    source.write_text(text, encoding="utf-8")
    expected = run([silq, "--run", "p.slq"], work)
    if expected[0] == "timeout" or "p.slq:" in expected[2] and not expected[1] and "bad forget" not in expected[2] and "out of bounds" not in expected[2]:
        return ["skipped"] # (it takes too long, or Silq refuses the program)
    forms = {"silq --compile": [silq, "--compile", "--", "p.slq"]}
    if hqir != "-":
        forms["hqir -O3"] = [hqir, "--silq-compiler", silq, "-O3", "--dump", "p.slq"]
        for options in filter(None, os.environ.get("HQ_QASM", "").split(";")):
            options = [] if options == "1" else options.split()
            forms[" ".join(["hqir -O3 --qasm", *options])] = [hqir, "--silq-compiler", silq, "-O3", "--qasm", *options, "p.slq"]
    for arithmetic in filter(None, os.environ.get("HQ_ARITHMETIC", "").split(";")):
        forms[f"silq --compile --arithmetic-{arithmetic}"] = [silq, "--compile", f"--arithmetic-{arithmetic}", "--", "p.slq"]
        if hqir != "-":
            made = work / f"{arithmetic}.hqir"
            made.write_text(run(forms[f"silq --compile --arithmetic-{arithmetic}"], work)[1], encoding="utf-8")
            forms[f"hqir -O3 after --arithmetic-{arithmetic}"] = [hqir, "-O3", "--dump", "--no-strip", made.name]
    different = []
    for form, command in forms.items():
        code, text, said = run(command, work)
        if code != 0:
            if expected[0] == 0:
                different.append(f"{form} refuses it: {said[-200:]}")
            continue
        circuit = "--qasm" in form
        if circuit and expected[0] != 0: # (there is no failure in a circuit)
            continue
        (work / ("p.qasm" if circuit else "p.hqir")).write_text(text, encoding="utf-8")
        got = run([slq2d, "--run", *(["--match-silq=p.slq", "p.qasm"] if circuit else ["--match-silq", "p.hqir"])], work)
        if not same(got[1], expected[1], circuit) or (got[0] == 0) != (expected[0] == 0):
            different.append(f"{form}: {got[0]}, {got[1][-300:]!r}, {got[2][-200:]!r} for {expected[0]}, {expected[1][-300:]!r}, {expected[2][-200:]!r}")
    return different


def main() -> int:
    silq, hqir, slq2d, first, count = sys.argv[1:4] + [int(x) for x in sys.argv[4:6]]
    kinds = sys.argv[6:] or list(KINDS)
    bad = skipped = done = 0
    with tempfile.TemporaryDirectory() as folder:
        for number in range(first, first + count):
            for kind in kinds:
                different = compare(os.path.abspath(silq), hqir if hqir == "-" else os.path.abspath(hqir), os.path.abspath(slq2d), kind, number, Path(folder))
                done += 1
                if different == ["skipped"]:
                    skipped += 1
                    continue
                for d in different:
                    print(f"{kind} {number}: {d}", flush=True)
                bad += bool(different)
    print(f"{done} programs, {bad} different" + (f", {skipped} that Silq refuses or that take the simulator too long" if skipped else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
