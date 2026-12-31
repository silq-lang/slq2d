#!/usr/bin/env python3
"""Random Silq programs that measure in the middle of what they do.

    python3 tests/random_measurements.py SILQ SLQ2D FIRST COUNT [RUNS]

runs COUNT programs, numbered from FIRST, RUNS times each (60 unless said
otherwise) through the simulator and through slq2d. A program is one of those
of random_conditions.py, with measurements among its statements: of a variable
that is used up and starts again as what was found, of one that goes on, of a
copy, of several variables at once, of the result of a gate, inside functions
and in loops; what was found decides what is done next. It returns what it
found, as numbers, and the whole state that is left. For whatever both have
found, that state has to be the same to the last character, and either has to
find it about as often as the other.

`program(number)` gives the text of a program, for the tests.
"""
import collections
import os
import random
import re
import subprocess
import sys
import tempfile

import random_conditions
from random_conditions import QUBITS

HEAD = random_conditions.HEAD + """def look(const x:𝔹){ return measure(x); }
def look3(const x:𝔹^3){ return measure(x); }
def lookx(const x:uint[3]){ return measure(x); }
def lookp(const p:𝔹×uint[2]){ return measure(p); }
def dance(x:𝔹){ y:=H(0:𝔹); if y { x:=X(x); } r:=measure(y); if r { x:=X(x); } return (x,r); }
def carry(x:𝔹){
	(a,b):=(H(0:𝔹),0:𝔹);
	if a { b:=X(b); }
	if x { a:=X(a); }
	x:=H(x);
	(r,s):=(measure(x),measure(a));
	if s { b:=X(b); }
	if r { b:=Z(b); }
	return (b,r,s);
}
def ask(const x:𝔹,y:𝔹){ if x { y:=H(y); } return measure(y); }
def again(x:𝔹){ r:=measure(x); return (H(r:𝔹),r); }
def until(x:𝔹,ms:!ℤ[]){
	(r,k):=(true,0);
	while r&&k<3 {
		y:=H(0:𝔹);
		if y { x:=H(x); }
		y:=H(y);
		r=measure(y);
		ms~=[r:!ℤ];
		k+=1;
	}
	return (x,ms);
}
def wide(n:!ℕ,q:𝔹){ y:=0:uint[n]; for i in 0..n { y[i]:=H(y[i]); } if y==n { q:=X(q); } r:=measure(y); return (q,r as !ℤ); }
def all[n:!ℕ](v:𝔹^n){ return [measure(x) for x in v]; }
"""


def program(number):
    rng = random.Random(number)
    lines = [HEAD, "def main(){", "\tms:=[]:!ℤ[];"]
    lines += [f"\t{name}:={rng.choice(['H(0:𝔹)', 'H(0:𝔹)', '0:𝔹', '1:𝔹'])};" for name in QUBITS]
    lines.append(f"\tx:={rng.randrange(0, 8)}:uint[3];")
    lines.append("\tv:=vector(3,0:𝔹);")
    lines.append(f"\ta:=[{rng.choice(['H(0:𝔹)', '0:𝔹'])},{rng.choice(['0:𝔹', '1:𝔹'])}]:𝔹[];")
    lines.append(f"\tp:=({rng.choice(['H(0:𝔹)', '1:𝔹'])},{rng.randrange(0, 4)}:uint[2]);")
    lines.append(f"\tc:={rng.choice(['true', 'false'])};")
    lines.append(f"\tn:={rng.randrange(0, 4)}:!uint[2];")
    lines.append("\tw:=[1,0]:!𝔹^2;")
    length = [2]
    found = []  # the names of the bits that were measured so far

    def step(depth, top=True):
        return random_conditions.statement(rng, depth, frozenset(), length, top)

    def measured():
        """A measurement: at most three bits."""
        bit = f"m{len(found)}"
        q, r = rng.sample(QUBITS, 2)
        kind = rng.choice(["used up", "goes on", "goes on", "copy", "gate", "two", "vector", "vector on", "integer on", "integer", "pair on",
                           "component", "fresh", "fresh on", "dance", "carry", "ask", "again", "loop", "condition", "expression", "decided", "swapped",
                           "until", "width", "all", "each", "index", "array", "nested", "classical too"])
        def one(value):
            found.append(bit)
            return f"{bit}:={value}; ms~=[{bit}:!ℤ];"
        if kind == "used up":
            return one(f"measure({q})") + f" {q}:={bit}:𝔹;"
        if kind == "goes on":
            return one(f"look({q})")
        if kind == "copy":
            return one(f"measure(dup({q}))")
        if kind == "gate":
            return one(f"measure({rng.choice(['H', 'X', 'Y'])}({q}))") + f" {q}:={rng.choice(['0', '1'])}:𝔹;"
        if kind == "two":
            return f"(k,l):=measure(({q},{r})); ms~=[k:!ℤ,l:!ℤ]; ({q},{r}):=(k:𝔹,l:𝔹);"
        if kind == "vector":
            return "t:=measure(v); ms~=[t[0]:!ℤ,t[1]:!ℤ,t[2]:!ℤ]; v:=t:𝔹^3;"
        if kind == "vector on":
            return "ms~=[look3(v) as !uint[3] as !ℤ];"
        if kind == "integer on":
            return "ms~=[lookx(x) as !ℤ];"
        if kind == "integer":
            return "t:=measure(x); ms~=[t as !ℤ]; x:=t:uint[3];"
        if kind == "pair on":
            return "(k,l):=lookp(p); ms~=[k:!ℤ,l as !ℤ];"
        if kind == "component":
            return one(f"measure(dup({rng.choice(['v[0]', 'v[2]', 'p[0]', 'a[1]', 'x[1]', 'a[0]'])}))")
        if kind == "fresh":
            return one("measure(H(0:𝔹))") + f" if {bit} {{ {q}:=X({q}); }}"
        if kind == "fresh on":
            return "u:=H(0:𝔹); " + one("look(u)") + f" if u {{ {q}:=X({q}); }} forget(u={bit}:𝔹);"
        if kind == "dance":
            found.append(bit)
            return f"({q},{bit}):=dance({q}); ms~=[{bit}:!ℤ];"
        if kind == "carry":
            return f"({q},k,l):=carry({q}); ms~=[k:!ℤ,l:!ℤ];"
        if kind == "ask":
            return one(f"ask({q},{r})") + f" {r}:=0:𝔹;"
        if kind == "again":
            found.append(bit)
            return f"({q},{bit}):=again({q}); ms~=[{bit}:!ℤ];"
        if kind == "loop":
            return f"for i in 0..2{{ {q}:=H({q}); ms~=[look({q}):!ℤ]; }}"
        if kind == "condition":
            return one(f"look({q})") + f" if {bit} {{ {step(1, False)} }} else {{ {step(0, False)} }}"
        if kind == "expression":
            return one(rng.choice([f"measure({q}&&{r})", f"measure(x=={rng.randrange(0, 8)})", f"measure(x<{rng.randrange(1, 8)})", f"measure({q}⊕{r})"]))
        if kind == "until":
            return f"({q},ms):=until({q},ms);"
        if kind == "width":
            return f"({q},k):=wide({rng.randrange(1, 3)}+(look({r}):!ℕ),{q}); ms~=[k,look({r}):!ℤ];"
        if kind == "all":
            return "t:=all(v); ms~=[t[0]:!ℤ,t[1]:!ℤ,t[2]:!ℤ]; v:=vector(3,0:𝔹); v[1]:=X(v[1]);"
        if kind == "each":
            return "ms~=[look(v[i]):!ℤ for i in 0..3];"
        if kind == "index":
            return one(f"look({q})") + f" v[1+{bit}]:=H(v[1+{bit}]); if {r} {{ v[2-{bit}]:=X(v[2-{bit}]); }}"
        if kind == "array":
            return "t:=measure(dup(a)); ms~=[(b:!ℤ) for b in t];"
        if kind == "nested":
            return f"(k,l):=measure((dup({q}),(3,dup({r})))); ms~=[k:!ℤ,l[0],l[1]:!ℤ];"
        if kind == "classical too":
            return "(k,l):=measure((c:𝔹,n:uint[2])); ms~=[k:!ℤ,l as !ℤ]; c:=k:!𝔹; n:=l:!uint[2];"
        if kind == "decided" and found:
            return f"if {rng.choice(found)} {{ {step(1, False)} }}"
        if kind == "swapped":
            return f"({q},{r}):=({r},{q}); " + one(f"look({r})")
        return one(f"look({q})")

    for _ in range(rng.randrange(2, 5)):
        lines += ["\t" + step(2) for _ in range(rng.randrange(0, 3))]
        # (`k`, `l` and `t` are others each time.)
        lines.append("\t" + re.sub(r"\b([klt])\b", rf"\1_{len(lines)}", measured()))
    lines += ["\t" + step(2) for _ in range(rng.randrange(0, 3))]
    lines += ["\treturn (ms,(" + ",".join(QUBITS) + ",x,v,a,p,c,n,w));", "}"]
    return "\n".join(lines) + "\n"


def outcomes(text):
    """What was found -> the states that were printed for it, and how often."""
    runs, there = [[]], 0.0
    for line in text.splitlines():
        # (Nothing is between two runs: one ends where its probabilities are 1, each of which has seven digits or more.)
        if there > 1 - 1e-7 * (len(runs[-1]) + 1):
            runs.append([])
            there = 0.0
        runs[-1].append(line)
        there += float(re.search(r"√([0-9.]+(?:e[-+]?\d+)?)", line)[1])
    found = collections.defaultdict(collections.Counter)
    for lines in runs:
        start = lines[0].find("([") + 1
        found[lines[0][start:lines[0].find("]", start) + 1]]["\n".join(lines)] += 1
    return found


def compare(silq, slq2d, number, runs=60, options=(), path=None):
    """What is wrong with what slq2d finds, or nothing; and how many different things both have found."""
    with tempfile.TemporaryDirectory() as work:
        if path is None:
            path = os.path.join(work, f"p{number}.slq")
        with open(path, "w", encoding="utf-8") as file:
            file.write(program(number))
        # (slq2d also as it does what comes after many operations, and in larger states: SLQ_EXACT=0.)
        ran = [subprocess.run(tool + ["--run", f"--repeat={runs}", path], capture_output=True, text=True, timeout=900, check=False, env={**os.environ, **settings})
               for tool, settings in (([silq], {}), ([slq2d, "--dflags=-O0", *options], {}), ([slq2d, "--dflags=-O0", *options], {"SLQ_EXACT": "0"}))]
    if any(run.returncode for run in ran):
        return [f"{'silq' if ran[0].returncode else 'slq2d'} fails: " + next(run.stderr for run in ran if run.returncode)[:600]], 0
    theirs, *all_ours = (outcomes(run.stdout) for run in ran)
    wrong = []
    for ours, how in zip(all_ours, ("", " with SLQ_EXACT=0")):
        for what in sorted(set(theirs) | set(ours)):
            a, b = theirs.get(what, {}), ours.get(what, {})
            times = sum(a.values()) if a else 0, sum(b.values()) if b else 0
            if a and b and set(a) != set(b):
                wrong.append(f"after {what}{how}:\n{next(iter(a))[:700]}\n---\n{next(iter(b))[:700]}")
            elif abs(times[0] - times[1]) > 5 * sum(times) ** 0.5:
                wrong.append(f"{what} was found {times[0]} times by silq and {times[1]} times by slq2d{how}")
    return wrong, len(set(theirs) & set(all_ours[0]))


def main():
    silq, slq2d, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    runs = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    different = 0
    for number in range(first, first + count):
        wrong, both = compare(silq, slq2d, number, runs)
        if wrong:
            different += 1
            print(number, "DIFFERENT")
            print("\n".join(wrong)[:3000])
        else:
            print(number, "same,", both, "outcomes")
        sys.stdout.flush()
    print("different:", different)
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
