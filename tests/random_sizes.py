#!/usr/bin/env python3
"""Random functions on registers whose widths are computed: from parameters in brackets, step by step and by other functions.

    python3 tests/random_sizes.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_sizes.py show NUMBER

makes up COUNT programs, numbered from FIRST. Each has a few functions `def f[n:!ℕ,m:!ℕ](const a:uint[n],x:uint[m])`, which
apply gates, sums and phases to `x`, make registers of a width that they compute (by sums and products, by loops and
conditions, by way of square roots, logarithms and quotients), and call the ones before them: with other widths, under
quantum conditions, backwards, and through a parameter that is a function. `main` calls them for widths that are written
out, computed, or only known to the running program. slq2d has to end in the state that the simulator ends in: with what
it finds out about widths when it translates a program and without (SLQ2D_WIDTHS=0), when no gate waits and when they do,
and with the places of variables that have ended used again at once (SLQ_REUSE=1).
"""
import math
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import SMALL, apart

HELPERS = """def hid(n:!ℕ){ return n+measure(0:𝔹); }
def lg(a:!ℕ)lifted:!ℕ{ r:=0:!ℕ; while 2^r<a { r=r+1; } return r; }
def isq(n:!ℕ)lifted:!ℕ{ r:=0:!ℕ; while (r+1)·(r+1)≤n { r=r+1; } return r; }
def fl(r:!ℝ)lifted:!ℕ{ return floor(r) coerce !ℕ; }
def cl(r:!ℝ)lifted:!ℕ{ return ceil(r) coerce !ℕ; }
def pick(c:!𝔹,a:!ℕ,b:!ℕ)lifted:!ℕ{ if c { return a; } else { return b; } }
def widen[n:!ℕ,s:!ℕ](const a:uint[n])lifted:uint[s]{ r:=0:uint[s]; for i in 0..n{ if a[i]{ r+=2^i; } } return r; }
"""


class Sizes:
    def __init__(self, rng):
        self.rng = rng
        self.made = 0
        self.functions = [self.function(k) for k in range(rng.randint(2, 4))]
        self.main = self.start()

    def text(self):
        return HELPERS + "".join(self.functions) + self.main

    def size(self, known, most=3):
        """An expression for a width, and what it is for the numbers that the program has where it is written."""
        rng = self.rng
        while True:
            (a, x), (b, y) = rng.choice(known), rng.choice(known)
            c, d = rng.randint(1, 3), rng.randint(1, 3)
            text, value = rng.choice([
                (a, lambda: x), (f"{a}+{c}", lambda: x + c), (f"{a}+{b}", lambda: x + y), (f"({a}+{c}) sub {d}", lambda: x + c - d if x + c >= d else 0),
                (f"{a}·{b}", lambda: x * y), (f"({a}·{c}+{d}) div 2", lambda: (x * c + d) // 2), (f"(2^{a}) div {d}", lambda: 2 ** x // d),
                (f"lg({a}+{c})", lambda: math.ceil(math.log2(x + c))), (f"lg(2^{a}+{c})", lambda: math.ceil(math.log2(2 ** x + c))),
                (f"isq({a}·{c}+{b})", lambda: math.isqrt(x * c + y)), (f"fl(sqrt({a}·{c}+{b}))", lambda: math.isqrt(x * c + y)),
                (f"fl({a}/{d}+{c})", lambda: math.floor((x + c * d) / d)), (f"cl({a}·{c}/{d})", lambda: -(-x * c // d)),
                (f"cl(log(2^{a}·{c})/log(2))", lambda: math.ceil(math.log(2 ** x * c) / math.log(2))), (f"cl(log2({a}+{c}))", lambda: math.ceil(math.log2(x + c))),
                (f"fl(max({a}·2/3,{c}))", lambda: max(x * 2 // 3, c)), (f"fl(min({a}·{c},{b}+0.5))", lambda: min(x * c, y)),
                (f"(if {a}>{b} then {a} else {c})", lambda: x if x > y else c), (f"pick({a}={b},{c},{d})", lambda: c if x == y else d),
                (f"round({a}/2) coerce !ℕ", lambda: math.floor(x / 2 + 0.5)), (f"fl(abs({a}-{b}))+{c}", lambda: abs(x - y) + c),
            ])
            value = value()
            if 1 <= value <= most:
                return text, value

    def bit(self, name, width):
        """A bit of a register, at a place that is there."""
        rng = self.rng
        k = rng.randrange(width[1])
        return f"{name}[{rng.choice([str(k), str(k), f'{width[0]}-{width[1] - k}'])}]"

    def step(self, known, a, n, x, m, before, depth):
        """A statement of a function: `a` is a register that it looks at, of a width `n`, and `x` one that it changes."""
        rng = self.rng
        gate = lambda: rng.choice([f"{b}:=H({b});" for b in [self.bit(x, m)]] + [f"{b}:=rotY(0.7,{b});" for b in [self.bit(x, m)]] + [f"{b}:=X({b});" for b in [self.bit(x, m)]])
        plain = lambda: rng.choice([gate, gate, lambda: f"{x}+={rng.randint(1, 3)};", lambda: f"if {self.bit(a, n)} {{ {x}+=1; }}", lambda: f"if {self.bit(x, m)} {{ phase(0.3·{rng.choice(known)[0]}); }}",
                                    lambda: f"{self.bit(x, m)}⊕={self.bit(a, n)};", lambda: f"if {a}={rng.randrange(2 ** n[1])} {{ {x}-=1; }}"])()
        way = rng.random()
        self.made += 1
        k = self.made
        if way < 0.3:
            return plain()
        if way < 0.4:
            return f"if {self.bit(a, n)} {{ {gate()} }}"
        if way < 0.5:
            s, value = self.size(known)
            return f"for i in 0..{s} {{ {x}+=i; {plain()} }}"
        if way < 0.62 and depth:
            s, value = self.size(known, 2)
            name, t = f"s{k}", f"t{k}"
            inner = [*known, (name, value)]
            return f"{name}:={s};\n\twith {{ {t}:=widen[{n[0]},{name}]({a}); }} do {{ {' '.join(self.step(inner, t, (name, value), x, m, before, 0) for _ in range(rng.randint(1, 3)))} }}"
        if before:
            f = rng.choice(before)
            call = f"{x}:={f}[{n[0]},{m[0]}]({a},{x});"
            back = f"{x}:=reverse({f}[{n[0]},{m[0]}])({a},{x});"
            return rng.choice([call, call, back, f"{call} {plain()} {back}", f"if {self.bit(a, n)} {{ {call} }}", f"{x}:=through[{n[0]},{m[0]}]({f}[{n[0]},{m[0]}],{a},{x});",
                               f"{x}:=around[{n[0]},{m[0]}]({f}[{n[0]},{m[0]}],{a},{x});"])
        return plain()

    def function(self, number):
        rng = self.rng
        before = [f"f{k}" for k in range(number)]
        n, m = rng.randint(1, 3), rng.randint(1, 3)
        # (What is right for these widths need not be for others: only the bits that any register has are named by number.)
        known = [("n", 1), ("m", 1)]
        lines = [self.step(known, "a", ("n", 1), "x", ("m", 1), before, 1) for _ in range(rng.randint(2, 4))]
        body = "\n\t".join(lines)
        extra = "" if number else """def through[n:!ℕ,m:!ℕ](const g:((const uint[n]×uint[m])!→mfree uint[m]),const a:uint[n],x:uint[m])mfree:uint[m]{ x:=g(a,x); x[0]:=H(x[0]); return x; }
def around[n:!ℕ,m:!ℕ](const g:((const uint[n]×uint[m])!→mfree uint[m]),const a:uint[n],x:uint[m])mfree:uint[m]{ x:=through[n,m](g,a,x); if a[0] { phase(0.4); } x:=reverse(through[n,m])(g,a,x); return x; }
"""
        return f"{extra}def f{number}[n:!ℕ,m:!ℕ](const a:uint[n],x:uint[m])mfree:uint[m]{{\n\t{body}\n\treturn x;\n}}\n"

    def start(self):
        rng = self.rng
        lines, sizes = [], []
        for name in ("n", "m"):
            value = rng.randint(1, 3)
            way = rng.random()
            if way < 0.5:
                said = str(value)
            elif way < 0.7:
                said = f"hid({value})"
            else:
                said, value = self.size([("2", 2), ("3", 3), *sizes])
            lines.append(f"{name}:={said};")
            sizes.append((name, value))
        (_, n), (_, m) = sizes
        lines += [f"a:={rng.randrange(2 ** n)}:uint[n];", f"x:={rng.randrange(2 ** m)}:uint[m];"]
        lines += [f"a[{k}]:=H(a[{k}]);" for k in range(n) if rng.random() < 0.7] + [f"x[{k}]:=H(x[{k}]);" for k in range(m) if rng.random() < 0.5]
        names = [f"f{k}" for k in range(len(self.functions))]
        for _ in range(rng.randint(1, 3)):
            f = rng.choice(names[-2:])
            lines.append(rng.choice([f"x:={f}[n,m](a,x);", f"x:={f}[n,m](a,x);", f"x:=reverse({f}[n,m])(a,x);", f"x:=around[n,m]({f}[n,m],a,x);", f"if a[0] {{ x:={f}[n,m](a,x); }}",
                                     f"a:={f}[m,n](x,a);"]))
        body = "\n\t".join(lines)
        return f"def main(){{\n\t{body}\n\treturn (a,x);\n}}\n"


def program(number):
    return Sizes(random.Random(f"sizes {number}")).text()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source = os.path.join(work, "sizes.slq")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        reference = states(said.stdout)[0] if not said.returncode else None
        for ways in ({}, {"SLQ2D_WIDTHS": "0"}):
            binary = os.path.join(work, "sizes" + "".join(ways))
            built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=900, check=False, env={**os.environ, **ways})
            if built.returncode:
                return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
            for settings in [*SMALL, {"SLQ_REUSE": "1", "SLQ_NARROW_WORDS": "0", "SLQ_CHECK": "1"}]:
                ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
                settings = {**ways, **settings}
                if said.returncode:
                    if ran.returncode == 0 or ran.stderr != said.stderr:
                        wrong.append(f"{number}, {settings}: does not fail as in the simulator: {ran.stderr[:300]!r}, {said.stderr[:300]!r}")
                elif ran.returncode or ran.stderr:
                    wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                elif apart(reference, states(ran.stdout)[0]) > 1e-10:
                    wrong.append(f"{number}, {settings}: another state, {apart(reference, states(ran.stdout)[0]):.2g} apart")
    return wrong, False


def main(silq, slq2d, first, count):
    bad = refused = same = 0
    for number in range(int(first), int(first) + int(count)):
        wrong, no_program = compare(silq, slq2d, number)
        if no_program:
            refused += 1
            if os.environ.get("REFUSED"):
                print("refused", wrong[0], flush=True)
        elif wrong:
            bad += 1
            print("\n".join(wrong), flush=True)
        else:
            same += 1
    print(f"{same} the same, {bad} wrong, {refused} that Silq refuses", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "show":
        print(program(int(sys.argv[2])))
    else:
        sys.exit(main(*sys.argv[1:]))
