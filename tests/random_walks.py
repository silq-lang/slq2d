#!/usr/bin/env python3
"""Random walks: registers that coins move about, in states that are full, nearly full, or neither.

    python3 tests/random_walks.py SILQ SLQ2D FIRST COUNT [SIZE]

makes up COUNT programs, numbered from FIRST. Each has places (`uint[n]`, `int[n]`, `ℤmod[n]`, vectors of small numbers)
and coins, and rounds in which conditions on the coins change the places, and gates and phases the coins and now and then a place.
What slq2d makes of them has to be the same but for rounding when no gate waits and no state is spread out, when they
do in all kinds of ways, on one thread and on several, and with a SIZE of up to 10 (the default) as in the simulator.
SIZE is how many qubits there are about, 16 for example.
"""
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states

THREADS = {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}
SMALL = [{"SLQ_FULL_ROWS": "0", "SLQ_HOLES": "0"},
         {},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1"},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1", "SLQ_HOLES": "64"},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1", "SLQ_HOLES": "8", "SLQ_REFLECT_BITS": "2", "SLQ_DENSE_ROWS": "0"},
         {"SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1", "SLQ_HOLES": "1024", "SLQ_PASS_BITS": "3", "SLQ_REFLECT_BITS": "2", "SLQ_DENSE_ROWS": "4", "SLQ_MIX": "3", **THREADS},
         {"SLQ_LATE": "1", "SLQ_CHECK": "1"}]
LARGE = [{"SLQ_FULL_ROWS": "0", "SLQ_HOLES": "0"},
         {"SLQ_THREADS": "1"},
         {"SLQ_THREADS": "1", "SLQ_CHECK": "1", "SLQ_HOLES": "64"},
         {"SLQ_CHECK": "1", "SLQ_HOLES": "16", "SLQ_REFLECT_BITS": "2", "SLQ_PASS_BITS": "9", "SLQ_MIX": "10"},
         {"SLQ_CHECK": "1", "SLQ_HOLES": "32", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "64"},
         {"SLQ_LATE": "1", "SLQ_THREADS": "1", "SLQ_CHECK": "1"}]


class Walk:
    def __init__(self, rng, size):
        self.rng, self.size = rng, size
        self.places, self.lines = [], []  # name, kind, width or modulus
        room = size
        coins = rng.choice(["uint", "uint", "bits"])
        k = rng.randint(1, 3 if size > 8 else 2)
        room -= k
        self.coins = [f"c[{i}]" for i in range(k)] if coins == "uint" else [f"c{i}" for i in range(k)]
        self.coin = coins == "uint" and k
        self.lines += [f"c:=0:uint[{k}];"] if coins == "uint" else [f"{c}:=0:𝔹;" for c in self.coins]
        small = size <= 10
        kind = width = None
        for name in "xyzw"[:rng.randint(1, 3)]:
            if kind is None or rng.random() < 0.6:
                kind = rng.choice(["uint", "uint", "int", "int", "mod", "vector"])
                width = rng.randint(2, 4) if small else rng.randint(3, 8)
            bits = width if kind != "vector" else 2 * width
            if bits > room:
                break
            room -= bits
            if kind == "mod":
                size_ = rng.randint(2 ** (width - 1) + 1, 2 ** width)
                self.places.append((name, "mod", size_))
                self.lines.append(f"{name}:={rng.randrange(size_)}:ℤmod[{size_}];")
            elif kind == "vector":
                self.places.append((name, "vector", width))
                self.lines.append(f"{name}:=vector({width},{rng.randrange(4)}:uint[2]);")
            else:
                self.places.append((name, kind, width))
                value = rng.randrange(2 ** width) - (2 ** (width - 1) if kind == "int" else 0) if rng.random() < 0.5 else 0
                self.lines.append(f"{name}:={value}:{kind}[{width}];")
        if not self.places:
            self.places.append(("x", "uint", 3))
            self.lines.append("x:=0:uint[3];")
        # Some of the bits of the places start in superposition, and the coins do.
        for name, kind, width in self.places:
            if kind in ("uint", "int") and rng.random() < 0.4:
                self.lines += [f"{name}[{i}]:=H({name}[{i}]);" for i in range(width) if rng.random() < 0.7]
        self.lines += [f"{c}:={rng.choice([f'H({c})', f'rotY(0.7,{c})', f'rotX(1.1,{c})'])};" for c in self.coins]
        rounds = rng.randint(2, 6) if small else rng.randint(4, 40)
        body = [self.step()]
        for _ in range(rng.randint(2, 6)):
            body.append(rng.choice([self.step, self.toss, self.toss, self.toss, self.phase, self.place, self.other])())
        self.lines.append(f"for i in [0..{rounds}) {{")
        self.lines += ["\t" + line for line in body]
        self.lines.append("}")
        if rng.random() < 0.3:
            self.lines += [self.step(), self.toss()]

    def text(self, name="main"):
        body = "\n\t".join(self.lines)
        given = [p[0] for p in self.places] + (["c"] if self.coin else self.coins)
        return f"def {name}(){{\n\t{body}\n\treturn ({','.join(given)},0);\n}}\n"

    def angle(self):
        return self.rng.choice(["0.3", "0.8", "-0.4", "1.9", "π/4", "0.1·(i%3+1)"]) if self.lines and self.lines[-1] != "}" else "0.7"

    def change(self, avoid=()):
        """A statement that makes a place another one."""
        rng = self.rng
        name, kind, width = rng.choice([p for p in self.places if p[0] not in avoid] or self.places)
        if kind == "mod":
            alike = [p[0] for p in self.places if p[1:] == (kind, width) and p[0] != name]
            return f"{name}{rng.choice(['+=', '-='])}{rng.choice(alike) if alike and rng.random() < 0.4 else rng.randrange(1, width)};"
        if kind == "vector":
            k = rng.randrange(width)
            j = rng.choice([j for j in range(width) if j != k])
            return rng.choice([f"{name}[{k}]+={rng.randint(1, 3)};", f"{name}[{k}]-={name}[{j}];", f"{name}[{k}]⊕={rng.randint(1, 3)};"])
        alike = [p[0] for p in self.places if p[1:] == (kind, width) and p[0] != name]
        what = rng.choice(alike) if alike and rng.random() < 0.4 else str(rng.choice([1, 1, 1, 2, 3, rng.randrange(1, 2 ** (width - 1) + 1)]))
        if kind == "int" and what.isdigit():
            what = str(min(int(what), 2 ** (width - 1) - 1) or 1)
        return f"{name}{rng.choice(['+=', '+=', '-=', '-=', '⊕='])}{what};"

    def step(self):
        """The coins say which way."""
        rng = self.rng
        if self.coin and rng.random() < 0.6:
            out = f"if c=0{{ {self.change()} }}"
            for v in range(1, min(2 ** self.coin, rng.randint(2, 5))):
                out += f"else if c={v}{{ {self.change()} }}"
            return out + (f"else{{ {self.change()} }}" if rng.random() < 0.5 else "")
        c = rng.choice(self.coins)
        both = rng.random() < 0.7
        inner = f"if {rng.choice(self.coins)} {{ {self.change()} }} else {{ {self.change()} }}" if rng.random() < 0.3 else self.change()
        return f"if {c} {{ {inner} {self.change() if rng.random() < 0.2 else ''} }}" + (f" else {{ {self.change()} }}" if both else "")

    def toss(self):
        rng = self.rng
        if self.coin and rng.random() < 0.3:
            return f"for k in [0..{self.coin}) {{ c[k]:=H(c[k]); }} if c={rng.randrange(2 ** self.coin)} {{ phase({self.angle()}); }} for k in [0..{self.coin}) {{ c[k]:=H(c[k]); }}"
        c = rng.choice(self.coins)
        others = [d for d in self.coins if d != c]
        gate = rng.choice([f"H({c})", f"H({c})", f"rotX({self.angle()},{c})", f"rotY({self.angle()},{c})", f"X({c})"])
        if others and rng.random() < 0.2:
            return f"if {rng.choice(others)} {{ {c}:={gate}; }}"
        return f"{c}:={gate};"

    def phase(self):
        rng = self.rng
        name, kind, width = rng.choice(self.places)
        c = rng.choice(self.coins)
        if kind == "vector":
            return f"if {name}[{rng.randrange(width)}]={rng.randrange(4)} {{ phase({self.angle()}); }}"
        if kind == "mod":
            return f"if {c} {{ phase({self.angle()}); }}"
        value = rng.randrange(2 ** width) - (2 ** (width - 1) if kind == "int" else 0)
        return rng.choice([f"if {name}={value} {{ phase({self.angle()}); }}", f"if {name}≠{value} {{ phase({self.angle()}); }}",
                           f"if {name}<{value} {{ phase({self.angle()}); }} else {{ phase({self.angle()}); }}", f"if {c}&&{name}[{rng.randrange(width)}] {{ phase({self.angle()}); }}"])

    def place(self):
        """A gate on a place."""
        rng = self.rng
        some = [p for p in self.places if p[1] in ("uint", "int")]
        if not some:
            return self.toss()
        name, _, width = rng.choice(some)
        bit = f"{name}[{rng.choice([str(rng.randrange(width)), f'i%{width}'])}]"
        return f"{bit}:={rng.choice([f'H({bit})', f'rotX({self.angle()},{bit})', f'rotY({self.angle()},{bit})'])};"

    def other(self):
        """What wants the rows: a variable for a while, two places that change with each other, a table."""
        rng = self.rng
        name, kind, width = rng.choice(self.places)
        alike = [p[0] for p in self.places if p[1:] == (kind, width) and p[0] != name]
        if alike and rng.random() < 0.4:
            other = rng.choice(alike)
            return f"({name},{other}):=({other},{name});"
        if self.coin and kind == "uint":
            table = ",".join(str(rng.randrange(2 ** width)) for _ in range(2 ** self.coin))
            return f"{name}{rng.choice(['⊕=', '+='])}([{table}]:(!uint[{width}])^{2 ** self.coin})[c];"
        if kind in ("uint", "int"):
            self.made = getattr(self, "made", 0) + 1
            t, times = f"t{self.made}", rng.randint(1, 3)
            return (f"{t}:={name}·{times}; if {t}={rng.randint(0, 2)} {{ phase({self.angle()}); }} {self.coins[0]}:=H({self.coins[0]}); "
                    f"forget({t}={name}·{times});")
        return self.change()


def program(number, size=10):
    return Walk(random.Random(f"walk {number} {size}"), size).text()


def apart(a, b):
    """How far two states are apart, at most, in an amplitude."""
    return max((abs(a.get(key, 0) - b.get(key, 0)) for key in a.keys() | b.keys()), default=0)


def compare(silq, slq2d, number, size=10):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "walk.slq"), os.path.join(work, "walk")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number, size))
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
        reference = None
        for settings in SMALL if size <= 10 else LARGE:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                continue
            state = states(ran.stdout)[0]
            if reference is None:
                reference = state
            elif apart(reference, state) > 1e-10:
                wrong.append(f"{number}, {settings}: another state, {apart(reference, state):.2g} apart")
        if reference is not None and size <= 10:
            said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=900, check=False)
            if said.returncode or apart(states(said.stdout)[0], reference) > 1e-10:
                wrong.append(f"{number}: another state than in the simulator")
    return wrong, False


def main(silq, slq2d, first, count, size="10"):
    bad = refused = same = 0
    for number in range(int(first), int(first) + int(count)):
        wrong, no_program = compare(silq, slq2d, number, int(size))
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
        print(program(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 10))
    else:
        sys.exit(main(*sys.argv[1:]))
