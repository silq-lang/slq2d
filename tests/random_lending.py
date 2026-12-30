#!/usr/bin/env python3
"""Random functions that only look at what they are given: at variables, at components, and at tuples made of such.

    python3 tests/random_lending.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_lending.py show NUMBER

makes up COUNT programs, numbered from FIRST. Each has a few functions `def f(const p:…,const q:…,x:…)`: tuples, vectors
and numbers that they look at, whole or component by component (`(a,b):=dup(p);`), and one that they change, by gates, sums
and phases, by themselves and by handing on what they were given, or parts of it, or tuples that are made of it and of what
they compute, to the functions before them, also under quantum conditions and backwards. `main` calls them with variables,
with components and with tuples of these, also where the variable that is changed is another component of the same tuple,
and applies gates in between: a basis state that is there twice, or a variable that has gone too early, shows in what they
make of the state. slq2d has to end in the state that the simulator ends in: as it is, when no gate waits and when they do,
and with the places of variables that have ended used again at once (SLQ_REUSE=1).
"""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import SMALL, apart

BIT, TWO, SIGNED = "𝔹", "uint[2]", "int[2]"
# What a variable or a parameter can be: a type is a name, or the types of its components, or (type, how many).
SHAPES = [BIT, TWO, (BIT, TWO), (TWO, BIT), [TWO, 2], [BIT, 2], ((BIT, TWO), BIT), (BIT, (TWO, BIT)), [(BIT, BIT), 2], (BIT, [TWO, 2]), (SIGNED, BIT), [(BIT, TWO), 2]]


def written(shape):
    if isinstance(shape, str):
        return shape
    if isinstance(shape, list):
        return f"({written(shape[0])})^{shape[1]}"
    return "(" + "×".join(map(written, shape)) + ")"


def parts(shape):
    if isinstance(shape, str):
        return []
    return [shape[0]] * shape[1] if isinstance(shape, list) else list(shape)


def bits(shape):
    return (1 if shape == BIT else 2) if isinstance(shape, str) else sum(map(bits, parts(shape)))


def places(name, shape):
    """The variable and its components, and theirs."""
    yield name, shape
    for k, part in enumerate(parts(shape)):
        yield from places(f"{name}[{k}]", part)


class Lending:
    def __init__(self, rng):
        self.rng = rng
        self.made = 0
        self.functions = []  # name, shapes of what it looks at, shape of what it changes
        self.texts = [self.function(k) for k in range(rng.randint(2, 4))]
        self.main = self.start()

    def text(self):
        return "".join(self.texts) + self.main

    def look(self, known, shape, depth=2, plain=False):
        """An expression for a value of a shape, made of the variables in `known` without using them up."""
        rng = self.rng
        there = [place for name, of in known for place, what in places(name, of) if what == shape]
        way = rng.random()
        if there and (way < 0.6 or depth <= 0):
            return rng.choice(there)
        if not isinstance(shape, str):
            made = [self.look(known, part, depth - 1, plain) for part in parts(shape)]
            return "[" + ",".join(made) + "]" if isinstance(shape, list) else "(" + ",".join(made) + ")"
        if depth <= 0 or way > 0.93:
            return f"({rng.randrange(2)}:{shape})"
        inner = lambda what: self.look(known, what, depth - 1, plain)
        if shape == BIT:
            return rng.choice([lambda: f"(¬{inner(BIT)})", lambda: f"({inner(TWO)}={rng.randrange(4)})", lambda: f"({inner(BIT)}⊕{inner(BIT)})", lambda: f"({inner(BIT)}∧{inner(BIT)})",
                               lambda: f"({inner(TWO)}[{rng.randrange(2)}])" if there or depth > 1 else f"(¬{inner(BIT)})"])()
        if shape == TWO:
            return rng.choice([lambda: f"({inner(TWO)}+{rng.randint(1, 3)})", lambda: f"({inner(TWO)}+{inner(TWO)})", lambda: f"({inner(BIT)} as uint[2])", lambda: f"(~{inner(TWO)})"])()
        return f"(({inner(TWO)} as 𝔹^2) as int[2])"

    def gates(self, name, shape):
        """Gates and sums on some place of a variable."""
        rng = self.rng
        place, what = rng.choice([(p, w) for p, w in places(name, shape) if isinstance(w, str)])
        bit = place if what == BIT else f"{place}[{rng.randrange(2)}]"
        return rng.choice([f"{bit}:=H({bit});", f"{bit}:=H({bit});", f"{bit}:=rotY(0.7,{bit});", f"{bit}:=X({bit});", f"if {bit} {{ phase(0.4); }}"] + ([f"{place}+={rng.randint(1, 3)};"] if what != BIT else []))

    def change(self, known, name, shape):
        """A statement that changes a place of one variable by what the others are."""
        rng = self.rng
        place, what = rng.choice([(p, w) for p, w in places(name, shape) if isinstance(w, str)])
        if what == BIT:
            return rng.choice([f"{place}⊕={self.look(known, BIT)};", f"if {self.look(known, BIT)} {{ {self.gates(name, shape)} }}"])
        return rng.choice([f"{place}+={self.look(known, what, 1)};", f"if {self.look(known, BIT)} {{ {self.gates(name, shape)} }}"])

    def call(self, known, targets):
        """A call of a function that is there, for a variable in `targets`, or a component of one, that it changes."""
        rng = self.rng
        fits = [(f, looks, place, name) for f, looks, changes in self.functions for name, shape in targets for place, what in places(name, shape) if what == changes]
        if not fits:
            return None
        f, looks, place, name = rng.choice(fits)
        others = [(n, s) for n, s in known if n != name]
        if place != name and rng.random() < 0.5:
            # (Other components of the variable that one component of is changed.)
            shape = dict(targets)[name]
            top = place[len(name):].split("]")[0] + "]"
            others += [(f"{name}[{k}]", part) for k, part in enumerate(parts(shape)) if f"[{k}]" != top]
        if not others:
            return None
        given = ",".join([self.look(others, shape) for shape in looks] + [place])
        return f"{place}:={f}({given});" if rng.random() < 0.7 else f"{place}:=reverse({f})({given});"

    def step(self, known, targets, depth=1):
        rng = self.rng
        way = rng.random()
        name, shape = rng.choice(targets)
        others = [(n, s) for n, s in known if n != name]
        if way < 0.25 or not others:
            return self.gates(name, shape)
        if way < 0.45:
            return self.change(others, name, shape)
        if way < 0.6 and depth:
            # (A condition is only looked at in its blocks: what decides it is not changed there.)
            decides = rng.choice(others)
            condition = self.look([decides], BIT, 1) if any(what == BIT or what == TWO for _, what in places(*decides)) else None
            within = [(n, s) for n, s in targets if n != decides[0]]
            if condition and within:
                blocks = [" ".join(self.step(known, within, 0) for _ in range(rng.randint(1, 2))) for _ in range(rng.randint(1, 2))]
                return f"if {condition} {{ {blocks[0]} }}" + (f" else {{ {blocks[1]} }}" if len(blocks) > 1 else "")
        return self.call(known, targets) or self.gates(name, shape)

    def function(self, number):
        rng = self.rng
        name = f"f{number}"
        looks = [rng.choice(SHAPES) for _ in range(rng.randint(1, 2))]
        changes = rng.choice(SHAPES[:7])
        known = [("pq"[k], shape) for k, shape in enumerate(looks)]
        lines = []
        for given, shape in list(known):
            way = rng.random()
            if way < 0.4 and parts(shape):
                names = [f"{given}{k}" for k in range(len(parts(shape)))]
                lines.append(f"({','.join(names)}):=dup({given});")
                known += list(zip(names, parts(shape)))
            elif way < 0.55:
                extra = rng.choice([BIT, TWO, (BIT, TWO)])
                self.made += 1
                lines.append(f"t{self.made}:={self.look(known, extra)};")
                known.append((f"t{self.made}", extra))
        lines += [self.step([*known, ("x", changes)], [("x", changes)]) for _ in range(rng.randint(2, 4))]
        self.functions.append((name, looks, changes))
        given = ",".join(f"const {'pq'[k]}:{written(shape)}" for k, shape in enumerate(looks))
        body = "\n\t".join(lines)
        return f"def {name}({given},x:{written(changes)})mfree:{written(changes)}{{\n\t{body}\n\treturn x;\n}}\n"

    def start(self):
        rng = self.rng
        lines, known, size = [], [], 0
        wanted = [shape for _, looks, changes in self.functions[-2:] for shape in [*looks, changes]]
        while len(known) < 4 and size < 9:
            shape = rng.choice(wanted) if rng.random() < 0.6 else rng.choice(SHAPES)
            if size + bits(shape) > 11:
                break
            name = f"v{len(known)}"
            lines.append(f"{name}:={self.value(shape)};")
            known.append((name, shape))
            size += bits(shape)
        for name, shape in known:
            for place, what in places(name, shape):
                if isinstance(what, str) and rng.random() < 0.6:
                    bit = place if what == BIT else f"{place}[{rng.randrange(2)}]"
                    lines.append(f"{bit}:={rng.choice(['H', 'H', 'rotY'])}({bit});".replace("rotY(", "rotY(0.9,"))
        for _ in range(rng.randint(3, 6)):
            way = rng.random()
            lines.append((self.call(known, known) if way < 0.6 else None) or self.step(known, known))
        body = "\n\t".join(lines)
        return f"def main(){{\n\t{body}\n\treturn ({','.join(name for name, _ in known)},);\n}}\n"

    def value(self, shape):
        if isinstance(shape, str):
            return f"({self.rng.randrange(2 if shape != TWO else 4)}:{shape})" if shape != SIGNED else f"({self.rng.randrange(-2, 2)}:{shape})"
        made = ",".join(map(self.value, parts(shape)))
        return f"[{made}]" if isinstance(shape, list) else f"({made})"


def program(number):
    return Lending(random.Random(f"lending {number}")).text()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source = os.path.join(work, "lending.slq")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        reference = states(said.stdout)[0] if not said.returncode else None
        binary = os.path.join(work, "lending")
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
        for settings in [*SMALL, {"SLQ_REUSE": "1", "SLQ_NARROW_WORDS": "0", "SLQ_CHECK": "1"}]:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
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
