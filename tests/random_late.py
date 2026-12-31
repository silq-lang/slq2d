#!/usr/bin/env python3
"""Random programs whose gates have to wait in states that are far from full.

    python3 tests/random_late.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_late.py show NUMBER [measured]

makes up COUNT programs, numbered from FIRST. Each has a few registers, a vector and qubits, brings some of them into a
superposition and spreads that over the others by sums and conditions, and then mixes gates on single bits and on all bits of a
register, phases, `X` and `H` under conditions, Fourier transforms and their reverses, exchanges of bits, sums, values that are
computed and forgotten, blocks under quantum conditions and gates that take back others. slq2d does such a gate only when something
asks for its qubit: with SLQ_LATE=1 also in a state of a few rows. It has to end in the state that the simulator ends in.

Then the program measures its variables at the end, or some of them before that, in some order, and runs many times: how often each
outcome comes has to be what the state of the simulator says.
"""
import collections
import json
import math
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import apart

HELPERS = """\
def QFT[n:!ℕ](ψ:uint[n])mfree:uint[n]{
	for k in 0..n div 2 { (ψ[k],ψ[n-k-1]) := (ψ[n-k-1],ψ[k]); }
	for k in 0..n {
		ψ[k] := H(ψ[k]);
		for l in k+1..n { if ψ[l]&&ψ[k] { phase(2·π·2^(k-l-1)); } }
	}
	return ψ;
}
def around[n:!ℕ](x:uint[n])mfree:uint[n]{ for k in 0..n div 2 { (x[k],x[n-k-1]) := (x[n-k-1],x[k]); } return x; }
def all[n:!ℕ](x:uint[n])mfree:uint[n]{ for k in 0..n { x[k] := H(x[k]); } return x; }
"""
SETTINGS = [{"SLQ_LATE": "1"},
            {"SLQ_LATE": "1", "SLQ_CHECK": "1"},
            {"SLQ_LATE": "1", "SLQ_CHECK": "1", "SLQ_FULL_ROWS": "0", "SLQ_HOLES": "0"},
            {"SLQ_LATE": "1", "SLQ_CHECK": "1", "SLQ_FULL_ROWS": "2", "SLQ_HOLES": "16", "SLQ_REFLECT_BITS": "2"},
            {"SLQ_LATE": "1", "SLQ_CHECK": "1", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"},
            {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "1", "SLQ_PASS_BITS": "14"},
            {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "4", "SLQ_PASS_BITS": "2"},
            {"SLQ_LATE": "1", "SLQ_ASIDE": "0"},
            {"SLQ_LATE": "0"},
            {}]
RUNS = 1500


class Late:
    def __init__(self, rng):
        self.rng = rng
        self.count = 0
        self.sizes = {"x": rng.randint(2, 4), "y": rng.randint(2, 3), "v": rng.randint(1, 2)}
        if rng.random() < 0.3:
            self.sizes["z"] = 2
        self.qubits = ["a", "b"][:rng.randint(1, 2)]
        self.numbers = [n for n in self.sizes if n != "v"]
        self.signed = {n for n in self.numbers if rng.random() < 0.3}
        self.names = [*self.qubits, *self.sizes]
        self.copies = []

    @staticmethod
    def root(place):
        return place.split("[")[0]

    def places(self, busy=()):
        places = [q for q in self.qubits if q not in busy]
        for name, size in self.sizes.items():
            if name not in busy:
                places += [f"{name}[{k}]" for k in range(size)]
        return places

    def angle(self):
        return self.rng.choice(["π", "π/2", "π/4", "0.7", "-1.1", "π/8"])

    def gate(self, place):
        rng = self.rng
        kind = rng.choice(["H", "H", "H", "H", "S", "T", "X", "Y", "Z", "rotX", "rotY", "rotZ"])
        return f"{place}:={kind}({f'{self.angle()},' if kind[0] == 'r' else ''}{place});"

    def condition(self, places, most=3):
        """One of the qubits, or several."""
        rng = self.rng
        some = rng.sample(places, min(len(places), rng.randint(1, most)))
        return "&&".join(rng.choice(["", "", "¬"]) + p for p in some), {self.root(p) for p in some}

    def statement(self, depth=0, busy=frozenset()):
        rng = self.rng
        free, every = self.places(busy), self.places()
        registers = [n for n in self.numbers if n not in busy]
        kind = rng.choice(["gate"] * 6 + ["phase", "phase", "value", "turn", "flip", "flip", "hadamard", "exchange", "exchange", "around", "fourier", "fourier",
                                          "all", "sum", "sum", "computed", "block", "back", "copy", "layer", "layer", "layer", "chain", "chain"])
        if kind in ("exchange", "around", "fourier", "all", "sum", "layer") and not registers or not free:
            kind = "gate" if free else "phase"
        if kind in ("around", "fourier", "all"):
            registers = [n for n in registers if n not in self.signed]
            if not registers:
                kind = "gate"
        if kind == "phase":
            return f"if {self.condition(every)[0]} {{ phase({self.angle()}); }}"
        if kind == "value":
            name = rng.choice(self.numbers)
            return f"if {name}{rng.choice('=≠')}{rng.randrange(1 << self.sizes[name])} {{ phase({self.angle()}); }}"
        if kind == "turn":
            p, q = rng.sample(every, 2)
            return f"if {p}{rng.choice(['≠', '=', '&&', '||'])}{q} {{ phase({self.angle()}); }} else {{ phase({self.angle()}); }}"
        if kind in ("flip", "hadamard"):
            to = rng.choice(free)
            others = [p for p in every if p != to]
            if kind == "flip" and rng.random() < 0.3:
                return f"{to}⊕={rng.choice(others)};"
            return f"if {self.condition(others)[0]} {{ {to}:={'X' if kind == 'flip' else 'H'}({to}); }}"
        if kind in ("layer", "chain"):
            # Gates on all bits of a register, and factors for its neighbours: some of the one, or both in turn.
            name = rng.choice(registers if kind == "layer" else self.numbers)

            def layer():
                turn = rng.choice([f"rotX({self.angle()}+k,", f"rotY({self.angle()}·k,", "H(", "T("])
                return f"for k in 0..{self.sizes[name]} {{ {name}[k]:={turn}{name}[k]); }}"

            def chain():
                also = f" else {{ phase({self.angle()}); }}" if rng.random() < 0.5 else ""
                return f"for k in 0..{self.sizes[name] - 1} {{ if {name}[k]{rng.choice(['≠', '=', '&&', '||'])}{name}[k+1] {{ phase({self.angle()}); }}{also} }}"
            if kind == "chain" and (name in busy or rng.random() < 0.4):
                return chain()
            return " ".join([layer(), *(f"{chain()} {layer()}" for _ in range(rng.randint(0, 2)))])
        if kind == "exchange":
            name = rng.choice([n for n in self.sizes if n not in busy and self.sizes[n] > 1] or registers)
            i, j = rng.sample(range(self.sizes[name]), 2)
            return f"({name}[{i}],{name}[{j}]) := ({name}[{j}],{name}[{i}]);"
        if kind in ("around", "fourier", "all"):
            name = rng.choice(registers)
            function = {"around": "around", "fourier": "QFT", "all": "all"}[kind]
            if rng.random() < 0.5:
                function = f"reverse({function}[{self.sizes[name]}])"
            return f"{name}:={function}({name});"
        if kind == "sum":
            to = rng.choice(registers)
            of = rng.choice([n for n in self.numbers if n != to])
            what = rng.choice([str(rng.randint(1, 3)), of if self.sizes[of] == self.sizes[to] and (of in self.signed) == (to in self.signed) else "1"])
            change = f"{to}{rng.choice(['+', '-', '⊕'])}={what};"
            if rng.random() < 0.4:
                chosen, asked = self.condition([p for p in every if self.root(p) != to])
                if what != of or of not in asked:
                    return f"if {chosen} {{ {change} }}"
            return change
        self.count += 1
        if kind == "computed":
            of = rng.choice(self.numbers)
            what = rng.choice([f"{of}+1", f"{of}·3", f"{of}<2"])
            name = f"t{self.count}"
            use = f"if {name}{'[0]' if what[-2] in '+·' else ''} {{ phase(0.6); }}"
            middle = self.statement(depth + 1, busy | {of}) if depth < 2 else ""
            return f"{name}:={what}; {use} {middle} forget({name}={what});"
        if kind == "block" and depth < 2:
            chosen, asked = self.condition(every, 2)
            inside = " ".join(self.statement(depth + 1, busy | asked) for _ in range(rng.randint(1, 3)))
            return f"if {chosen} {{ {inside} }}"
        if kind == "back" and depth < 2:
            some = [self.gate(rng.choice(free)) for _ in range(rng.randint(1, 3))]
            asked = {self.root(s.split(":=")[0]) for s in some}
            middle = " ".join(self.statement(depth + 1, busy | asked) for _ in range(rng.randint(1, 2)))
            back = [self.taken_back(s) for s in reversed(some)]
            return " ".join([*some, middle, *back])
        if kind == "copy" and depth == 0 and len(self.copies) < 2:
            of = rng.choice([*self.numbers, *self.qubits])
            self.copies.append(f"m{self.count}")
            return f"m{self.count}:=COPY(dup({of}));"
        return self.gate(rng.choice(free))

    @staticmethod
    def taken_back(statement):
        place, call = statement[:-1].split(":=")
        name, argument = call.split("(", 1)
        if name in ("S", "T"):
            return f"{place}:=rotZ(-({'π/2' if name == 'S' else 'π/4'}),{place}); phase({'-π/4' if name == 'S' else '-π/8'});"
        if name[0] == "r":
            angle = argument.split(",")[0]
            return f"{place}:={name}(-({angle}),{place});"
        return statement

    def program(self):
        """The program that ends in a state, and the one that measures."""
        rng = self.rng
        lines = [f"{q}:={rng.choice('01')}:𝔹;" for q in self.qubits]
        lines += [f"{n}:={rng.randint(0, 1)}:{'int' if n in self.signed else 'uint'}[{self.sizes[n]}];" for n in self.numbers] + [f"v:=vector({self.sizes['v']},0:𝔹);"]
        for place in rng.sample(self.places(), min(len(self.places()), rng.randint(0, 4))):
            lines.append(f"{place}:=H({place});")
        for _ in range(rng.randint(1, 3)):
            lines.append(self.statement(2))
        for _ in range(rng.randint(4, 12)):
            lines.append(self.statement())
        body = "\n".join("\t" + line for line in lines)
        names = [*self.names, *self.copies]
        whole = HELPERS + "def main(){\n" + body.replace("COPY(", "(") + f"\n\treturn ({','.join(names)});\n}}\n"
        # (What is measured, some of it together.)
        left = list(self.names)
        rng.shuffle(left)
        measured = []
        while left:
            k = rng.choice([1, 1, 2, len(left)])
            some, left = left[:k], left[k:]
            measured.append(f"\t{some[0]}:=measure({some[0]});" if len(some) == 1 else f"\t({','.join(some)}):=measure({','.join(some)});")
        measures = HELPERS + "def main(){\n" + body.replace("COPY(", "measure(") + "\n" + "\n".join(measured) + f"\n\treturn ({','.join(names)});\n}}\n"
        return whole, measures


def program(number):
    return Late(random.Random(f"late {number}")).program()


def unlikely(state, outcomes, runs):
    """Whether the outcomes are not what the state says, and how far from it they are, in standard deviations."""
    chances = {key: abs(a) ** 2 for key, a in state.items()}
    total = sum(chances.values())
    never = [key for key in outcomes if chances.get(key, 0) < 1e-9 * total]
    if never:
        return f"an outcome that cannot be: {never[0]}"
    square, kinds, rest, found = 0, 0, 0.0, 0
    for key, chance in chances.items():
        expected = chance / total * runs
        if expected < 5:
            rest += expected
            found += outcomes.get(key, 0)
            continue
        square += (outcomes.get(key, 0) - expected) ** 2 / expected
        kinds += 1
    if rest >= 5:
        square += (found - rest) ** 2 / rest
        kinds += 1
    if kinds < 2:
        return None
    far = (square - (kinds - 1)) / math.sqrt(2 * (kinds - 1))
    return f"outcomes that are {far:.1f} deviations from what they should be" if far > 7 else None


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    whole, measures = program(number)
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "late.slq"), os.path.join(work, "late")
        with open(source, "w", encoding="utf-8") as file:
            file.write(whole)
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False)
        if said.returncode:
            return [f"{number}: {said.stderr[:600]}"], True
        reference = states(said.stdout)[0]
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], False
        for settings in SETTINGS:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                continue
            how_far = apart(reference, states(ran.stdout)[0])
            if how_far > 1e-10:
                wrong.append(f"{number}, {settings}: another state, {how_far:.2g} apart")
        if wrong:
            return wrong, False
        with open(source, "w", encoding="utf-8") as file:
            file.write(measures)
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--repeat={RUNS}", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}, measured: {built.stdout[:600]}"], False
        for settings in (SETTINGS[0], SETTINGS[2]):
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"{number}, measured, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                continue
            outcomes = collections.Counter(next(iter(state)) for state in states(ran.stdout))
            far = unlikely(reference, outcomes, sum(outcomes.values()))
            if far:
                wrong.append(f"{number}, measured, {settings}: {far}")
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
        print(program(int(sys.argv[2]))["measured" in sys.argv[3:]])
    else:
        sys.exit(main(*sys.argv[1:]))
