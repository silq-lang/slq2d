#!/usr/bin/env python3
"""Random programs with functions of gates and phases, compared with the interpreter.

    python3 tests/random_phases.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_phases.py show NUMBER

makes up COUNT programs, numbered from FIRST. Each has a few functions that give back the qubits that they are given, with
gates on them, also under conditions, and phases, as `S`, `T` and `CNOT` of Silq's library, or that only look at what they are given,
as a controlled phase is often written: with numbers and angles as further parameters, `else`, blocks in blocks, conditions on
several qubits or on a number, and calls of each other. A few others do a little more than that: they have a variable of their own,
or give back something else than what they were given. The program calls them for variables and for components of numbers,
vectors, arrays and tuples, in loops, under quantum conditions, in functions, in `with` blocks and backwards, and in between some of
these change places. slq2d says what such a function does where the qubits are (see `gatesInPlace`): the state has to be the one that
the simulator ends in, also with gates that wait.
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


class Phases:
    def __init__(self, rng):
        self.rng, self.functions, self.fresh = rng, [], 0

    def angle(self, numbers):
        found = ["0.3", "π/4", "-π/2", "1.1", "π"]
        for name in numbers:
            found += [f"2·π/2^{name}", f"{name}·π/8", f"π·{name}/4"] if name.startswith("k") else [name, f"{name}/2", f"-{name}"]
        return self.rng.choice(found if not numbers else found + found[5:] * 2)

    def condition(self, bits, words, level=1):
        rng = self.rng
        found = [f"{b}" for b in bits] * 2 + [f"¬{b}" for b in bits] + [f"{w}={rng.randrange(8)}" for w in words] + [f"{w}[{rng.randrange(3)}]" for w in words] * 2
        if level and len(bits) + len(words) > 1:
            a, b = (self.condition(bits, words, level - 1) for _ in range(2))
            found += [f"{a} && {b}", f"{a} || {b}"] * 2
        if len(bits) > 1:
            found += [f"{bits[0]}={bits[1]}", f"{bits[0]}≠{bits[1]}"]
        return rng.choice(found)

    def phases(self, bits, words, numbers, level=2):
        rng = self.rng
        one = f"phase({self.angle(numbers)});"
        if not level or rng.random() < 0.15:
            return one
        inner = lambda: self.phases(bits, words, numbers, level - 1) if rng.random() < 0.3 else f"phase({self.angle(numbers)});"
        text = f"if {self.condition(bits, words)} {{ {inner()} }}"
        if rng.random() < 0.3:
            text += f" else {{ {inner()} }}"
        return text + (" " + self.phases(bits, words, numbers, level - 1) if rng.random() < 0.3 else "")

    def function(self):
        rng = self.rng
        name = f"f{len(self.functions)}"
        kind = rng.choice(["gives", "gives", "looks", "looks", "gates", "gates", "gates", "other"])
        if kind == "gates":
            return self.gates(name)
        numbers = rng.choice([[], [], ["k"], ["θ"], ["k", "θ"]])
        given = [f"{n}:!ℕ" if n == "k" else f"{n}:!ℝ" for n in numbers]
        if kind == "looks":
            bits, words = rng.choice([(["p", "q"], []), (["p", "q"], []), (["p"], ["r"]), ([], ["r"]), (["p", "q", "s"], [])])
            parameters = given + [f"const {b}:𝔹" for b in bits] + [f"const {w}:uint[3]" for w in words]
            if rng.random() < 0.3:
                parameters = parameters[::-1]
            end = rng.choice(["", " return ();"])
            text = f"def {name}({','.join(parameters)}){{ {self.phases(bits, words, numbers)}{end} }}"
            names = [p.split(":")[0].replace("const ", "") for p in parameters]
        else:
            parameters = [*given, "p:𝔹"] if rng.random() < 0.7 else ["p:𝔹", *given]
            names = [p.split(":")[0] for p in parameters]
            body = self.phases(["p"], [], numbers)
            end = "return p;"
            if kind == "other":
                body = rng.choice([body + " p:=X(p);", body + " p:=H(p);", "t:=dup(p); " + body.replace("if p ", "if t ") + " forget(t=p);", "p:=Z(p); " + body])
                if rng.random() < 0.3:
                    body, end = body + " t:=p;", "return t;"
            text = f"def {name}({','.join(parameters)}){{ {body} {end} }}"
        self.functions.append((name, "looks" if kind == "looks" else "gives", names, ["p"]))
        return text

    def gates(self, name):
        """A function of gates on one qubit or two, which can look at a third one."""
        rng = self.rng
        numbers = rng.choice([[], [], ["k"], ["θ"]])
        changed, seen = rng.choice([(["p"], []), (["p"], ["s"]), (["p"], ["s"]), (["p", "q"], []), (["p", "q"], []), (["p", "q"], ["s"])])
        parameters = [(n, f"{n}:!ℕ" if n == "k" else f"{n}:!ℝ") for n in numbers] + [(b, f"const {b}:𝔹") for b in seen] + [(b, f"{b}:𝔹") for b in changed]
        if rng.random() < 0.3:
            rng.shuffle(parameters)

        def gate(b):
            angle = self.angle(numbers)
            return rng.choice([f"{b}:=H({b});", f"{b}:=H({b});", f"{b}:=X({b});", f"{b}:=Y({b});", f"{b}:=T({b});", f"{b}:=rotY({angle},{b});", f"{b}:=rotZ({angle},{b});", f"{b}:=rotX({angle},{b});"])

        def one():
            b = rng.choice(changed)
            others = [c for c in changed + seen if c != b]
            what = rng.choice(["gate"] * 3 + ["phase", "call", "call"] + (["flip", "under", "under"] if others else []))
            if what == "flip":
                return f"{b}⊕={rng.choice(['', '¬'])}{rng.choice(others)};"
            if what == "under":
                return f"if {self.condition(others, [])} {{ {gate(b)} }}" + (f" else {{ {gate(b)} }}" if rng.random() < 0.3 else "")
            if what == "phase":
                return self.phases(changed + seen, [], numbers, 1)
            known = [f for f in self.functions if f[1] == "gives" and len(f[3]) <= len(changed) and all(n in ("k", "θ", *f[3]) or others for n in f[2]) and "r" not in f[2]]
            if what == "gate" or not known:
                return gate(b)
            called, _, names, gives = rng.choice(known)
            of = [b] if len(gives) == 1 else rng.sample(changed, 2)
            rest = [c for c in changed + seen if c not in of]
            if any(n not in ("k", "θ", *gives) for n in names) and not rest:
                return gate(b)
            given = [rng.choice(["1", "2"] + [n for n in numbers if n == "k"]) if n == "k" else rng.choice(["0.4", "π/5"] + [n for n in numbers if n == "θ"]) if n == "θ" else of[gives.index(n)] if n in gives else rng.choice(rest)
                     for n in names]
            left = of[0] if len(of) == 1 else f"({','.join(of)})"
            return f"{left}:={called}({','.join(given)});"

        body = " ".join(one() for _ in range(rng.randint(1, 4)))
        gives = changed
        if len(changed) == 1:
            end = rng.choice(["return p;", "return p;", "return p;", "return H(p);"])
        else:
            gives = rng.choice([changed, changed, changed, changed[::-1]])
            end = f"return ({','.join(gives)});"
        self.functions.append((name, "gives", [n for n, _ in parameters], changed))
        return f"def {name}({','.join(p for _, p in parameters)}){{ {body} {end} }}"

    def place(self, counter=None):
        rng = self.rng
        i = counter if counter and rng.random() < 0.8 else rng.randrange(2 if counter is None else 2)
        return rng.choice(["a", "b", f"x[{i}]", f"x[{i}]", f"y[{i}]", f"v[{i}]", f"v[{i}]", f"w[{i}]", "t[0]", "t[1]"])

    def arguments(self, names, of, counter):
        rng, given = self.rng, []
        for name in names:
            if name == "k":
                given.append(rng.choice(["0", "1", "2", "3"] + [counter, f"{counter}+1"] * 2 if counter else ["0", "1", "2", "3"]))
            elif name == "θ":
                given.append(rng.choice(["0.7", "π/3", "2", "1/3", "n·0.1"] + ([f"{counter}/4"] if counter else [])))
            elif name == "r":
                given.append("x")
            else:
                given.append(of.pop())
        return ",".join(given)

    def statement(self, level, counter=None, taken=()):
        rng = self.rng
        inner = lambda more=(): " ".join(self.statement(level - 1, counter, (*taken, *more)) for _ in range(rng.randint(1, 2)))
        free = lambda: next((p for p in (self.place(counter) for _ in range(40)) if p not in taken), None)
        kind = rng.choice(["call"] * 7 + ["library"] * 2 + ["gate"] * 2 + ["exchange"] * 2 + (["loop"] * 2 + ["block"] * 2 + ["with", "inside", "many"] if level else []))
        if kind == "loop" and not counter:
            return f"for i in 0..{rng.choice([2, 3])} {{ {' '.join(self.statement(level - 1, 'i', taken) for _ in range(rng.randint(1, 3)))} }}".replace("0..3 {", "0..2 {")
        if kind == "many":
            return f"repeat {rng.randint(2, 3)} {{ {inner()} }}"
        place = free()
        if place is None:
            return "phase(0.1);"
        if kind == "block":
            more = [place] + ([other] if rng.random() < 0.3 and (other := free()) and other != place else [])
            return f"if {self.condition(more, [])} {{ {inner(more)} }}" + (f" else {{ {inner(more)} }}" if rng.random() < 0.2 else "")
        if kind == "with":
            return f"with {{ {place}:=H({place}); }} do {{ {inner((place,))} }}"
        if kind == "library":
            return f"{place}:={rng.choice('STSTZ')}({place});"
        if kind == "gate":
            return f"{place}:={rng.choice(['H', 'H', 'X', 'Y'])}({place});"
        if kind == "exchange":
            other = next((p for p in (self.place(counter) for _ in range(40)) if p not in taken and p != place and (p[0] == place[0] or rng.random() < 0.2)), None)
            return f"({place},{other}):=({other},{place});" if other else f"{place}:=H({place});"
        name, what, names, gives = rng.choice(self.functions)
        if what == "gives" and (len(gives) > 1 or "s" in names):
            of = [place]
            for _ in range(60):
                other = self.place(counter)
                if len(of) < 3 and other not in of and (other not in taken or len(of) >= len(gives)) and (len(of) >= len(gives) or "i" not in "".join(of) + other or other[0] != place[0]):
                    of.append(other)
            if len(of) < 3:
                return "phase(0.1);"
            changed = dict(zip(gives, of))
            given = [changed[n] if n in changed else of[2] if n == "s" else self.arguments([n], [], counter) for n in names]
            left = of[0] if len(gives) == 1 else f"({of[0]},{of[1]})"
            return f"{left}:={name}({','.join(given)});"
        if what == "gives":
            call = f"{name}({self.arguments(names, [place], counter)})"
            if kind == "inside" and "[" not in place:
                self.fresh += 1
                body = f"{place}:={name}({self.arguments(names, [place], None)});"
                return f"def g{self.fresh}({place}:𝔹){{ {place}:=H({place}); {body} return {place}; }} {place}:=g{self.fresh}({place});"
            if rng.random() < 0.15 and len(names) == 1:
                call = f"reverse({name})({place})"
            return f"{place}:={call};"
        of = []
        for _ in range(3):
            other = next((p for p in (self.place(counter) for _ in range(40)) if p not in of), "a")
            of.append(other)
        return f"{name}({self.arguments(names, of, counter)});"

    def program(self):
        rng = self.rng
        text = [self.function() for _ in range(rng.randint(3, 5))]
        lines = ["n:=2;", "a:=H(0:𝔹); b:=1:𝔹; x:=0:uint[3]; y:=0:int[2]; v:=vector(2,0:𝔹); w:=[0:𝔹,1:𝔹]; t:=(0:𝔹,1:𝔹);"]
        for place in rng.sample(["b", "x[0]", "x[1]", "x[2]", "y[0]", "y[1]", "v[0]", "v[1]", "w[0]", "w[1]", "t[0]", "t[1]"], rng.randint(4, 7)):
            lines.append(f"{place}:=H({place});")
        lines += [self.statement(2) for _ in range(rng.randint(5, 9))]
        for place in rng.sample(["a", "x[0]", "y[1]", "v[0]", "w[1]", "t[0]"], 2):
            lines.append(f"{place}:=H({place});")
        return "\n".join(text) + "\ndef main(){\n\t" + "\n\t".join(lines) + "\n\treturn (a,b,x,y,v,w,t);\n}\n"


def program(number):
    return Phases(random.Random(f"phases {number}")).program()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "phases.slq"), os.path.join(work, "phases")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        if said.returncode:
            return [f"{number}: {said.stderr[:600]}"], True
        reference = states(said.stdout)[0]
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], False
        for settings in [*SMALL, {"SLQ_ASIDE": "0"}, {"SLQ_LATE": "1"}]:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False,
                                 env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
            elif (how_far := apart(reference, states(ran.stdout)[0])) > 1e-10:
                wrong.append(f"{number}, {settings}: another state, {how_far:.2g} apart")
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
