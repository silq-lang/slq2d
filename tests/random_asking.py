#!/usr/bin/env python3
"""Random Silq programs with values whose types ask something.

    python3 tests/random_asking.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_asking.py show NUMBER

A variable of the type `if x then !ℕ else 𝔹^2` is a number or two qubits, as
the classical condition says. The functions here make some of these, for
conditions on bits and numbers, change them where they have asked the same
condition, in blocks, in loops, after a block that returns, under a quantum
condition, copy and move them, put them into tuples and hand them to other
functions, and give back what is in them at the end. Each is called with
constants, for which slq2d knows the types, and with values that are measured
first, for which it does not. The result has to be the simulator's.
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

CONDITIONS = ["x", "x", "x", "¬x", "n=0", "n<2", "x&&z", "x||z"]


class Kind:
    """A type: how to make a value, statements that change one (without and with qubits), what is read of it, and its parts at the end."""
    def __init__(self, text, make, classical=(), quantum=(), number="1", qubits=(), numbers=(), opened=""):
        self.text, self.make, self.classical, self.quantum = text, make, classical, quantum
        self.number, self.qubits, self.numbers, self.opened = number, qubits, numbers, opened


KINDS = [
    Kind("!ℕ", "{k}", ["{y}+={k};", "{y}={y}·2;", "{y}={y}+{k};", "{y}+={y};"], (), "{y}", (), ["{y}"]),
    Kind("!𝔹", "({k}%2=0)", ["{y}=!{y};", "{y}={y}&&z;"], (), "(if {y} then 1 else 2)", (), ["(if {y} then 1 else 0)"]),
    Kind("!ℕ^2", "({k},{l})", ["{y}[0]+={k};", "{y}[{b}]={y}[{c}];", "{y}=({y}[1],{y}[0]);", "{y}[{b}]={y}[0]+{k};", "({y}[0],{y}[1])=({y}[1],{y}[0]);"], (), "({y}[0]+{y}[{b}])", (), ["{y}[0]", "{y}[1]"]),
    Kind("!ℕ[]", "[{k},{l}]", ["{y}~=[{k}];", "{y}[0]+={k};", "{y}[{b}]={y}[0]+{k};"], (), "({y}.length+{y}[0])", (), ["{y}.length", "{y}[1]"]),
    Kind("𝟙", "()"),
    Kind("𝔹", "{q}", (), ["{y}:=H({y});", "{y}:=X({y});", "if {y} {{ q:=X(q); }}", "if q {{ {y}:=X({y}); }}", "if {y} {{ phase(0.4); }}", "{y}⊕=q;", "{y}:=rotY(0.7,{y});"], "1", ["{y}"]),
    Kind("𝔹^2", "({q},0:𝔹)", (), ["{y}[{b}]:=H({y}[{b}]);", "({y}[0],{y}[1]):=({y}[1],{y}[0]);", "if {y}[0] {{ {y}[1]:=X({y}[1]); }}", "if q {{ {y}[{b}]:=X({y}[{b}]); }}", "{y}[{b}]⊕=q;", "if {y}[{b}] {{ phase(0.6); }}"],
         "{y}.length", ["b0", "b1"], opened="(b0,b1):={y}; "),
    Kind("!ℕ×𝔹", "({k},{q})", ["{y}[0]+={k};", "{y}[0]=3;"], ["{y}[1]:=H({y}[1]);", "if {y}[1] {{ q:=X(q); }}"], "{y}[0]", ["b"], ["m"], opened="(m,b):={y}; "),
    Kind("uint[2]", "(({k}%4) as uint[2])", (), ["{y}[{b}]:=H({y}[{b}]);", "if {y}=1 {{ q:=X(q); }}", "{y}[{b}]⊕=q;"], "2", ["b0", "b1"], opened="(b0,b1):={y} as 𝔹^2; "),
]


class Asking:
    def __init__(self, rng):
        self.rng = rng
        self.condition = rng.choice(CONDITIONS)
        self.kinds = rng.sample(KINDS, 2)
        self.type = f"if {self.condition} then {self.kinds[0].text} else {self.kinds[1].text}"
        self.made = 0

    def fill(self, text, y="y"):
        rng = self.rng
        return text.format(y=y, k=rng.randint(1, 5), l=rng.randint(0, 6), b=rng.randint(0, 1), c=rng.randint(0, 1), q=rng.choice(["(0:𝔹)", "(1:𝔹)", "H(0:𝔹)", "dup(q)"]))

    def some(self, kind, y, quantum, count=None):
        """Statements about a `y` of this kind."""
        ways = list(kind.quantum) + ([] if quantum else list(kind.classical) + [f"s+={kind.number};"])
        if not ways:
            return "s+=0;" if not quantum else "phase(0.1);"
        return " ".join(self.fill(self.rng.choice(ways), y) for _ in range(count or self.rng.randint(1, 2)))

    def asked(self, y, quantum=False):
        """The condition is asked, and something is done to `y` in the blocks."""
        rng = self.rng
        first, second = (self.some(kind, y, quantum) for kind in self.kinds)
        way = rng.random()
        if way < 0.55:
            return f"if {self.condition} {{ {first} }} else {{ {second} }}"
        if way < 0.7:
            return f"if {self.condition} {{ {first} }}"
        if way < 0.85:
            return f"if ¬({self.condition}) {{ {second} }}"
        return f"if ¬({self.condition}) {{ {second} }} else {{ {first} }}"

    def value(self, lets=True):
        """A value of the type, from both sides of the condition."""
        rng = self.rng
        first, second = (self.fill(kind.make) for kind in self.kinds)
        if rng.random() < 0.5:
            return f"if {self.condition} then ({first}:{self.type}) else ({second}:{self.type})"
        return None, first, second

    def statement(self, y):
        rng = self.rng
        kind = rng.random()
        if kind < 0.45:
            return self.asked(y)
        if kind < 0.55:
            return f"for i in 0..{rng.randint(1, 3)} {{ {self.asked(y)} }}"
        if kind < 0.65 and any(k.quantum for k in self.kinds) and not any(k.classical for k in self.kinds):
            inner = self.asked(y, True).replace("q:=X(q)", "phase(0.2)").replace("⊕=q", "⊕=1").replace("if q {", "if true {")
            return f"if q {{ {inner} }}"
        if kind < 0.72:
            return f"if z {{ {self.asked(y)} }}"
        if kind < 0.8:
            return f"{y}:=change[x,z,n]({y});"
        if kind < 0.9:
            self.made += 1
            return f"t{self.made}:=({y},{rng.randint(0, 9)}); ({y},k{self.made}):=t{self.made}; s+=k{self.made};"
        if kind < 0.95 and not any(k.qubits for k in self.kinds):
            self.made += 1
            return f"w{self.made}:=dup({y}); if {self.condition} {{ s+={self.fill(self.kinds[0].number, f'w{self.made}')}; }}"
        self.made += 1
        return f"u{self.made}:={y}; {self.asked(f'u{self.made}')} {y}:=u{self.made};"

    def end(self, kind, y):
        qubits = ",".join(["q"] + [self.fill(x, y) for x in kind.qubits])
        numbers = ",".join(["s"] + [self.fill(x, y) for x in kind.numbers])
        return f"{self.fill(kind.opened, y)}return ([{qubits}]:𝔹[],[{numbers}]:!ℕ[]);"

    def program(self):
        rng = self.rng
        ask = f"x:!𝔹,z:!𝔹,n:!ℕ"
        made = self.value()
        if isinstance(made, tuple):
            _, first, second = made
            lines = [f"if {self.condition} {{ y:={first}:{self.type}; }} else {{ y:={second}:{self.type}; }}"]
        else:
            lines = [f"y:={made};"]
        lines = ["q:=H(0:𝔹);", "s:=0;"] + lines
        lines += [self.statement("y") for _ in range(rng.randint(1, 4))]
        first, second = self.kinds
        if rng.random() < 0.5:
            lines += [f"if {self.condition} {{ {self.some(first, 'y', False, 1)} {self.end(first, 'y')} }}", self.some(second, "y", False, 1), self.end(second, "y")]
        else:
            lines += [f"if ¬({self.condition}) {{ {self.end(second, 'y')} }}", self.some(first, "y", False), self.end(first, "y")]
        body = "\n\t".join(lines)
        change = f"q:=0:𝔹; s:=0; {self.asked('y')} {self.asked('y')} forget(q=0);".replace("q:=X(q)", "phase(0.2)").replace("⊕=q", "⊕=1").replace("if q {", "if 1=1 {")
        helper = f"def change[{ask}](y:{self.type}):{self.type}{{ {change} return y; }}\n"
        known = [f"f({rng.choice(['true', 'false'])},{rng.choice(['true', 'false'])},{rng.randint(0, 3)})" for _ in range(2)]
        bit = lambda: rng.choice(["measure(0:𝔹)", "measure(1:𝔹)"])
        unknown = [f"f({bit()},{bit()},2·({bit()} as !ℕ)+({bit()} as !ℕ))" for _ in range(2)]
        calls = known + unknown
        return helper + f"def f({ask}){{\n\t{body}\n}}\ndef main(){{ " + " ".join(f"r{i}:={c};" for i, c in enumerate(calls)) + " return (" + ",".join(f"r{i}" for i in range(len(calls))) + "); }\n"


def program(number):
    return Asking(random.Random(f"asking {number}")).program()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "asking.slq"), os.path.join(work, "asking")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        if said.returncode and said.stderr.count("note: called from here") == 0:
            return [f"{number}: {said.stderr[:600]}"], True
        reference = states(said.stdout)[0] if not said.returncode else None
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], False
        for settings in [*SMALL[:3], SMALL[5], {"SLQ_CHECK": "1"}]:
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
