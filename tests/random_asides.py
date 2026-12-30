#!/usr/bin/env python3
"""Random programs that bring much into a superposition long before anything asks for it.

    python3 tests/random_asides.py SILQ SLQ2D FIRST COUNT [large]
    python3 tests/random_asides.py show NUMBER [large]

makes up COUNT programs, numbered from FIRST. Each puts most qubits of a few registers, a vector, an array and variables of
their own into a superposition at first, by one gate or several, and then does this and that to some of them: gates, also on a
qubit that nothing else has touched, phases and `X` under conditions, sums, blocks under quantum conditions with all of this
in them, functions, variables that are computed and uncomputed, qubits in the state |−⟩ that a condition flips, registers that
are in a superposition for a while and that nobody looks at, and measurements that can only have one outcome. slq2d keeps
a qubit beside the rows until something asks for it: it has to end in the state that the simulator ends in, whatever waits
(see SMALL and LARGE in random_walks.py), and also with SLQ_ASIDE=0. `large`: about 13 qubits and not 8, so that the
factors that are kept can be any.
"""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import LARGE, SMALL, apart

HELPERS = """\
def mix(p:𝔹,q:𝔹){ p:=H(p); if p { q:=X(q); } return (p,q); }
def early(const c:𝔹){ r:=H(0:𝔹); s:=H(X(0:𝔹)); if c { phase(0.3); } s:=S(s); return (r,s); }
def late(r:𝔹,s:𝔹,const c:𝔹){ s:=Z(S(s)); if c { phase(-0.3); } r:=H(r); s:=H(s); forget(r=0); forget(s=1); }
def turned[n:!ℕ](x:KIND[n],k:!ℕ){ for i in 0..n { x[i]:=H(x[i]); } x+=k; for i in 0..n { x[i]:=H(x[i]); } return x; }
def flips(const c:𝔹,q:𝔹){ if c { q:=X(q); } return q; }
"""


class Asides:
    def __init__(self, rng, large):
        self.rng = rng
        self.count = 0
        sizes = {"x": rng.randint(2, 3), "y": rng.randint(2, 3), "v": rng.randint(1, 2), "u": rng.randint(1, 2)}
        self.qubits = ["a", "b", "c"][:rng.randint(2, 3)]
        if large:
            sizes = {"x": rng.randint(3, 4), "y": rng.randint(3, 4), "v": 2, "u": rng.randint(1, 2)}
        self.sizes = sizes
        self.kind = rng.choice(["uint", "int"])

    def places(self, busy):
        """The qubits that are not looked at by a block around."""
        places = [q for q in self.qubits if q not in busy]
        for name, size in self.sizes.items():
            if name not in busy:
                places += [f"{name}[{k}]" for k in range(size)]
        return places

    @staticmethod
    def root(place):
        return place.split("[")[0]

    def gate(self, place):
        rng = self.rng
        kind = rng.choice(["H", "H", "H", "X", "Z", "S", "T", "Y", "rotX", "rotY", "rotZ", "phase"])
        if kind == "phase":
            return f"if {place} {{ phase({rng.choice(['π', '0.7', '-1.1', 'π/4'])}); }}"
        if kind.startswith("rot"):
            return f"{place}:={kind}({rng.choice(['0.4', '1.3', 'π/2', '-0.9'])},{place});"
        return f"{place}:={kind}({place});"

    def condition(self, places):
        """One of the qubits, or several."""
        rng = self.rng
        some = rng.sample(places, min(len(places), rng.choice([1, 1, 1, 2, 3])))
        return rng.choice(["&&", "||"]).join(rng.choice(["", "", "¬"]) + p for p in some), {self.root(p) for p in some}

    def statements(self, count, depth, busy):
        return " ".join(self.statement(depth, busy) for _ in range(count))

    def statement(self, depth, busy):
        rng = self.rng
        free = self.places(busy)
        every = self.places(set())
        kind = rng.choice(["gate", "gate", "gate", "flip", "flip", "phase", "sum", "sum", "block", "oracle", "unused", "computed", "function", "loop", "one"])
        if not free:
            kind = "phase"
        if kind == "gate":
            return self.gate(rng.choice(free))
        if kind == "phase":
            return f"if {self.condition(every)[0]} {{ phase({rng.choice(['π', '0.7', '-1.1', 'π/4'])}); }}"
        if kind == "flip":
            to = rng.choice(free)
            others = [p for p in every if p != to]
            if self.root(to) in self.qubits and rng.random() < 0.3:
                return f"{to}⊕={rng.choice(others)};"
            chosen, _ = self.condition(others)
            return f"if {chosen} {{ {to}:=X({to}); }}"
        if kind == "sum":
            registers = [n for n in ("x", "y") if n not in busy]
            if not registers:
                return self.gate(rng.choice(free))
            to = rng.choice(registers)
            changes = [f"{to}+={rng.randint(1, 3)};", f"{to}-=1;", f"{to}⊕={rng.randint(1, 3)};"]
            if self.sizes["x"] == self.sizes["y"]:
                changes += [f"{to}+={'y' if to == 'x' else 'x'};"] * 2
            change = rng.choice(changes)
            others = [p for p in every if self.root(p) != to]
            if rng.random() < 0.5:
                chosen, asked = self.condition(others)
                return change if change.endswith("y;") and "y" in asked or change.endswith("x;") and "x" in asked else f"if {chosen} {{ {change} }}"
            return change
        if kind == "block" and depth < 2:
            chosen, asked = self.condition(every)
            inside = self.statements(rng.randint(1, 3), depth + 1, busy | asked)
            other = f" else {{ {self.statements(rng.randint(1, 2), depth + 1, busy | asked)} }}" if rng.random() < 0.5 else ""
            return f"if {chosen} {{ {inside} }}{other}"
        self.count += 1
        name = f"{'tzrm'[self.count % 4]}{self.count}"
        if kind == "oracle":
            sign = rng.random() < 0.7
            flips = " ".join(f"if {self.condition(every)[0]} {{ {name}:=X({name}); }}" for _ in range(rng.randint(1, 2)))
            return f"{name}:=H({'X(0:𝔹)' if sign else '0:𝔹'}); {flips} {name}:=H({name}); forget({name}={int(sign)});"
        if kind == "unused":
            inside = self.statements(rng.randint(1, 2), depth + 1, busy) if depth < 2 else ""
            return (f"{name}:=0:uint[2]; for i in 0..2 {{ {name}[i]:=H({name}[i]); }} {name}[1]:=T({name}[1]); {inside} "
                    f"{name}[1]:=Z(S(T({name}[1]))); for i in 0..2 {{ {name}[i]:=H({name}[i]); }} forget({name}=0:!uint[2]);")
        if kind == "computed":
            of = rng.choice(["x", "y"])
            what = rng.choice([f"{of}+1", f"{of}·3", f"¬{of}[0]", f"{of}<2"])
            use = f"if {name}{'[0]' if what[1] in '+·' else ''} {{ phase(0.6); }}"
            return f"{name}:={what}; {use} forget({name}={what});"
        if kind == "function":
            bits = [q for q in self.qubits if q not in busy]
            if len(bits) >= 2 and rng.random() < 0.4:
                p, q = rng.sample(bits, 2)
                return f"({p},{q}):=mix({p},{q});"
            if rng.random() < 0.4 and not busy & {"x"}:
                return f"x:=turned(x,{rng.randint(0, 3)});"
            of = rng.choice(every)
            if bits and rng.random() < 0.5:
                q = rng.choice(bits)
                if q != of:
                    return f"{q}:=flips({of},{q});"
            inside = self.gate(rng.choice([p for p in free if self.root(p) != self.root(of)] or [free[0]]))
            if self.root(of) in inside.split(":=")[0]:
                inside = ""
            return f"({name},n{name}):=early({of}); {inside} late({name},n{name},{of});"
        if kind == "loop":
            register = rng.choice([n for n in self.sizes if n not in busy] or [None])
            if register:
                size = self.sizes[register]
                return f"for i in 0..{size} {{ {register}[i]:={rng.choice('HHXS')}({register}[i]); }}"
        if kind == "one" and depth == 0 and not busy:
            return f"{name}:=H(X(0:𝔹)); {self.gate(rng.choice(free))} {name}:=measure(H({name})); assert({name}=1);"
        return self.gate(rng.choice(free))

    def program(self):
        rng = self.rng
        lines = [f"\t{q}:={rng.choice(['0', '0', '1'])}:𝔹;" for q in self.qubits]
        lines += [f"\tx:={rng.randint(0, 1)}:{self.kind}[{self.sizes['x']}];", f"\ty:={rng.randint(0, 1)}:{self.kind}[{self.sizes['y']}];", f"\tv:=vector({self.sizes['v']},0:𝔹);", f"\tu:=[]:𝔹[]; for i in 0..{self.sizes['u']} {{ u~=[0:𝔹]; }}"]
        start = self.places(set())
        rng.shuffle(start)
        for place in start:
            if rng.random() < 0.85:
                lines.append(f"\t{self.first(place)}")
            if rng.random() < 0.15:
                lines.append(f"\t{self.statement(1, set())}")
        for _ in range(rng.randint(4, 9)):
            lines.append(f"\t{self.statement(0, set())}")
        for name in ("x", "y"):
            if rng.random() < 0.5:
                lines.append(f"\tfor i in 0..{self.sizes[name]} {{ {name}[i]:=H({name}[i]); }}")
        lines.append(f"\treturn ({','.join(self.qubits)},x,y,v,u);")
        return HELPERS.replace("KIND", self.kind) + "def main(){\n" + "\n".join(lines) + "\n}\n"

    def first(self, place):
        rng = self.rng
        if rng.random() < 0.15:
            return f"{place}:=rotY({rng.choice(['0.4', '1.9'])},{place});"
        more = rng.choice(["", "", "", f" {place}:=T({place});", f" {place}:=S({place}); {place}:=H({place});"])
        return f"{place}:=H({place});{more}"


def program(number, large=False):
    return Asides(random.Random(f"asides {number} {large}"), large).program()


def compare(silq, slq2d, number, large=False):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "asides.slq"), os.path.join(work, "asides")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number, large))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        if said.returncode:
            return [f"{number}: {said.stderr[:600]}"], True
        reference = states(said.stdout)[0]
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], False
        for settings in [*(LARGE if large else SMALL), {"SLQ_CHECK": "1"}, {"SLQ_ASIDE": "0"}]:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                continue
            how_far = apart(reference, states(ran.stdout)[0])
            if how_far > 1e-10:
                wrong.append(f"{number}, {settings}: another state, {how_far:.2g} apart")
    return wrong, False


def main(silq, slq2d, first, count, size=""):
    bad = refused = same = 0
    for number in range(int(first), int(first) + int(count)):
        wrong, no_program = compare(silq, slq2d, number, size == "large")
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
        print(program(int(sys.argv[2]), sys.argv[3:] == ["large"]))
    else:
        sys.exit(main(*sys.argv[1:]))
