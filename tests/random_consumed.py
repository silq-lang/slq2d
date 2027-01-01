#!/usr/bin/env python3
"""Random Silq programs whose quantum conditions are used up by their blocks.

    python3 tests/random_consumed.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_consumed.py show NUMBER

Both blocks of `if z { k:=H(z); } else { k:=z; }` take the qubit that decides
which of them runs, give it another name and do something to it, so that
nothing says after them which one it was. The programs have a few qubits, a
pair of them, a vector and an array in superposition; what the blocks take is
a qubit, or all of a pair, a vector or an array that the condition has looked
at a component of, in a statement, in a value, in a function that returns
from one of the blocks, in blocks inside blocks. Gates on everything after
that show a basis state that is there twice, or one that is not what it
should be. The state is compared with the simulator's for the settings that
are in SMALL in random_walks.py.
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

HELPERS = """def turn(x:𝔹){ return H(x); }
def bounce(x:𝔹){ y:=H(0:𝔹); y:=H(y); forget(y=0); return X(x); }
def swapped(x:𝔹,y:𝔹){ return (y,H(x)); }
def early(const x:𝔹,const y:𝔹){ z:=x⊕y; if z { k:=H(z); return k; } if x { phase(0.3); } return turn(z); }
def late(const x:𝔹,const y:𝔹){ z:=x∧y; if x { if z { k:=X(z); k:=rotY(0.6,k); } else { k:=z; } return k; } if y { phase(0.2); } return rotY(0.6,z); }
"""


class Consumed:
    def __init__(self, rng):
        self.rng = rng

    def changed(self, q):
        """A qubit out of `q`, which is used up."""
        return self.rng.choice(["{}", "H({})", "X({})", "turn({})", "bounce({})", f"rotY({self.rng.choice(['0.7', '1.9'])},{{}})"]).format(q)

    def more(self, q, known, free):
        """What else a block does with the qubit `q` that it has made: it looks at those in `known`, and changes those in `free`."""
        rng, parts = self.rng, []
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            o = rng.choice(known + free)
            ways = [f"{q}:=H({q});", f"{q}:=turn({q});", f"if {q} {{ phase(0.4); }}", f"if {o} {{ {q}:=X({q}); }}", f"{q}⊕={o};", f"if {o} {{ phase(0.9); }}"]
            if free:
                o = rng.choice(free)
                ways += [f"{o}:=H({o});", f"{o}:=rotY(1.1,{o});", f"if {q} {{ {o}:=X({o}); }}", f"{o}⊕={q};"]
            parts.append(rng.choice(ways))
        return " ".join(parts)

    def blocks(self, condition, make, q, known, free):
        """Both blocks, each of which makes its own."""
        first, second = (f"{make()} {self.more(q, known, free)}".strip() for _ in range(2))
        return f"if {condition} {{ {first} }} else {{ {second} }}"

    def condition(self, q, known, free):
        """Something that looks at `q`, and what it leaves for the blocks to change."""
        rng = self.rng
        if rng.random() < 0.6 or not free:
            return rng.choice([q, q, q, f"¬{q}", f"{q}=0", f"{q}=1"]), known, free
        o = rng.choice(free)
        return rng.choice([f"{q}∧{o}", f"{q}&&{o}", f"{q}∨{o}", f"{q}||{o}", f"{q}⊕{o}", f"{q}≠{o}"]), known + [o], [x for x in free if x != o]

    def program(self):
        rng = self.rng
        lines = [f"x:={rng.choice(['H(0:𝔹)', 'H(1:𝔹)'])};", "w:=rotY(1,0:𝔹);", "y:=0:𝔹;"]
        if rng.random() < 0.5:
            lines.append("if x { w:=rotY(0.4,w); }")
        qubits, pairs = ["x", "w", "y"], []
        for step in range(rng.randint(1, 3)):
            # (What can be used up under a condition on it is what is known to come from others, which stay as they are.)
            known = rng.sample(qubits, 2)
            free = [q for q in qubits if q not in known]
            a, b = known
            bit = lambda: rng.choice([f"dup({a})", f"dup({b})", f"{a}⊕{b}", f"{a}∧{b}", f"¬{a}", f"{a}∨{b}"])
            name = f"z{step}"
            new = name if rng.random() < 0.3 else f"k{step}"
            kind = rng.choice(["qubit"] * 4 + ["value", "call", "inside", "inside", "twice", "pair", "vector", "array"])
            if kind == "call":
                lines.append(f"{new}:={rng.choice(['early', 'late'])}({a},{b});")
                qubits.append(new)
            elif kind in ("pair", "vector", "array"):
                value = f"({bit()},{bit()})" if kind == "pair" else f"[{bit()},{bit()}]" + (":𝔹[]" if kind == "array" else "")
                lines.append(f"{name}:={value};")
                condition, known, free = self.condition(f"{name}[{rng.randint(0, 1)}]", known, free)
                make = (lambda: f"{new}:={rng.choice([name, f'swapped({name})'])};") if kind == "pair" else lambda: f"{new}:={name};"
                lines.append(self.blocks(condition, make, f"{new}[{rng.randint(0, 1)}]", known, free))
                pairs.append(new)
            else:
                lines.append(f"{name}:={bit()};")
                make = lambda: f"{new}:={self.changed(name)};"
                condition, known, free = self.condition(name, known, free)
                if kind == "value":
                    lines.append(f"{new}:=if {condition} then {self.changed(name)} else {self.changed(name)};")
                elif kind == "twice":
                    lines.append(self.blocks(condition, lambda: f"{make()} {new}:={self.changed(new)};", new, known, free))
                elif kind == "inside":
                    o = rng.choice(known + free)
                    outer, inner = (condition, o) if rng.random() < 0.5 else (o, condition)
                    nested = self.blocks(inner, make, new, known, [q for q in free if q != o])
                    lines.append(f"if {outer} {{ {nested} }} else {{ {make()} {self.more(new, known, [q for q in free if q != o])} }}")
                else:
                    lines.append(self.blocks(condition, make, new, known, free))
                qubits.append(new)
            if rng.random() < 0.5:
                q = rng.choice(qubits)
                lines.append(f"{q}:=H({q});")
        for name in pairs:
            lines += [f"{name}[{i}]:=H({name}[{i}]);" for i in range(2)]
        lines += [f"{q}:=H({q});" for q in qubits if rng.random() < 0.8]
        return HELPERS + "def main(){\n\t" + "\n\t".join(lines) + f"\n\treturn ({','.join(qubits + pairs)});\n}}\n"


def program(number):
    return Consumed(random.Random(f"consumed {number}")).program()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "consumed.slq"), os.path.join(work, "consumed")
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
        for settings in [*SMALL, {"SLQ_CHECK": "1"}]:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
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
