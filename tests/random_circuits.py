#!/usr/bin/env python3
"""Random circuits: gates, phases and conditions on bits, which wait for each other in a full state.

    python3 tests/random_circuits.py SILQ SLQ2D FIRST COUNT [QUBITS]

makes up COUNT batches of twelve circuits, numbered from FIRST, on registers
of all kinds (`uint[n]`, `int[n]`, vectors, arrays, single qubits), with
QUBITS qubits at most (8 if it is not given), and compares all amplitudes:
those of slq2d when no gate waits with those when they do, in passes of few
bits and of many, on one thread and on several, and up to ten qubits also
with those of the simulator. They have to be the same but for rounding.

`batch(number, qubits)` gives the text of a batch, for the tests.
"""
import json
import os
import random
import subprocess
import sys
import tempfile

PER_BATCH = 12
THREADS = {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}
# What is run first is what the others are compared with: every gate at once.
SMALL = [{"SLQ_FULL_ROWS": "0"},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1"},
         {"SLQ_LATE": "1", "SLQ_CHECK": "1"},
         {"SLQ_LATE": "1", "SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1"},
         {"SLQ_EXACT": "0", "SLQ_CHECK": "1"},
         {"SLQ_EXACT": "0", "SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1"},
         {"SLQ_FULL_ROWS": "4", "SLQ_CHECK": "1", **THREADS},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "1"},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "2", "SLQ_DENSE_ROWS": "0"},
         {"SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "3", "SLQ_DENSE_ROWS": "4", "SLQ_MIX": "3"},
         {"SLQ_FULL_ROWS": "4", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "14", "SLQ_PASS_PAST": "4", **THREADS},
         {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1", "SLQ_HOLES": "64"}, {"SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1", "SLQ_HOLES": "16", "SLQ_PASS_BITS": "2", **THREADS}]
LARGE = [{"SLQ_FULL_ROWS": "0"},
         {"SLQ_CHECK": "1", "SLQ_THREADS": "1"},
         {"SLQ_FULL_ROWS": "64", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "64"},
         {"SLQ_FULL_ROWS": "64", "SLQ_DENSE_ROWS": "0", "SLQ_PASS_BITS": "9"},
         {"SLQ_PASS_BITS": "11", "SLQ_THREADS": "2", "SLQ_PARALLEL_ROWS": "64", "SLQ_PASS_PAST": "12"},
         {"SLQ_PASS_BITS": "8", "SLQ_DENSE_ROWS": "256", "SLQ_MIX": "9"}, {"SLQ_CHECK": "1", "SLQ_HOLES": "32", "SLQ_PASS_BITS": "16"}]


class Circuit:
    def __init__(self, rng, qubits):
        self.rng, self.qubits = rng, qubits
        self.registers, self.lines = [], []  # name, kind, length
        total = 0
        for name in "xyzw"[:rng.randint(1, 4)]:
            kind = rng.choice(["uint", "uint", "int", "vector", "array", "bit"])
            length = 1 if kind == "bit" else rng.randint(1, 4) if qubits <= 8 else rng.randint(3, 9)
            if total + length > qubits:
                break
            total += length
            value = rng.randint(0, 2**length - 1)
            self.lines.append(f"{name}:=" + {
                "uint": f"{value}:uint[{length}]", "int": f"{value - 2**(length - 1)}:int[{length}]",
                "vector": f"vector({length},{value & 1}:𝔹)", "bit": f"{value & 1}:𝔹",
                "array": f"[{','.join(str(value >> i & 1) for i in range(length))}]:𝔹[]"}[kind] + ";")
            self.registers.append((name, kind, length))
        self.bits = [name if kind == "bit" else f"{name}[{i}]" for name, kind, length in self.registers for i in range(length)]
        if qubits > 8 or rng.random() < 0.7:
            self.lines += [f"{bit}:=H({bit});" for bit in self.bits if rng.random() < 0.8]
        for _ in range(rng.randint(4, 25) if qubits <= 8 else rng.randint(10, 60)):
            self.lines.append(rng.choice(rng.choice([
                [self.gate, self.gate, self.loop, self.phase], [self.controlled, self.controlled, self.chain],
                [self.two, self.two, self.twos], [self.other], [self.sums]]))())
        # (Last, so that what comes before is what it was without it.)
        if rng.random() < 0.35:
            self.lines.append(self.ancilla())

    def text(self, name):
        body = "\n\t".join(self.lines)
        return f"def {name}(){{\n\t{body}\n\treturn ({','.join(r[0] for r in self.registers)},0);\n}}\n"

    def ancilla(self):
        """A qubit in |−⟩ or |+⟩ that conditions flip, as an oracle has it, with other statements in between; it is undone at the end."""
        rng, minus = self.rng, self.rng.random() < 0.6
        lines = [f"anc:=H({'X(0:𝔹)' if minus else '0:𝔹'});"]
        for _ in range(rng.randint(1, 5)):
            kind = rng.random()
            if kind < 0.5:
                lines.append(f"if {self.condition()} {{ anc:=X(anc); }}")
            elif kind < 0.6:
                lines.append("anc:=X(anc);")
            else:
                lines.append(rng.choice([self.gate, self.phase, self.controlled, self.loop])())
        lines.append(f"anc:=H(anc); forget(anc={1 if minus else 0});")
        return " ".join(lines)

    def angle(self):
        return self.rng.choice(["π", "π/2", "π/4", "0.3", "1.7", "-0.9", "π/8"])

    def gate(self, bit=None):
        bit = bit or self.rng.choice(self.bits)
        gate = self.rng.choice(["H", "H", "H", "H", "rotX", "rotY", "rotZ", "X", "Y", "Z"])
        return f"{bit}:={gate}({self.angle()},{bit});" if gate.startswith("rot") else f"{bit}:={gate}({bit});"

    def pair(self):
        return self.rng.sample(self.bits, 2) if len(self.bits) > 1 else self.bits * 2

    def number(self, avoid=()):
        """A register that is a number, and a value that it can have."""
        some = [r for r in self.registers if r[1] in ("uint", "int") and not any(bit.startswith(r[0] + "[") for bit in avoid)]
        if not some:
            return None
        name, kind, length = self.rng.choice(some)
        return name, self.rng.randint(0, 2**length - 1) - (2**(length - 1) if kind == "int" else 0)

    def condition(self):
        number = self.number()
        if number and self.rng.random() < 0.4:
            return f"{number[0]}{self.rng.choice(['=', '≠', '<', '≥'])}{number[1]}"
        a, b = self.pair()
        return self.rng.choice([f"{a}&&{b}", a, f"{a}≠{b}", f"¬{a}"])

    def phase(self):
        return f"if {self.condition()} {{ phase({self.angle()}); }}"

    def long(self):
        some = [r for r in self.registers if r[2] > 1]
        return self.rng.choice(some) if some else None

    def loop(self):
        register = self.long()
        if not register:
            return self.gate()
        name, _, length = register
        body = [self.rng.choice([f"{name}[i]:={self.rng.choice(['H', 'H', 'X', 'Y'])}({name}[i]);",
                                 f"{name}[i]:=rotX(0.2+i,{name}[i]);", f"{name}[i]:=rotY(0.1+i,{name}[i]);",
                                 f"if {name}[i] {{ phase({self.angle()}·(i+1)); }}",
                                 f"for j in 0..i {{ if {name}[i]&&{name}[j] {{ phase({self.angle()}/(i-j)); }} }}"])
                for _ in range(self.rng.randint(1, 3))]
        return f"for i in {self.rng.choice([f'0..{length}', f'0..{length}', f'({length}..-1..0]'])} {{ {' '.join(body)} }}"

    def other(self):
        number = self.number()
        a, b = self.pair()
        return self.rng.choice(([f"{number[0]}+=1;"] if number else []) + [
            f"phase({self.angle()});", f"if {self.condition()} {{ phase({self.angle()}); }} else {{ phase({self.angle()}); }}"]
            + ([f"if {a} {{ {b}:=H({b}); }}"] if a != b else []))

    def sums(self):
        """Statements that make a number another one: the rows of a full state change places."""
        rng, number = self.rng, self.number()
        if not number:
            return self.gate()
        name = number[0]
        kind, length = next(r[1:] for r in self.registers if r[0] == name)
        alike = [r[0] for r in self.registers if r[1:] == (kind, length) and r[0] != name]
        free = [bit for bit in self.bits if bit.split("[")[0] != name]

        def change():
            what = rng.choice(alike) if alike and rng.random() < 0.6 else rng.randint(1, max(1, 2**(length - (kind == "int")) - 1))
            return f"{name}{rng.choice(['+=', '-=', '⊕='])}{what};"

        def step():
            if free and rng.random() < 0.5:
                bit = rng.choice(free)
                used = [bit] if rng.random() < 0.5 or len(free) < 2 else rng.sample(free, 2)
                condition = "&&".join(used)
                # (No bit that it asks for can be in a register that changes.)
                changes = change()
                return f"if {condition} {{ {changes} }}" + (f" else {{ {change()} }}" if rng.random() < 0.4 else "")
            if rng.random() < 0.25:
                return f"if {name}{rng.choice(['=', '<', '≥'])}{number[1]} {{ phase({self.angle()}); }}"
            return change()
        return " ".join(step() for _ in range(rng.choice([1, 1, 2, 3])))

    def controlled(self):
        target = self.rng.choice(self.bits)
        free = [bit for bit in self.bits if bit != target]
        if not free:
            return self.gate(target)
        literals = [self.rng.choice(["", "", "¬"]) + bit for bit in self.rng.sample(free, min(len(free), self.rng.randint(1, 3)))]
        number = self.number([target])
        condition = "&&".join(literals + ([f"{number[0]}={number[1]}"] if number and self.rng.random() < 0.25 else []))
        return self.rng.choice([f"if {condition} {{ {target}:=X({target}); }}", f"{target}⊕={literals[0]};", f"{target}⊕=({condition});",
                                f"if {condition} {{ {self.gate(target)} }}", f"if {condition} {{ phase({self.angle()}); }}"])

    def chain(self):
        register = self.long()
        if not register:
            return self.controlled()
        name, _, length = register
        up = f"for i in 0..{length} sub 1"
        return self.rng.choice([
            f"{up} {{ if {name}[i] {{ {name}[i+1]:=X({name}[i+1]); }} }}", f"for i in ({length}..-1..1] {{ {name}[i]⊕={name}[i-1]; }}",
            f"{up} {{ if {name}[i] {{ {name}[i+1]:=X({name}[i+1]); }} if {name}[i+1] {{ phase({self.angle()}); }} {name}[i]:=X({name}[i]); }}",
            f"{up} {{ if {name}[i]&&{name}[i+1] {{ phase({self.angle()}); }} if ¬{name}[i+1] {{ {name}[i]:=rotX(0.3,{name}[i]); }} }}"])

    def phases(self):
        return f"phase({self.angle()});" + (f" }} else {{ phase({self.angle()});" if self.rng.random() < 0.45 else "")

    def two(self):
        """A condition on two bits, or on one."""
        a, b = self.rng.choice(self.bits), self.rng.choice(self.bits)
        x, y = self.rng.choice(["", "", "¬"]) + a, self.rng.choice(["", "", "¬"]) + b
        condition = self.rng.choice([f"{x}&&{y}", f"{x}||{y}", f"{a}≠{b}", f"{a}={b}", x, f"{x}⊕{y}", f"¬({x}&&{y})",
                                     f"{x}≠({y}&&{x})", f"{a}=1", f"{a}≠1", f"{x}&{y}", f"{x}|{y}"])
        return f"if {condition} {{ {self.phases()} }}"

    def twos(self):
        register = self.long()
        if not register:
            return self.two()
        name, _, length = register
        how = self.rng.choice(["≠", "=", "&&", "||", "⊕"])
        up = f"for i in 0..{length} sub 1"
        some = [f"{up} {{ if {name}[i]{how}{name}[i+1] {{ {self.phases()} }} }}",
                f"for i in 0..{length} {{ for j in i+1..{length} {{ if {name}[i]{how}{name}[j] {{ phase({self.angle()}/(1+j-i)); }} }} }}",
                f"for i in 0..{length} {{ if {name}[i] {{ phase({self.angle()}·i); }} else {{ phase({self.angle()}); }} }}",
                f"for i in 0..{length} {{ if {name}[i]≠(i%2=1) {{ {self.phases()} }} }}",
                f"for i in 0..{length} {{ {name}[i]:=rotX(0.3·i,{name}[i]); }} {up} {{ if {name}[i]≠{name}[i+1] {{ phase(0.2); }} else {{ phase(-0.2); }} }}"
                f" for i in 0..{length} {{ {name}[i]:=rotY(0.1+i,{name}[i]); }}"]
        others = [r[0] for r in self.registers if r[0] != name and r[2] >= length > 1]
        if others:
            some.append(f"for i in 0..{length} {{ if {name}[i]{how}{self.rng.choice(others)}[{self.rng.choice(['i', f'{length}-1-i'])}] {{ {self.phases()} }} }}")
        return self.rng.choice(some)


def batch(number, qubits=8):
    return "".join(Circuit(random.Random(f"{number} {k} {qubits}"), qubits).text(f"c{k}") for k in range(PER_BATCH))


def states(text):
    """The final state of each circuit: the amplitudes, by the values of the registers."""
    result = []
    for line in text.splitlines():
        event = json.loads(line)
        if event["event"] == "finished":
            result.append({json.dumps(e["basis_state"]): complex(*e["amplitude"]) for e in event["entries"]} if "entries" in event else event)
    return result


def close(a, b):
    return a.keys() == b.keys() and all(abs(a[key] - b[key]) <= 1e-12 for key in a)


def compare(silq, slq2d, number, qubits=8):
    """What is wrong with a batch, as a list of texts."""
    text = batch(number, qubits)
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, program = os.path.join(work, "circuits.slq"), os.path.join(work, "circuits")
        with open(source, "w", encoding="utf-8") as file:
            file.write(text)
        calls = ["--run=c0()"] + [f"--and-run=c{k}()" for k in range(1, PER_BATCH)]
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={program}", *calls, source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"batch {number}: slq2d: {built.stdout[:2000]}"]
        first = None
        for settings in SMALL if qubits <= 8 else LARGE:
            ran = subprocess.run([program], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False,
                                 env={**os.environ, **settings})
            if ran.returncode or ran.stderr:
                wrong.append(f"batch {number}, {settings}: {ran.returncode}, {ran.stderr[:1000]}")
                if first is None:
                    break
                continue
            if first is None:
                first, reference = ran.stdout, states(ran.stdout)
                continue
            if ran.stdout == first:
                continue
            for k, (a, b) in enumerate(zip(reference, states(ran.stdout), strict=True)):
                if not close(a, b):
                    wrong.append(f"batch {number}, {settings}: c{k} has another state")
        if first is not None and qubits <= 10:
            for k, state in enumerate(reference):
                said = subprocess.run([silq, f"--run=c{k}()", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, timeout=900, check=False)
                if not close(states(said.stdout)[0], state):
                    wrong.append(f"batch {number}: c{k} has another state than in the simulator")
    return wrong


def main(silq, slq2d, first, count, qubits="8"):
    bad = 0
    for number in range(int(first), int(first) + int(count)):
        wrong = compare(silq, slq2d, number, int(qubits))
        bad += len(wrong)
        print(f"batch {number}: " + ("the same" if not wrong else "\n".join(wrong)), flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
