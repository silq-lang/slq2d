#!/usr/bin/env python3
"""Random Silq programs in which some basis states fail, in different places.

    python3 tests/random_failures.py SILQ SLQ2D FIRST COUNT [DIRECTORY]
    python3 tests/random_failures.py show N

runs COUNT programs, numbered from FIRST, through the simulator and through slq2d. A program has registers of a few basis
states each and computes from them with `sub`, which fails where the result is negative, indices that can be too large and
values that are forgotten wrongly, under quantum conditions inside one another, in loops and in functions. The simulator does
a statement to all basis states before the next one, so of all that fail it names the one whose place comes first. What is
printed, the words of the failure and the calls that lead to it have to be the same. Programs that differ are kept in DIRECTORY."""
from __future__ import annotations

import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path


class Program:
    def __init__(self, seed: int):
        self.rng = random.Random(seed)
        self.count = 0
        self.functions = []
        rng = self.rng
        for k in range(rng.randint(1, 2)):
            self.functions.append(self.function(f"f{k}"))
        lines = []
        self.registers = []
        for name in "xyz"[:rng.randint(2, 3)]:
            lines.append(f"{name}:={rng.randint(0, 7)}:uint[3];")
            for bit in rng.sample(range(3), rng.choice([1, 1, 2, 2, 3])):
                lines.append(f"{name}[{bit}]:=H({name}[{bit}]);")
            self.registers.append(name)
        lines.append("c:=H(0:𝔹); r:=6:uint[3]; s:=1:uint[3];")
        self.values = list(self.registers)
        self.made = []
        for _ in range(rng.randint(2, 5)):
            lines += self.statement(2, True)
        results = ["c", "r", "s", *self.registers, *self.made]
        self.body = lines + [f"return ({','.join(results)});"]

    def number(self):
        return str(self.rng.choice([0, 1, 1, 2, 2, 3, 4, 5]))

    def expression(self, depth, values, calls=True):
        rng = self.rng
        kind = rng.random()
        if depth == 0 or kind < 0.2:
            return rng.choice(values)
        if kind < 0.55:
            left = self.expression(depth - 1, values, calls)
            right = self.number() if rng.random() < 0.6 else self.expression(depth - 1, values, calls)
            return f"({left} sub {right})" if rng.random() < 0.8 else f"({self.number()} sub {left})"
        if kind < 0.7:
            return f"({self.expression(depth - 1, values, calls)}+{self.expression(depth - 1, values, calls)})"
        if kind < 0.8:
            return f"table[{rng.choice(values)}]"
        if kind < 0.9 and calls and self.functions:
            return f"f{rng.randrange(len(self.functions))}({rng.choice(values)},{rng.choice(values)})"
        return f"(if {self.condition(values)} then {self.expression(depth - 1, values, calls)} else {self.expression(depth - 1, values, calls)})"

    def value(self, depth, values):
        """What a variable is defined as: a name by itself would use that variable up."""
        value = self.expression(depth, values)
        return value if value.startswith(("(", "table", "f")) else f"({value}+{self.number()})"

    def condition(self, values):
        rng = self.rng
        value = rng.choice(values)
        return rng.choice([f"{value}[{rng.randrange(3)}]", f"{value}[{rng.randrange(3)}]", f"{value}<{rng.randint(1, 6)}", f"{value}={rng.randint(0, 7)}"])

    def function(self, name):
        rng = self.rng
        self.functions_before = len(self.functions)
        lines = [f"def {name}(const a:uint[3],const b:uint[3])lifted:uint[3]{{"]
        values = ["a", "b"]
        for k in range(rng.randint(0, 2)):
            lines.append(f"\tt{k}:={self.value(2, values)};")
            values.append(f"t{k}")
        if rng.random() < 0.4:
            lines.append(f"\tif {self.condition(values)} {{ return {self.value(1, values)}; }}")
        lines.append(f"\treturn {self.value(2, values)};")
        return "\n".join(lines + ["}"])

    def statement(self, depth, top=False):
        rng = self.rng
        kind = rng.random()
        if kind < 0.3 and top:
            name = f"v{self.count}"
            self.count += 1
            line = f"{name}:={self.value(2, self.values)};"
            if rng.random() < 0.3 and depth:
                condition = rng.choice(["c", self.condition(self.values)])
                before = "".join(self.statement(0)) if rng.random() < 0.4 else ""
                line = f"if {condition} {{ {before}{line} }} else {{ {name}:={self.value(2, self.values)}; }}"
            self.values.append(name)
            self.made.append(name)
            return [line]
        if kind < 0.6 or not depth:
            return [f"{rng.choice('rs')}{rng.choice(['+=', '-=', '⊕='])}{self.expression(2, self.values)};"]
        if kind < 0.7:
            name = f"w{self.count}"
            self.count += 1
            value = self.value(1, self.values)
            inner = "".join(self.statement(0)) if rng.random() < 0.5 else ""
            wrong = rng.random() < 0.2
            return [f"{name}:={value}; {inner}forget({name}={self.value(1, self.values) if wrong else value});"]
        if kind < 0.8:
            inner = "".join(line for _ in range(rng.randint(1, 2)) for line in self.statement(depth - 1))
            self.count += 1
            return [f"for i{self.count} in 0..{rng.randint(1, 3)} {{ {inner} }}"]
        condition = rng.choice(["c", self.condition(self.values)])
        first = "".join(line for _ in range(rng.randint(1, 2)) for line in self.statement(depth - 1))
        second = "".join(line for _ in range(rng.randint(1, 2)) for line in self.statement(depth - 1))
        return [f"if {condition} {{ {first} }} else {{ {second} }}" if rng.random() < 0.8 else f"if {condition} {{ {first} }}"]

    def text(self):
        return "\n".join(["table:=[3,1,4,1,5]:!uint[3]^5;", *self.functions, "def main(){", *("\t" + line for line in self.body), "}", ""])


def run(command, directory):
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=300, check=False, cwd=directory)
    except subprocess.TimeoutExpired:
        return None
    return done.returncode, done.stdout, done.stderr


def compare(silq, slq2d, number, directory):
    """'same', 'fails' (both, alike), 'refused' (by Silq) or 'different', and what there is to say about it."""
    name = f"failures{number}.slq"
    (Path(directory) / name).write_text(Program(number).text(), encoding="utf-8")
    said = run([silq, "--run", name], directory)
    if said is None or "Error" in said[2] and "core.exception" in said[2]:
        return "refused", "the simulator takes too long, or stops"
    if said[0] and not any(word in said[2] for word in ("negative", "out of bounds", "bad forget")):
        return "refused", said[2][:300]
    ours = run([slq2d, "--run", name], directory)
    if ours == said:
        return ("fails" if said[0] else "same"), ""
    return "different", f"silq: {said}\nslq2d: {ours}"[:3000]


def main(silq, slq2d, first, count, directory=None):
    silq, slq2d = (str(Path(tool).resolve()) for tool in (silq, slq2d))
    found = dict.fromkeys(("same", "fails", "refused", "different"), 0)
    with tempfile.TemporaryDirectory(prefix="slq2d-failures-") as work:
        for number in range(int(first), int(first) + int(count)):
            verdict, note = compare(silq, slq2d, number, work)
            found[verdict] += 1
            if verdict == "different":
                print(f"{number}: {verdict}\n{note}", flush=True)
                if directory:
                    Path(directory).mkdir(parents=True, exist_ok=True)
                    (Path(directory) / f"{number}.slq").write_text(Program(number).text(), encoding="utf-8")
            elif verdict == "refused" and os.environ.get("REFUSED"):
                print(f"{number}: {verdict}\n{note}", flush=True)
    print(", ".join(f"{found[k]} {k}" for k in found), flush=True)
    return 1 if found["different"] else 0


if __name__ == "__main__":
    if sys.argv[1] == "show":
        print(Program(int(sys.argv[2])).text(), end="")
    else:
        sys.exit(main(*sys.argv[1:]))
