#!/usr/bin/env python3
"""Random functions on small numbers and short arrays, whose conditions say what cannot fail, compared with the interpreter.

    python3 tests/random_known.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_known.py show NUMBER

slq2d finds out what numbers can be and how long arrays are, over all calls and by the conditions around: where that says that
`n sub 1` or `xs[k]` cannot fail, a block under a quantum condition that no basis state takes does not run for it. These
functions look at such numbers in conditions, in loops and before they return, hand them on to one another and to themselves,
and change them, so that what is known here is wrong a line or a call further. They look at two quantum values as well, a qubit
and a small number, and can fail for some of the basis states, though all they give is classical: each basis state has to be
asked, not only one of them. Each is called with a few numbers. What it gives, or where it fails and with what words, has to be
the same.
"""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 6
CALLS = 4
HEAD = """table:=[3,0,2,5,1,4]:!ℕ[];
small:=[2,0,3]:!uint[2][];
def one(b:!ℕ){ u:=0:uint[2]; u[b]:=H(u[b]); return u; }
def all(){ u:=0:uint[2]; u[0]:=H(u[0]); u[1]:=H(u[1]); return u; }
"""


class Function:
    """`def fK(d:!ℕ,n:!ℕ,z:!ℤ,const xs:!ℕ[],const q:𝔹,const u:uint[2])`: `d` counts down where it calls itself."""

    def __init__(self, rng: random.Random, number: int):
        self.rng, self.number, self.fresh = rng, number, 0
        self.nat = ["d", "n"]            # natural numbers that can be read
        self.any = ["z"]                 # integers
        self.arrays = ["xs", "table"]
        self.own = set()                 # variables that can be assigned
        self.lines: list[str] = []
        self.depth = 0
        self.under = False               # in a block under the quantum condition: what is classical around stays as it is there

    def name(self, kind: str) -> str:
        self.fresh += 1
        return f"{kind}{self.fresh}"

    def natural(self, level: int = 2) -> str:
        rng = self.rng
        k = rng.random()
        if level == 0 or k < 0.45:
            return rng.choice([*self.nat, *self.nat, str(rng.randrange(4))])
        a, b = self.natural(level - 1), self.natural(level - 1)
        if k < 0.6:
            return f"({a}+{b})"
        if k < 0.75:
            return f"({a} sub {rng.choice(['1', '1', '2', b])})"
        if k < 0.8:
            return f"({a} div {rng.choice(['2', '3', b])})"
        if k < 0.85:
            return f"({a}%{rng.choice(['3', '4', b])})"
        xs = rng.choice(self.arrays)
        if k < 0.9:
            return f"{xs}.length"
        return f"{xs}[{a}]"

    def condition(self, level: int = 1) -> str:
        rng = self.rng
        if level and rng.random() < 0.3:
            return f"({self.condition(0)}){rng.choice(['&&', '||'])}({self.condition(0)})"
        if rng.random() < 0.1:
            return f"!({self.condition(0)})"
        if rng.random() < 0.15:
            return f"{rng.choice(self.any)}{rng.choice(['<', '≥', '≤', '='])}{rng.choice(['0', '1', '(0-1)', self.natural(0)])}"
        a = rng.choice([*self.nat, *self.nat, *self.nat, f"{rng.choice(self.arrays)}.length"])
        b = rng.choice(["0", "0", "1", "2", "3", self.natural(0), f"{rng.choice(self.arrays)}.length"])
        op = rng.choice(["=", "≠", "≠", "<", "≤", ">", "≥"])
        return f"{a}{op}{b}" if rng.random() < 0.85 else f"{b}{op}{a}"

    def call(self) -> str:
        """Of an earlier function, or of itself with a smaller `d`."""
        rng = self.rng
        of = rng.randrange(self.number + 1)
        d = "d sub 1" if of == self.number else rng.choice(["1", "2", "d", self.natural(0)])
        xs = rng.choice([*self.arrays, *self.arrays, "[1,2]:!ℕ[]", f"([{self.natural(0)}]:!ℕ[])", f"{rng.choice(self.arrays)}[0..{rng.choice(['1', '2', self.natural(0)])}]"])
        z = rng.choice([*self.any, "0", self.natural(0), f"({self.natural(0)}-2)"])
        return f"f{of}({d},{self.natural(1)},{z},{xs},q,u)"

    def quantum(self) -> str:
        """A quantum condition."""
        rng = self.rng
        return rng.choice(["q", "q", "q", f"u={rng.randrange(4)}", f"u<{rng.randrange(1, 4)}", f"q&&u≠{rng.randrange(4)}"])

    def small(self) -> str:
        """A small quantum number, which some basis states may not have."""
        rng = self.rng
        return rng.choice([f"u sub {rng.randrange(1, 4)}", f"{rng.randrange(1, 4)}:uint[2] sub u", "small[u]", "small[u sub 1]", f"small[u+{rng.randrange(4)}]", "u*u"]).replace("3:uint[2]", "(3:uint[2])").replace("2:uint[2]", "(2:uint[2])").replace("1:uint[2]", "(1:uint[2])")

    def block(self, indent: int, statements: int, under: bool = False) -> list[str]:
        nat, any_, arrays, own, before = list(self.nat), list(self.any), list(self.arrays), set(self.own), self.under
        lines: list[str] = []
        if under:
            self.under, self.own = True, set()
        self.depth += 1
        for _ in range(statements):
            lines += self.statement(indent)
        self.depth -= 1
        self.nat, self.any, self.arrays, self.own, self.under = nat, any_, arrays, own, before
        return lines

    def statement(self, indent: int) -> list[str]:
        rng = self.rng
        t = "\t" * indent
        k = rng.random()
        nested = self.depth < 3
        if k < 0.2:
            value = self.natural() if rng.random() < 0.8 else self.call()
            v = self.name("v")
            self.nat.append(v)
            if rng.random() < 0.6:
                self.own.add(v)
            return [f"{t}{v}:={value}:!ℕ;" if value.isdigit() else f"{t}{v}:={value};"]
        if k < 0.3 and self.own:
            v = rng.choice(sorted(self.own))
            return [f"{t}{v}={self.natural(1)};" if rng.random() < 0.6 else f"{t}{v}+={self.natural(0)};"]
        if k < 0.36:
            v = self.name("a")
            value = rng.choice([f"[{self.natural(0)},{self.natural(0)}]:!ℕ[]", f"vector({rng.choice(['1', '2', '3', self.natural(0)])},{self.natural(0)}):!ℕ[]",
                                f"{rng.choice(self.arrays)}~[{self.natural(0)}]"])
            self.arrays.append(v)
            return [f"{t}{v}:={value};"]
        if k < 0.6 and nested:
            lines = [f"{t}if {self.condition()}{{", *self.block(indent + 1, rng.choice([1, 1, 2]))]
            if rng.random() < 0.35 and not self.under:
                lines.append(f"{t}\treturn (({self.natural(1)}):!ℕ);")
                return [*lines, f"{t}}}"]
            if rng.random() < 0.5:
                lines += [f"{t}}}else{{", *self.block(indent + 1, 1)]
            return [*lines, f"{t}}}"]
        if k < 0.7 and nested:
            i = self.name("i")
            start = [f"{t}for {i} in {rng.choice(['0', '0', '1', self.natural(0)])}..{rng.choice(['2', '3', self.natural(0), rng.choice(self.arrays) + '.length'])}{{"]
            nat = list(self.nat)
            self.nat += [i, i]
            lines = start + self.block(indent + 1, rng.choice([1, 2]))
            self.nat = nat
            return [*lines, f"{t}}}"]
        if k < 0.88 and nested:
            s = [f"{t}if {self.quantum()}{{", *self.block(indent + 1, rng.choice([1, 1, 2]), True), f"{t}\tr+=({self.natural(1)}) as uint[4];"]
            if rng.random() < 0.5:
                s += [f"{t}}}else{{", *self.block(indent + 1, 1, True), f"{t}\tr+=1;"]
            return [*s, f"{t}}}"]
        if k < 0.9:
            return [f"{t}assert({self.condition(0)});"]
        if rng.random() < 0.3:
            return [f"{t}r+=({self.small()}) as uint[4];"]
        if self.under:
            return [f"{t}r+=({self.natural() if rng.random() < 0.6 else self.call()}) as uint[4];"]
        return [f"{t}s+={self.natural() if rng.random() < 0.6 else self.call()};"]

    def text(self) -> str:
        rng = self.rng
        self.nat.append("s")
        body = ["\ts:=0:!ℕ;", "\tr:=0:uint[4];"]
        if rng.random() < 0.7:
            body.append(f"\tif d=0{{ return (({self.natural(0)}):!ℕ); }}")
        for _ in range(rng.choice([2, 3, 4, 5])):
            body += self.statement(1)
        return "\n".join([f"def f{self.number}(d:!ℕ,n:!ℕ,z:!ℤ,const xs:!ℕ[],const q:𝔹,const u:uint[2]):!ℕ{{", *body, "\tforget(r);", f"\treturn (({self.natural(1)}):!ℕ);", "}"]) + "\n"


def calls(rng: random.Random, k: int) -> list[str]:
    """Functions without parameters that call it, on a basis state and on a superposition."""
    r = []
    for c in range(CALLS):
        xs = rng.choice(["[]:!ℕ[]", "[2]:!ℕ[]", "[1,0]:!ℕ[]", "[0,3,1]:!ℕ[]", "table"])
        q = rng.choice(["0:𝔹", "0:𝔹", "1:𝔹", "H(0:𝔹)"])
        u = rng.choice([f"{rng.randrange(4)}:uint[2]", "one(0)", "one(1)", "all()"])
        r.append(f"def g{k}_{c}(){{ q:={q}; u:={u}; x:=f{k}({rng.randrange(4)},{rng.randrange(5)},{rng.randrange(3)}-1,{xs},q,u); return (x,q,u); }}\n")
    return r


def run(command: list[str], work: Path, timeout: int) -> tuple[int, str, str]:
    try:
        ran = subprocess.run(command, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False)
        return ran.returncode, ran.stdout, ran.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def said(error: str) -> str:
    """The first line of an error, with its place."""
    return next((line for line in error.splitlines() if "error" in line), "")


def compare(silq: str, slq2d: str, number: int) -> tuple[list[str], dict[str, int]]:
    rng = random.Random(number)
    count = {"same": 0, "fail": 0, "not Silq": 0}
    different: list[str] = []
    with tempfile.TemporaryDirectory(prefix="slq2d-known-") as folder:
        work = Path(folder)
        text, k, names = HEAD, 0, []
        for _ in range(4 * FUNCTIONS):
            if k == FUNCTIONS:
                break
            function = Function(rng, k).text() + "".join(calls(rng, k))
            (work / "one.slq").write_text(text + function, encoding="utf-8")
            if run([silq, "one.slq"], work, 60)[0]:
                count["not Silq"] += 1
                continue
            text += function
            names += [f"g{k}_{c}()" for c in range(CALLS)]
            k += 1
        (work / "known.slq").write_text(text, encoding="utf-8")
        good, bad = [], []
        for name in names:
            status, output, error = run([silq, f"--run={name}", "known.slq"], work, 20)
            if status >= 0:
                (bad if status else good).append((name, output, said(error)))
        if good:
            arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _, _ in good[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "known.slq"], work, 1800)
            if output == "".join(expected for _, expected, _ in good):
                count["same"] += len(good)
                good = []
        for call, expected, told in good + bad:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "known.slq"], work, 1200)
            if (output, said(error)) != (expected, told):
                different.append(f"batch {number}: {call}: silq {expected.strip()[:300]!r} {told!r}, slq2d {output.strip()[:300]!r} {said(error) or error[:300]!r}")
            else:
                count["fail" if told else "same"] += 1
        if different and len(sys.argv) > 5:
            (Path(sys.argv[5]) / f"known{number}.slq").write_text(text, encoding="utf-8")
    return different, count


def main() -> int:
    if sys.argv[1] == "show":
        rng = random.Random(int(sys.argv[2]))
        print(HEAD + "".join(Function(rng, k).text() + "".join(calls(rng, k)) for k in range(FUNCTIONS)), end="")
        return 0
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, batches = int(sys.argv[3]), int(sys.argv[4])
    total = {"same": 0, "fail": 0, "not Silq": 0}
    found = 0
    for number in range(first, first + batches):
        different, count = compare(silq, slq2d, number)
        for key, value in count.items():
            total[key] += value
        for line in different:
            print(line, flush=True)
        found += len(different)
    print(f"{total['same']} the same, {total['fail']} fail the same, {found} different; {total['not Silq']} functions not Silq", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
