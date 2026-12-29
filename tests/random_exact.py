#!/usr/bin/env python3
"""Random functions on real numbers in arrays, vectors and tuples, compared with the interpreter: which numbers are exact.

    python3 tests/random_exact.py SILQ SLQ2D FIRST COUNT [DIRECTORY]

A number of the type `!ℝ` prints as `1/2` or `3` where it was computed exactly, and as `0.5` or `3.0` once it has been converted.
The simulator converts what a function returns, what an annotation asks for and what is put behind an array, unless the value has
the type already that is asked for, and what is inside of it by the same rule. slq2d knows most types when it translates, and
follows the others while the program runs. The functions here take and return numbers, arrays of arrays, vectors and tuples of real
and natural numbers, write into them, put others behind them, annotate them, print them and hand them on, in blocks that run or not
and in loops. Each is called three times; what it prints has to be the same text.
"""
from __future__ import annotations

import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 4
TYPES = {"R": "!ℝ", "N": "!ℕ", "RA": "!ℝ[]", "RAA": "!ℝ[][]", "RV": "!ℝ^2", "RVV": "(!ℝ^2)^2", "RN": "!ℝ×!ℕ", "RNA": "(!ℝ×!ℕ)[]",
         "RAR": "!ℝ[]×!ℝ", "NA": "!ℕ[]", "NAA": "!ℕ[][]"}
PARTS = {"RA": "R", "RAA": "RA", "RV": "R", "RVV": "RV", "NA": "N", "NAA": "NA", "RNA": "RN"}  # the type of all components
FIELDS = {"RN": ["R", "N"], "RAR": ["RA", "R"]}
ARRAYS = ("RA", "RAA", "NA", "NAA", "RNA")
ALSO = {"R": ["N"], "RA": ["NA", "RV"], "RAA": ["NAA", "RVV"]}  # what can be used where the type is asked for


class Program:
    def __init__(self, number: int):
        self.rng, self.functions, self.fresh = random.Random(number), [], 0

    def literal(self, kind: str, known: list, level: int) -> str:
        rng, inner = self.rng, lambda part: self.value(part, known, level - 1)
        if kind == "N":
            return str(rng.randrange(5))
        if kind == "R":
            return rng.choice(["1", "2", "3", "7", "1/2", "3/4", "0.5", "1.5", "2:!ℝ", "1/2:!ℝ"])
        if kind in FIELDS:
            text = f"({','.join(inner(part) for part in FIELDS[kind])})"
        elif kind in ARRAYS:
            text = f"[{','.join(inner(PARTS[kind]) for _ in range(rng.randrange(1, 3)))}]"
        else:
            text = rng.choice(["({},{})", "[{},{}]"] if kind == "RV" else ["[{},{}]"]).format(inner(PARTS[kind]), inner(PARTS[kind]))
        return text + rng.choice(["", ":" + TYPES[kind]])

    def value(self, kind: str, known: list, level: int) -> str:
        rng = self.rng
        found = [name for name, of in known if of == kind] * 3 + [name for name, of in known if of in ALSO.get(kind, [])]
        if level > 0:
            for name, of in known:
                if PARTS.get(of) == kind:
                    found.append(f"{name}[0]")
                found += [f"{name}[{k}]" for k, part in enumerate(FIELDS.get(of, [])) if part == kind]
            for name, parameters, result in self.functions:
                if result == kind and rng.random() < 0.6:
                    found.append(f"{name}({','.join(self.value(p, known, level - 1) for p in parameters)})")
            again = lambda: self.value(kind, known, level - 1)
            if kind in ARRAYS and rng.random() < 0.3:
                found.append(f"({again()})~({again()})")
            if rng.random() < 0.15:
                found.append(f"(if n{rng.choice('=≠<')}2 then {again()} else {again()})")
            if kind == "RA" and rng.random() < 0.2:
                found.append(f"[{self.value('R', known, 0)} for i in 0..2]")
            if kind == "R" and rng.random() < 0.2:
                found.append(f"({again()}+{again()})")
        if not found or rng.random() < 0.3:
            return self.literal(kind, known, level)
        text = rng.choice(found)
        return text if kind == "N" or rng.random() < 0.85 else f"({text}):{TYPES[kind]}"

    def statements(self, known: list, count: int, depth: int) -> list[str]:
        rng, lines = self.rng, []
        for _ in range(count):
            what, can = rng.random(), [(name, kind) for name, kind in known if name != "n"]
            if what < 0.25 or not can:
                kind = rng.choice(list(TYPES))
                self.fresh += 1
                lines.append(f"x{self.fresh}:={self.value(kind, known, 2)};")
                if depth == 0:
                    known.append((f"x{self.fresh}", kind))
                continue
            name, kind = rng.choice(can)
            if what < 0.35:
                lines.append(f"print({name});")
            elif what < 0.5:
                at = rng.randrange(2) if kind in FIELDS else 0
                part = FIELDS[kind][at] if kind in FIELDS else PARTS.get(kind)
                lines.append(f"{name}[{at}]={self.value(part, known, 1)};" if part else f"{name}={self.value(kind, known, 1)};")
            elif what < 0.62:
                if kind in ARRAYS:
                    lines.append(f"{name}~=[{self.value(PARTS[kind], known, 1)}];")
                elif kind == "RAR":
                    lines.append(f"{name}[0]~=[{self.value('R', known, 1)}];")
            elif what < 0.7:
                if kind == "RAA" and rng.random() < 0.5:
                    lines.append(f"{name}[0]~=[{self.value('R', known, 1)}];")
                elif kind in ("RAA", "RVV", "RNA"):
                    lines.append(f"{name}[0][{int(kind == 'RVV')}]={self.value('R', known, 1)};")
            elif what < 0.78:
                lines.append(f"{name}={self.value(kind, known, 2)};")
            elif depth < 2 and what < 0.88:
                block = " ".join(self.statements(list(known), rng.randrange(1, 3), depth + 1))
                other = f"else{{ {' '.join(self.statements(list(known), 1, depth + 1))} }}" if rng.random() < 0.4 else ""
                lines.append(f"if n{rng.choice('=≠<')}{rng.randrange(1, 4)} {{ {block} }}{other}")
            elif depth < 2 and what < 0.96:
                block = " ".join(self.statements(list(known), rng.randrange(1, 3), depth + 1))
                lines.append(f"for i{depth} in 0..{rng.randrange(1, 3)} {{ {block} }}")
        return lines

    def function(self, name: str) -> str:
        rng = self.rng
        parameters = [rng.choice(list(TYPES)) for _ in range(rng.randrange(3))]
        known = [("n", "N")] + [(f"p{k}", kind) for k, kind in enumerate(parameters)]
        head = ",".join(["n:!ℕ"] + [f"p{k}:{TYPES[kind]}" for k, kind in enumerate(parameters)])
        body = " ".join(self.statements(known, rng.randrange(1, 6), 0))
        result = rng.choice(list(TYPES))
        value = self.value(result, known, 2)
        self.functions.append((name, ["N", *parameters], result))
        return f"def {name}({head}){rng.choice(['', '', ':' + TYPES[result]])}{{ {body} return {value}; }}"

    def text(self) -> list[str]:
        lines = [self.function(f"g{k}") for k in range(FUNCTIONS)]
        for k, (name, parameters, _) in enumerate(self.functions):
            for c in range(3):
                given = "".join("," + self.literal(kind, [], 1) for kind in parameters[1:])
                lines.append(f"def f{k}{c}(){{ n:={c + 1}; r:={name}(n{given}); return r; }}")
        return [*lines, "def main(){}"]


def run(command: list[str], cwd: Path, timeout: int) -> tuple[int, str, str]:
    ran = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False)
    return ran.returncode, ran.stdout, ran.stderr


def compare(silq: str, slq2d: str, number: int, keep: str | None = None) -> tuple[list[str], int]:
    """The calls of the program with that number whose output differs, and how many are the same."""
    lines, different, same = Program(number).text(), [], 0
    with tempfile.TemporaryDirectory(prefix="slq2d-exact-") as folder:
        work = Path(folder)
        for _ in range(12):  # (without what Silq does not accept)
            (work / "exact.slq").write_text("\n".join(lines) + "\n", encoding="utf-8")
            refused = {int(k) for k in re.findall(r"(?m)^exact\.slq:(\d+):\d+: error", run([silq, "exact.slq"], work, 60)[2])}
            if not refused:
                break
            lines = [line for k, line in enumerate(lines, 1) if k not in refused]
        good = []
        for name in re.findall(r"(?m)^def (f\d+)\(\)", "\n".join(lines)):
            status, output, error = run([silq, f"--run={name}()", "exact.slq"], work, 60)
            if not status and not error:
                good.append((f"{name}()", output))
        if good:
            command = [slq2d, "--no-cache", "--dflags=-O0", f"--run={good[0][0]}", *(f"--and-run={call}" for call, _ in good[1:]), "exact.slq"]
            if run(command, work, 1200)[1] == "".join(output for _, output in good):
                return [], len(good)
        for call, expected in good:
            _, output, error = run([slq2d, "--no-cache", "--dflags=-O0", f"--run={call}", "exact.slq"], work, 600)
            if output == expected:
                same += 1
            else:
                different.append(f"batch {number}: {call}: silq {expected.strip()[:300]!r}, slq2d {(output or error).strip()[:300]!r}")
        if different and keep:
            (Path(keep) / f"exact{number}.slq").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return different, same


def main() -> int:
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, batches = int(sys.argv[3]), int(sys.argv[4])
    same = found = 0
    for number in range(first, first + batches):
        different, alike = compare(silq, slq2d, number, sys.argv[5] if len(sys.argv) > 5 else None)
        for line in different:
            print(line, flush=True)
        same, found = same + alike, found + len(different)
    print(f"{same} the same, {found} different", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
