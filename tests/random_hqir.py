#!/usr/bin/env python3
"""Random Silq programs as programs of HQIR, compared with the simulator.

    python3 tests/random_hqir.py SILQ HQIR SLQ2D FIRST COUNT [KIND…]

takes COUNT programs, numbered from FIRST, of random_conditions.py (KIND `conditions`: gates, calls and loops under
quantum conditions), of random_rounds.py (KIND `rounds`: sums, products, divisions and residues on a register in
superposition) and of its own (KIND `words`: registers of 2 to 130 qubits, added, compared, shifted and copied, under
conditions on themselves), or of some of these, or of any of them with `X` for every `H` (`conditions-x`, `rounds-x`, `words-x`:
nothing is in superposition, and slq2d runs such a program on the bits of its qubits), compiles each with `silq --compile` and with `hqir -O3 --dump`, and has
slq2d run both. They have to print what `silq --run` prints for the program, but for the rounding of phases, and fail where it fails.
HQIR is the program of that name; `-` leaves its form out."""
from __future__ import annotations

import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import random_conditions
import random_rounds

def words(number: int) -> str:
    """Registers of widths about 64 and small ones: sums, comparisons, shifts, copies and conditions on them, a few qubits in superposition."""
    rng = random.Random(f"words {number}")
    n = rng.choice([2, 3, 5, 8, 13, 32, 63, 64, 65, 66, 97, 128, 130])
    names = ["x", "y", "z"]
    budget = 6
    lines = []

    def value(depth=0, without=()):
        r = rng.choice([v for v in names if v not in without])
        kind = rng.randrange(8 if depth < 2 else 4)
        if kind == 0:
            return f"dup({r})"
        if kind == 1:
            return f"up({r},{rng.randrange(1, n)})"
        if kind == 2:
            return f"down({r},{rng.randrange(1, n)})"
        if kind == 3:
            return f"({rng.getrandbits(rng.choice([1, min(n, 6), n]))}:uint[{n}])"
        if kind == 4:
            return f"({value(depth + 1, without)}+{value(depth + 1, without)})"
        if kind == 5:
            return f"({value(depth + 1, without)}-{value(depth + 1, without)})"
        if kind == 6:
            return f"mixed({value(depth + 1, without)},{value(depth + 1, without)})"
        return f"({value(depth + 1, without)}+{rng.getrandbits(min(n, 5))})"

    def condition(without=()):
        r, s = rng.choice([v for v in names if v not in without]), rng.choice([v for v in names if v not in without])
        kind = rng.randrange(5)
        if kind == 0:
            return f"{r}[{rng.randrange(n)}]"
        if kind == 1:
            return f"{r}<{value(1, without)}"
        if kind == 2:
            return f"{r}=={value(1, without)}"
        if kind == 3:
            return f"{r}<{rng.getrandbits(n)}"
        return f"{r}[{rng.randrange(n)}]⊕{s}[{rng.randrange(n)}]"

    def statement(depth, fixed, indent):
        nonlocal budget
        free = [v for v in names if v not in fixed]
        kind = rng.randrange(10)
        if not free:
            return
        a = rng.choice(free)
        tab = "\t" * indent
        if kind <= 2:
            lines.append(f"{tab}{a}{rng.choice(['+', '-'])}={value(0, (a,))};")
        elif kind == 3:
            lines.append(f"{tab}{a}{rng.choice(['+', '-'])}={rng.getrandbits(n)};")
        elif kind == 4 and budget and depth == 0:
            budget -= 1
            k = rng.randrange(n)
            lines.append(f"{tab}{a}[{k}]:=H({a}[{k}]);")
        elif kind == 5 and len(free) > 1:
            b = rng.choice([v for v in free if v != a])
            lines.append(f"{tab}({a},{b}):=({b},{a});")
        elif kind == 6 and depth < 2:
            # A condition may ask for a register that its block changes only through a copy.
            c = f"c{len(lines)}"
            text = condition()
            lines.append(f"{tab}{c}:={text};")
            before = len(lines)
            asked = [v for v in names if v in text.replace("dup", "").replace("up", "").replace("down", "").replace("uint", "").replace("mixed", "")]
            block(depth + 1, fixed + asked, indent, c)
            lines.append(f"{tab}forget({c}=({text}));")
        elif kind == 7 and depth < 2:
            lines.append(f"{tab}if {condition()}{{ phase({rng.randrange(1, 8)}·π/4); }}")
        elif kind == 8:
            t = f"t{len(lines)}"
            text = value(0)
            lines.append(f"{tab}{t}:={text};")
            asked = [v for v in names if v in text.replace("dup", "").replace("up", "").replace("down", "").replace("uint", "").replace("mixed", "")]
            others = [v for v in names if v not in fixed and v not in asked]
            if others:
                b = rng.choice(others)
                lines.append(f"{tab}{b}{rng.choice(['+', '-'])}={t};")
            lines.append(f"{tab}forget({t}={text});")
        else:
            k = rng.randrange(n)
            lines.append(f"{tab}{a}[{k}]:=X({a}[{k}]);")

    def block(depth, fixed, indent, c):
        tab = "\t" * indent
        lines.append(f"{tab}if {c}{{")
        for _ in range(rng.randrange(1, 4)):
            statement(depth, fixed, indent + 1)
        if rng.randrange(2):
            lines.append(f"{tab}}}else{{")
            for _ in range(rng.randrange(1, 3)):
                statement(depth, fixed, indent + 1)
        lines.append(f"{tab}}}")

    for v in names:
        lines.append(f"\t{v}:={rng.getrandbits(n)}:uint[{n}];")
    for _ in range(rng.randrange(1, 4)):
        v, k = rng.choice(names), rng.randrange(n)
        lines.append(f"\t{v}[{k}]:=H({v}[{k}]);")
    for _ in range(rng.randrange(4, 14)):
        statement(0, [], 1)
    helpers = """def up[n:!ℕ](const x:uint[n],k:!ℕ)lifted:uint[n]{ return ((vector(k,0:𝔹)~((x as 𝔹^n)[0..n sub k])) coerce 𝔹^n) as uint[n]; }
def down[n:!ℕ](const x:uint[n],k:!ℕ)lifted:uint[n]{ return ((((x as 𝔹^n)[k..n])~vector(k,0:𝔹)) coerce 𝔹^n) as uint[n]; }
def mixed[n:!ℕ](const x:uint[n],const y:uint[n])lifted:uint[n]{ z:=dup(x); for i in 0..n{ z[i]⊕=y[i]; } return z; }
"""
    return helpers + "def main(){\n" + "\n".join(lines) + "\n\treturn (x,y,z);\n}\n"


KINDS = {"conditions": random_conditions.program, "rounds": random_rounds.program, "words": words}
KINDS.update({f"{kind}-x": lambda number, program=program: program(number).replace("H(", "X(") for kind, program in list(KINDS.items())})
# (Silq's library computes the bits that residues need as ceil(log₂(N)) with floating-point numbers: that is one bit too
# few for numbers a little above a power of two, from 2⁴⁹+1 on. In HQIR the residue has only these.)
MODULI = {str(2**70 + 1): str(10**21 + 117)}


def run(command: list[str], work: Path, timeout: int = 120) -> tuple[int | str, str, str]:
    try:
        r = subprocess.run(command, cwd=work, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", "", ""
    return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")


def same(a: str, b: str) -> bool:
    """Whether two states are printed as the same, but for the last digits of the numbers and the width of their columns."""
    if a == b:
        return True
    term = re.compile(r"([+-]? ?)√([0-9.e-]+)(?:∠ ?(-?[0-9.]+))? · \|(.*)⟩")
    x, y = term.findall(a), term.findall(b)
    if not x or len(x) != len(y) or term.sub("", a).split() != term.sub("", b).split():
        return False

    def number(t: tuple[str, ...]) -> complex:
        import cmath
        import math
        return (-1 if "-" in t[0] else 1) * math.sqrt(float(t[1])) * cmath.exp(1j * float(t[2] or 0))
    return all(s[3].strip() == t[3].strip() and abs(number(s) - number(t)) < 1e-5 for s, t in zip(x, y))


def compare(silq: str, hqir: str, slq2d: str, kind: str, number: int, work: Path) -> list[str]:
    """What differs."""
    source = work / "p.slq"
    text = KINDS[kind](number)
    for known, other in MODULI.items():
        text = text.replace(known, other)
    source.write_text(text, encoding="utf-8")
    expected = run([silq, "--run", "p.slq"], work)
    if expected[0] == "timeout" or "p.slq:" in expected[2] and not expected[1] and "bad forget" not in expected[2]:
        return ["skipped"] # (it takes too long, or Silq refuses the program)
    forms = {"silq --compile": [silq, "--compile", "--", "p.slq"]}
    if hqir != "-":
        forms["hqir -O3"] = [hqir, "--silq-compiler", silq, "-O3", "--dump", "p.slq"]
    different = []
    for form, command in forms.items():
        code, text, said = run(command, work)
        if code != 0:
            if expected[0] == 0:
                different.append(f"{form} refuses it: {said[-200:]}")
            continue
        (work / "p.hqir").write_text(text, encoding="utf-8")
        got = run([slq2d, "--run", "--match-silq", "p.hqir"], work)
        if not same(got[1], expected[1]) or (got[0] == 0) != (expected[0] == 0):
            different.append(f"{form}: {got[0]}, {got[1][-300:]!r}, {got[2][-200:]!r} for {expected[0]}, {expected[1][-300:]!r}, {expected[2][-200:]!r}")
    return different


def main() -> int:
    silq, hqir, slq2d, first, count = sys.argv[1:4] + [int(x) for x in sys.argv[4:6]]
    kinds = sys.argv[6:] or list(KINDS)
    bad = skipped = done = 0
    with tempfile.TemporaryDirectory() as folder:
        for number in range(first, first + count):
            for kind in kinds:
                different = compare(os.path.abspath(silq), hqir if hqir == "-" else os.path.abspath(hqir), os.path.abspath(slq2d), kind, number, Path(folder))
                done += 1
                if different == ["skipped"]:
                    skipped += 1
                    continue
                for d in different:
                    print(f"{kind} {number}: {d}", flush=True)
                bad += bool(different)
    print(f"{done} programs, {bad} different" + (f", {skipped} that Silq refuses or that take the simulator too long" if skipped else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
