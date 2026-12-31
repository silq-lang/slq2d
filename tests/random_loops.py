#!/usr/bin/env python3
"""Loops of a few gates that run many times: whether errors of rounding grow.

    python3 tests/random_loops.py SLQ2D FIRST COUNT [HQIR]

makes COUNT loops of 3 to 14 gates, most of them under conditions, on 2 to 6 qubits, numbered from FIRST, that run 20 to 500
times. Each is run as a program of OpenQASM, as it is and with settings that keep gates back in other ways, and as one of Silq;
with HQIR, the program `hqir`, also as what that makes of the program of Silq (it has to find `silq`). What comes out has to be
what a simulation gate by gate, here, says, up to so much as rounding can have added up to."""
from __future__ import annotations

import cmath
import json
import math
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HALF = math.sqrt(0.5)
Gate = tuple[str, float | None, int, list[int]] # its name and angle, its qubit, and those that have to be 1
FIXED = {
    "x": (0, 1, 1, 0), "y": (0, -1j, 1j, 0), "z": (1, 0, 0, -1), "h": (HALF, HALF, HALF, -HALF), "s": (1, 0, 0, 1j),
    "t": (1, 0, 0, HALF + HALF * 1j), "tdg": (1, 0, 0, HALF - HALF * 1j), "sx": (0.5 + 0.5j, 0.5 - 0.5j, 0.5 - 0.5j, 0.5 + 0.5j),
}
KINDS = (("x", "h", "p"), ("x", "h", "p", "t", "rz"), ("x", "y", "z", "h", "s", "t", "tdg", "p", "rz", "rx", "ry", "sx"), ("x", "ry", "p"), ("x", "rx", "h"), ("x", "h", "t"))


def matrix(name: str, angle: float | None) -> tuple[complex, complex, complex, complex]:
    if angle is None:
        return FIXED[name]
    c, s = math.cos(angle / 2), math.sin(angle / 2)
    return {
        "p": (1, 0, 0, cmath.exp(1j * angle)), "rz": (cmath.exp(-0.5j * angle), 0, 0, cmath.exp(0.5j * angle)),
        "rx": (c, -1j * s, -1j * s, c), "ry": (c, -s, s, c),
    }[name]


def loop(number: int) -> tuple[int, int, list[Gate]]:
    """How many qubits, how many rounds, and the gates of a round."""
    rng = random.Random(number)
    n, rounds, kinds = rng.randint(2, 6), rng.choice((20, 60, 200, 500)), rng.choice(KINDS)
    angles = [round(rng.uniform(-3, 3), rng.choice((1, 6, 15))) for _ in range(rng.randint(1, 3))]
    gates = []
    for _ in range(rng.randint(3, 14)):
        name, few = rng.choice(kinds), min(n - 1, rng.choice((0, 0, 0, 1, 1, 2, 2, 3)))
        if rng.random() < 0.3:
            name, few = "x", max(1, few)
        *ones, qubit = rng.sample(range(n), few + 1)
        gates.append((name, None if name in FIXED else rng.choice(angles), qubit, ones))
    return n, rounds, gates


def qasm(n: int, rounds: int, gates: list[Gate]) -> str:
    body = "".join(f"  {f'ctrl({len(ones)}) @ ' if ones else ''}{name}{'' if a is None else f'({a!r})'} {', '.join(f'q[{q}]' for q in [*ones, t])};\n" for name, a, t, ones in gates)
    return f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{n}] q;\nfor int i in [1:{rounds}] {{\n{body}}}\n'


def silq(n: int, rounds: int, gates: list[Gate]) -> str:
    def one(name: str, a: float | None, t: int) -> str:
        if name in ("x", "y", "z", "h"):
            return f"q[{t}]:={name.upper()}(q[{t}]);"
        if name in ("rx", "ry", "rz"):
            return f"q[{t}]:=rot{name[1].upper()}({a!r},q[{t}]);"
        if name == "sx":
            return f"q[{t}]:=H(q[{t}]); if q[{t}] {{ phase(π/2); }} q[{t}]:=H(q[{t}]);"
        return f"if q[{t}] {{ phase({ {'s': 'π/2', 't': 'π/4', 'tdg': '-π/4'}.get(name) or repr(a)}); }}"
    body = "".join(f"\t\tif {'&&'.join(f'q[{q}]' for q in ones)} {{ {one(name, a, t)} }}\n" if ones else f"\t\t{one(name, a, t)}\n" for name, a, t, ones in gates)
    return f"def main(){{\n\tq:=vector({n},0:𝔹);\n\tfor i in 0..{rounds} {{\n{body}\t}}\n\treturn q;\n}}\n"


def simulated(n: int, rounds: int, gates: list[Gate]) -> list[complex]:
    state = [1 + 0j] + [0j] * ((1 << n) - 1)
    steps = []
    for name, a, t, ones in gates:
        where = sum(1 << q for q in ones)
        steps.append((matrix(name, a), 1 << t, [i for i in range(1 << n) if i & where == where and not i >> t & 1]))
    for _ in range(rounds):
        for (a, b, c, d), t, pairs in steps:
            for i in pairs:
                x, y = state[i], state[i | t]
                state[i], state[i | t] = a * x + b * y, c * x + d * y
    return state


def check(slq2d: str, number: int, work: Path, hqir: list[str] | None = None, only_qasm: bool = False) -> str | None:
    """What is wrong with a loop."""
    n, rounds, gates = loop(number)
    want = simulated(n, rounds, gates)
    (work / "loop.qasm").write_text(qasm(n, rounds, gates), encoding="utf-8")
    (work / "loop.slq").write_text(silq(n, rounds, gates), encoding="utf-8")
    runs = [("loop.qasm", how) for how in ({}, {"SLQ_QASM_WAIT": "0"}, {"SLQ_QASM_FUSE": "0"}, {"SLQ_QASM_LATE": "1"}, {"SLQ_QASM_MOVES": "1"}, {"SLQ_FULL_ROWS": "2"})]
    if not only_qasm:
        runs += [("loop.slq", how) for how in ({}, {"SLQ_LATE": "1"}, {"SLQ_FULL_ROWS": "2"})]
    if hqir:
        for level in ("-O0", "-O3"):
            r = subprocess.run([*hqir, level, "loop.slq", "--dump"], cwd=work, capture_output=True, text=True, timeout=600)
            if r.returncode != 0:
                return f"hqir {level}: status {r.returncode}: {r.stderr[-300:]}"
            (work / f"loop{level}.hqir").write_text(r.stdout, encoding="utf-8")
            runs += [(f"loop{level}.hqir", how) for how in ({}, {"SLQ_QASM_LATE": "1"}, {"SLQ_FULL_ROWS": "2"})]
    for file, how in runs:
        what = " ".join([file, *(f"{k}={v}" for k, v in how.items())])
        r = subprocess.run([slq2d, "--run", "--print-format=json-stream", file], cwd=work, capture_output=True, text=True, timeout=600, env={**os.environ, **how})
        if r.returncode != 0:
            return f"{what}: status {r.returncode}: {r.stderr[-300:]}"
        got = [0j] * (1 << n)
        for entry in json.loads(r.stdout.splitlines()[-1])["entries"]:
            got[sum(int(bit) << k for k, bit in enumerate(entry["basis_state"]))] += complex(*entry["amplitude"])
        off = max(abs(x - y) for x, y in zip(want, got))
        if not off <= 1e-15 * (100 + rounds * len(gates)):
            return f"{what}: off by {off:.1e} after {rounds} rounds of {len(gates)} gates"
    return None


def main() -> int:
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    hqir = [os.path.abspath(sys.argv[4])] if len(sys.argv) > 4 else None
    bad = 0
    with tempfile.TemporaryDirectory() as folder:
        for number in range(first, first + count):
            wrong = check(slq2d, number, Path(folder), hqir)
            if wrong:
                bad += 1
                print(f"loop {number}: {wrong}", flush=True)
    print(f"{count - bad} as they should be, {bad} not")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
