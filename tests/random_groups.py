#!/usr/bin/env python3
"""Random circuits out of few kinds of gates, with their gates put together in groups and without.

    python3 tests/random_groups.py SLQ2D FIRST COUNT [GATES]

makes COUNT circuits on three to nine qubits, numbered from FIRST, of up to GATES gates (300 if it is not said): `h`, `t`, `x`
under conditions, phases and so on, where the `h` come in pairs more often than not. slq2d runs each twice, once as it always does,
with the gates put together before it starts, and once with SLQ_QASM_FUSE=0, one gate after the other. The states have to be the
same, with the phase of all of it. That takes about ten milliseconds for a circuit."""
from __future__ import annotations

import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

KINDS = [
    ["h", "t", "tdg", "cx"], ["h", "t", "tdg", "s", "sdg", "cx", "x", "cz"], ["h", "x", "cx", "ccx", "t", "tdg", "nx"],
    ["h", "ch", "cx", "ccx", "s", "t", "x", "swap"], ["h", "cp", "p", "cx", "ccx", "x3", "nx"],
    ["h", "x", "x3", "nx", "x2", "z2", "t", "tdg", "s"], ["h", "x4", "x5", "cx", "t", "tdg", "nx", "z2", "ry"],
]
ANGLES = ["pi/4", "pi/8", "0.3", "-pi/2", "1.1"]


def circuit(number: int, most: int = 300) -> str:
    r = random.Random(number)
    n, kinds, pairs = r.randint(3, 9), r.choice(KINDS), r.random() < 0.6
    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"qubit[{n}] q;"] + [f"h q[{q}];" for q in range(n) if r.random() < 0.6]
    begun: list[int] = [] # the qubits with an `h` that the second one is still to come for
    for _ in range(r.choice([20, 60, most, most])):
        gate = r.choice(kinds)
        if pairs and gate == "h":
            if begun and r.random() < 0.6:
                lines.append(f"h q[{begun.pop(r.randrange(len(begun)))}];")
            elif len(begun) < 3:
                begun.append(r.randrange(n))
                lines.append(f"h q[{begun[-1]}];")
            continue
        if gate in ("p", "ry", "cp"):
            gate = f"{gate}({r.choice(ANGLES)})"
        count = {"cx": 1, "cz": 1, "ch": 1, "swap": 1, "nx": 1, "ccx": 2, "x2": 2, "z2": 2, "x3": 3, "x4": 4, "x5": 5}.get(gate, gate.startswith("cp"))
        if count >= n:
            continue
        if gate == "nx":
            gate = "negctrl @ x"
        elif gate[-1] in "2345" and gate[0] in "xz":
            gate = "".join(r.choice(("ctrl @ ", "negctrl @ ")) for _ in range(count)) + gate[0]
        lines.append(gate + " " + ", ".join(f"q[{q}]" for q in r.sample(range(n), count + 1)) + ";")
    return "\n".join(lines) + "\n"


def check(slq2d: str, number: int, work: Path, most: int = 300) -> str | None:
    """What is wrong with a circuit, if anything."""
    (work / "c.qasm").write_text(circuit(number, most), encoding="utf-8")
    states = []
    for how in ({}, {"SLQ_QASM_FUSE": "0"}):
        r = subprocess.run([slq2d, "--run", "c.qasm", "--print-format=json-stream"], cwd=work, capture_output=True, text=True, timeout=600, env={**os.environ, **how})
        if r.returncode or r.stderr:
            return f"status {r.returncode}: {r.stderr[:300]}"
        states.append({tuple(e["basis_state"]): complex(*e["amplitude"]) for e in json.loads(r.stdout.splitlines()[-1])["entries"]})
    a, b = states
    far = max(abs(a.get(k, 0) - b.get(k, 0)) for k in {**a, **b})
    return None if far < 1e-7 else f"the states differ by {far}"


def main() -> int:
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    bad = 0
    with tempfile.TemporaryDirectory() as folder:
        for number in range(first, first + count):
            wrong = check(slq2d, number, Path(folder), int(sys.argv[4]) if len(sys.argv) > 4 else 300)
            if wrong:
                bad += 1
                print(f"circuit {number}: {wrong}", flush=True)
    print(f"{count - bad} the same, {bad} different")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
