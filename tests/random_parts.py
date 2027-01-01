#!/usr/bin/env python3
"""Random circuits on 13 to 17 qubits, whose states are full, against the same circuits without full states.

    python3 tests/random_parts.py SLQ2D FIRST COUNT
    python3 tests/random_parts.py show NUMBER

makes up COUNT circuits of OpenQASM, numbered from FIRST. The qubits of each fall into a few parts; one part after the other has gates of
some kinds, many of them, and after that there can be some gates between parts. So a pass over a full state has gates that can change places
with many others, and does: the state that is left has to be the one that sorted rows give (SLQ_FULL_ROWS=0), with one thread and
with three, and with passes on fewer qubits.
"""
import math
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import apart

SETTINGS = [{"SLQ_THREADS": "1"}, {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "1000", "SLQ_PASS_PAST": "10", "SLQ_PASS_BITS": "16"}, {"SLQ_THREADS": "1", "SLQ_PASS_BITS": "11", "SLQ_MIX": "12"}]


def circuit(number):
    rng = random.Random(f"parts {number}")
    n = rng.choice([13, 14, 15, 16, 17, 17])
    qubits = list(range(n))
    if rng.random() < 0.5:
        rng.shuffle(qubits)
    parts, left = [], qubits
    while left:
        size = min(len(left), rng.choice([2, 3, 4, 5, 6, 7, 9]))
        parts.append(left[:size])
        left = left[size:]
    angle = lambda: f"{rng.uniform(-math.pi, math.pi):.4f}"
    lines = [f"ry({rng.uniform(0.6, 2.4):.4f}) q[{k}];" for k in range(n)] + [f"cx q[{k}],q[{k + 1}];" for k in range(n - 1)]

    def gate(kind, k):
        if kind == "turn":
            return f"ry({rng.choice([2.18, -2.18, 2.0, 0.3])}) q[{k}];"
        if kind == "tilt":
            return f"rx({angle()}) q[{k}];"
        if kind == "any":
            return f"u3({angle()},{angle()},{angle()}) q[{k}];"
        if kind == "clifford":
            return rng.choice(["h", "h", "t", "s", "x", "y", "z"]) + f" q[{k}];"
        return f"u3({angle()},{angle()},{angle()}) q[{k}];" if rng.random() < 0.3 else rng.choice(["h", "h", "x"]) + f" q[{k}];"

    def two(p, q):
        which = rng.choice(["cx", "cx", "cz", "cz", "cu1", "swap", "ch", "crz"] if rng.random() < 0.3 else ["cx", "cz"])
        return f"{which}{'(' + angle() + ')' if which in ('cu1', 'crz') else ''} q[{p}],q[{q}];"

    for part in rng.sample(parts, len(parts)):
        kind = rng.choice(["turn", "turn", "tilt", "any", "clifford", "mixed"])
        layers = rng.random() < 0.3  # (all gates on one qubit first, or each with one on two after it)
        for _ in range(rng.choice([5, 10, 20, 40])):
            if layers:
                lines += [gate(kind, k) for k in part]
            for j, k in enumerate(part):
                if not layers:
                    lines.append(gate(kind, k))
                if len(part) > 1:
                    lines.append(two(k, part[(j + 1) % len(part)]))
                if len(part) > 2 and rng.random() < 0.05:
                    lines.append("ccx q[{}],q[{}],q[{}];".format(*rng.sample(part, 3)))
    for _ in range(rng.choice([0, 0, 10, 60])):
        p, q = rng.sample(range(n), 2)
        lines += [gate("any", p), two(p, q)]
    return f'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[{n}];\n' + "\n".join(lines) + "\n"


def check(slq2d, number, work):
    """What is wrong with a circuit, or None."""
    source, binary = Path(work) / "circuit.qasm", Path(work) / "circuit"
    source.write_text(circuit(number))
    built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", str(source)], text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=900, check=False)
    if built.returncode:
        return f"{number}: {built.stdout[:600]}"

    def state(settings):
        ran = subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
        return None if ran.returncode or ran.stderr else states(ran.stdout)[0]

    right = state({"SLQ_FULL_ROWS": "0", "SLQ_THREADS": "1"})
    if right is None:
        return f"{number}: no state without full ones"
    for settings in SETTINGS:
        found = state(settings)
        if found is None or (how_far := apart(right, found)) > 1e-10:
            return f"{number}, {settings}: " + ("no state" if found is None else f"another state, {how_far:.2g} apart, {len(found)} rows and not {len(right)}")
    return None


def main(slq2d, first, count):
    wrong = 0
    with tempfile.TemporaryDirectory() as work:
        for number in range(int(first), int(first) + int(count)):
            if said := check(slq2d, number, work):
                wrong += 1
                print(said, flush=True)
    print(f"{count} circuits, {wrong} wrong", flush=True)
    return 1 if wrong else 0


if __name__ == "__main__":
    if sys.argv[1] == "show":
        print(circuit(int(sys.argv[2])), end="")
    else:
        sys.exit(main(*sys.argv[1:]))
