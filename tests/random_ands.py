#!/usr/bin/env python3
"""Random circuits that compute into fresh qubits and back, in many ways to write that.

    python3 tests/random_ands.py SLQ2D FIRST COUNT [large]

makes COUNT circuits, numbered from FIRST: some qubits get into a superposition, and then "ands" of two to five of them (or
of what is 1 where they are 0) are computed into qubits that are 0, used for phases, for `x`, for `h` under conditions and for other
"ands", and taken back in the opposite order, and values are moved to fresh qubits and back where conditions hold. Each circuit
is written twice: with `ctrl @ … x` and `ctrl @ … swap` for these, and as `hqir --qasm` writes them with `--use-rccx` and
`--use-mbu`: with Cliffords and Ts that give the right thing up to phases that the way back undoes, or only for a qubit that is 0, and
with measurements that take back an "and". Sometimes two `h` that stand together are left out, as a compiler does it. slq2d runs the
first one gate by gate and the second one as it always does (and with SLQ_CHECK=1 in the environment, with its checks). Both have to
leave the same state, but for a phase of all of it. With `large`, there are many more fresh qubits at a time."""
from __future__ import annotations

import cmath
import functools
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

Control = tuple[int, bool] # a qubit, and whether it has to be 0


@functools.lru_cache(None)
def split(exact: int, free: int, corrected: bool) -> tuple[int, int, int]:
    """How a gate with so many conditions is best made of two with fewer: as hqir does it (`pick_rccx_n` in its src/circuit/decompose.rs)."""
    if exact + free < 2:
        return exact + free, 0, 0
    best = (1 << 64, 0, 0)
    for a in range(exact + 1):
        for b in range(free + 1):
            if not a + b or a + b == exact + free:
                continue
            left = True if exact - a else corrected
            cost = 2 * split(exact - a, free - b, False)[0] + (1 + left) * split(a, b, not left)[0]
            if cost <= best[0]:
                best = (cost, a, b)
    return best


def x(controls: list[Control], target: int) -> str:
    return "".join("negctrl @ " if zero else "ctrl @ " for _, zero in controls) + "x " + ", ".join(f"q[{q}]" for q in [*(c[0] for c in controls), target]) + ";"


def g(name: str, *qubits: int) -> str:
    return f"{name} " + ", ".join(f"q[{q}]" for q in qubits) + ";"


def relative(exact: list[Control], free: list[Control], t: int, inverse: bool, corrected: bool = False) -> list[str]:
    """`x` on t under conditions, up to phases that its inverse undoes, in Cliffords and Ts."""
    if len(exact) + len(free) < 2:
        return [x([*exact, *free], t)]
    _, a, b = split(len(exact), len(free), corrected)
    corrected = a < len(exact) or corrected
    left, right = (exact[:a], free[:b]), (exact[a:], free[b:])
    out = [g("h", t)]
    if corrected and not inverse:
        out += relative(*left, t, inverse, not corrected)
    out += [g("tdg", t), *relative(*right, t, inverse), g("t", t), *relative(*left, t, not inverse, not corrected), g("tdg", t), *relative(*right, t, not inverse), g("t", t)]
    if corrected and inverse:
        out += relative(*left, t, inverse, not corrected)
    return [*out, g("h", t)]


def fresh(a: Control, b: Control, t: int) -> list[str]:
    """The "and" of two qubits, into one that is 0: with four Ts."""
    turn = [g("x", c) for c, zero in (a, b) if zero]
    a, b = a[0], b[0]
    return [*turn, g("h", t), g("t", t), g("cx", a, t), g("cx", b, t), g("cx", t, a), g("cx", t, b), g("tdg", a), g("tdg", b), g("t", t), g("cx", t, a), g("cx", t, b), g("h", t), g("s", t), *turn]


INVERSE = {"t": "tdg", "tdg": "t", "s": "sdg", "sdg": "s"}


def back(gates: list[str]) -> list[str]:
    return [INVERSE.get(gate.split(" ", 1)[0], gate.split(" ", 1)[0]) + " " + gate.split(" ", 1)[1] for gate in reversed(gates)]


def move(controls: list[Control], a: int, b: int) -> list[str]:
    """Exchanges a and b, which is 0, where the conditions hold."""
    out = [g("h", b), g("cx", b, a), g("sdg", a), g("h", a), g("tdg", a), g("sdg", b), g("h", b), g("tdg", b)]
    if len(controls) == 1:
        out += [x(controls, a), x(controls, b)]
    else:
        out += relative(controls, [], a, False) + relative(controls, [], b, True)
    return [*out, g("t", b), g("h", b), g("s", b), g("t", a), g("h", a), g("s", a), g("cx", b, a), g("h", b)]


def without_pairs(gates: list[str]) -> list[str]:
    """Without `h` that the next gate on its qubit undoes."""
    out: list[str | None] = []
    last: dict[str, int] = {}
    for gate in gates:
        qubits = re.findall(r"q\[\d+\]", gate)
        if gate.startswith("h ") and qubits[0] in last and out[last[qubits[0]]] == gate:
            out[last.pop(qubits[0])] = None
            continue
        out.append(gate)
        for q in qubits:
            last[q] = len(out) - 1
    return [gate for gate in out if gate]


def circuit(number: int, large: bool) -> tuple[str, str]:
    rng = random.Random(f"ands {number} {large}")
    data = rng.randint(3, 6 if large else 8)
    room = rng.randint(20, 60) if large else rng.randint(2, 6)
    plain: list[str] = []
    other: list[str] = []
    bits = 0

    def both(gate: str) -> None:
        plain.append(gate)
        other.append(gate)
    for q in range(data):
        if rng.random() < 0.8:
            both(g("h", q))
        elif rng.random() < 0.5:
            both(g("x", q))
        if rng.random() < 0.5:
            both(g(rng.choice(["t", "s", "sdg"]), q))
    stack: list[tuple] = []        # what is to be taken back
    used: dict[int, int] = {}      # how many of these ask for a qubit
    unused = list(range(data, data + room))
    held: list[int] = list(range(data))

    def conditions(most: int) -> list[Control]:
        of = rng.sample(held, min(len(held), rng.randint(2 if most > 1 else 1, most)))
        return [(q, rng.random() < 0.3) for q in of]

    def use() -> None:
        kind = rng.randrange(5)
        free = [q for q in range(data) if not used.get(q)] # (what was computed stays what it is until it is taken back)
        c = conditions(3)
        if kind < 2 or not free:
            q = c.pop()
            both("".join("negctrl @ " if zero else "ctrl @ " for _, zero in c) + f"p({rng.choice(['pi/4', 'pi', '0.3', '-pi/2'])}) " + ", ".join(f"q[{k}]" for k in [*(k for k, _ in c), q[0]]) + ";")
            return
        t = rng.choice(free)
        c = [y for y in c if y[0] != t]
        if kind == 2 or not c:
            both(g(rng.choice(["h", "x", "t", "sx"]), t))
        elif kind == 3:
            both(x(c, t))
        else:
            both(x(c[:1], t).replace("x q", "h q", 1))

    def push() -> None:
        if not unused:
            return
        t = unused.pop(rng.randrange(len(unused)) if rng.random() < 0.3 else 0)
        free = [q for q in held if not used.get(q)]
        if rng.random() < (0.6 if large else 0.3) and free:
            a = rng.choice(free)
            c = [y for y in conditions(rng.choice([1, 2, 3])) if y[0] != a]
            if not c:
                unused.insert(0, t)
                return
            swap = "".join("negctrl @ " if zero else "ctrl @ " for _, zero in c) + "swap " + ", ".join(f"q[{k}]" for k in [*(k for k, _ in c), a, t]) + ";"
            plain.append(swap)
            other.extend(move(c, a, t))
            stack.append(("move", c, a, t, swap))
            used[a] = used.get(a, 0) + 1
        else:
            c = conditions(rng.choice([2, 2, 3, 4, 5]))
            how = rng.choice(["plain", "relative", "relative", "fresh", "fresh"]) if len(c) == 2 else rng.choice(["plain", "relative", "relative"])
            gates = [x(c, t)] if how == "plain" else relative(c, [], t, False) if how == "relative" else fresh(*c, t)
            plain.append(x(c, t))
            other.extend(gates)
            stack.append(("and", c, t, how, gates))
        for q, _ in c:
            used[q] = used.get(q, 0) + 1
        held.append(t)
        used[t] = used.get(t, 0)

    def pop() -> None:
        nonlocal bits
        if not stack:
            return
        top = stack[-1]
        t = top[3] if top[0] == "move" else top[2]
        if used.get(t):
            return
        stack.pop()
        if top[0] == "move":
            _, c, a, t, swap = top
            plain.append(swap)
            other.extend(back(move(c, a, t)) if rng.random() < 0.7 else [swap])
            used[a] -= 1
        else:
            _, c, t, how, gates = top
            plain.append(x(c, t))
            if how != "relative" and len(c) < 4 and rng.random() < 0.4:
                # (Found to be 1, it leaves a sign where all conditions hold.)
                *most, last = c
                sign = "".join("negctrl @ " if zero else "ctrl @ " for _, zero in most) + "z " + ", ".join(f"q[{k}]" for k in [*(k for k, _ in most), last[0]]) + ";"
                turn = f" x q[{last[0]}];" if last[1] else ""
                other.append(g("h", t))
                other.append(f"bit m{bits} = measure q[{t}];")
                other.append(f"if (m{bits}) {{ x q[{t}];{turn} {sign}{turn} }}" if rng.random() < 0.7 else f"if (m{bits}) {{{turn} {sign}{turn} }} reset q[{t}];")
                bits += 1
            else:
                other.extend(back(gates))
        for q, _ in c:
            used[q] -= 1
        held.remove(t)
        unused.insert(0, t)
    for _ in range(rng.randint(20, 60) if large else rng.randint(5, 25)):
        kind = rng.random()
        if kind < (0.55 if large and len(unused) else 0.4):
            push()
        elif kind < 0.8:
            use()
        else:
            pop()
    while stack:
        pop()
        if rng.random() < 0.2:
            use()
    if rng.random() < 0.5:
        other = without_pairs(other)
    head = f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{data + room}] q;\n'
    return head + "\n".join(plain) + "\n", head + "\n".join(other) + "\n"


def state(text: str) -> dict[str, complex] | None:
    r = {}
    for line in text.split("\n"):
        line = re.sub(r"\s", "", line)
        if not line:
            continue
        m = re.fullmatch(r"([+-]?)√([\d.e+-]+?)(?:∠(-?[\d.]+))?·\|(.*?)⟩", line)
        if not m:
            return None
        value = m[4]
        if value.startswith("("):
            value = re.match(r"\(\[[^\]]*\]", value)[0][1:] # (the bits of the measurements come after the qubits)
        r[value] = r.get(value, 0) + (-1 if m[1] == "-" else 1) * math.sqrt(float(m[2])) * cmath.exp(1j * float(m[3] or 0))
    return r


def same(a: dict[str, complex] | None, b: dict[str, complex] | None) -> bool:
    if not a or not b:
        return False
    first = max(a, key=lambda k: abs(a[k]))
    if first not in b or abs(abs(b[first]) - abs(a[first])) > 1e-3:
        return False
    phase = b[first] / a[first]
    return all(abs(a.get(k, 0) * phase - b.get(k, 0)) < 1e-3 for k in {*a, *b})


def check(slq2d: str, number: int, work: Path, large: bool = False) -> str | None:
    """What is wrong with a circuit."""
    plain, other = circuit(number, large)
    (work / "plain.qasm").write_text(plain, encoding="utf-8")
    (work / "other.qasm").write_text(other, encoding="utf-8")
    out = []
    for name, how in (("plain", {"SLQ_QASM_WAIT": "0", "SLQ_QASM_FUSE": "0"}), ("other", {})):
        r = subprocess.run([slq2d, "--run", f"{name}.qasm"], cwd=work, capture_output=True, text=True, timeout=600, env={**os.environ, **how})
        if r.returncode != 0:
            return f"{name}: status {r.returncode}: {r.stderr[-300:]}"
        out.append(state(r.stdout))
    return None if same(*out) else "different states"


def main() -> int:
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    large = "large" in sys.argv[4:]
    bad = 0
    with tempfile.TemporaryDirectory() as folder:
        for number in range(first, first + count):
            wrong = check(slq2d, number, Path(folder), large)
            if wrong:
                bad += 1
                print(f"circuit {number}: {wrong}", flush=True)
    print(f"{count - bad} the same, {bad} different")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
