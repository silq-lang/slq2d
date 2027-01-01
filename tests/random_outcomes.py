#!/usr/bin/env python3
"""Random programs of OpenQASM that measure many qubits of a large state one after the other.

    random_outcomes.py SLQ2D FIRST COUNT          checks these programs
    random_outcomes.py SLQ2D FIRST COUNT RUNS     runs each so often, and checks how often the outcomes come as well
    random_outcomes.py show N                     prints program N

Gates make a state that has a row for nearly every number, and then the qubits are measured, all or some, in any order, each by itself or several in
a statement, with a gate or a few on others in between. Those on which nothing is done any more are measured at once, and what stays is
only amplitudes if it is large (`SLQ_DENSE_ROWS=1`, as the states here are small). What slq2d prints says the outcomes, and its state is compared with
the one that these leave (see random_qasm.py).
"""
import os, random, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random_qasm
from random_qasm import Gates, apply

H = Gates(3)
SETTINGS = [{"SLQ_DENSE_ROWS": "1", "SLQ_FULL_ROWS": "2", "SLQ_QASM_LATE": "1", "SLQ_EXACT": "0"},
            {"SLQ_DENSE_ROWS": "4", "SLQ_FULL_ROWS": "2", "SLQ_QASM_LATE": "1", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "3", "SLQ_MIX": "3"},
            {"SLQ_DENSE_ROWS": "2", "SLQ_FULL_ROWS": "2", "SLQ_HOLES": "8", "SLQ_CHECK": "1"}, {}]


class Program(random_qasm.Program):
    def __init__(self, seed):
        r = random.Random("outcomes %d" % seed)
        n = self.n = r.randrange(4, 10)
        self.steps, lines, self.bits = [], [], 0
        angle = lambda: round(r.uniform(-3, 3), 3)

        def gate(name, *on, angle=None):
            self.steps.append((name, angle, on))
            lines.append("%s%s %s;" % (name, "(%s)" % angle if angle is not None else "", ", ".join("q[%d]" % q for q in on)))

        def some(on, count):
            for _ in range(count):
                kind = r.randrange(10)
                if kind < 5 or len(on) < 2:
                    name = r.choice(["h", "ry", "rx", "ry", "rz", "t", "x"])
                    gate(name, r.choice(on), angle=angle() if name[0] == "r" else None)
                elif kind < 9 or len(on) < 3:
                    name = r.choice(["cx", "cx", "cz", "cp"])
                    gate(name, *r.sample(on, 2), angle=angle() if name == "cp" else None)
                else:
                    gate("ccx", *r.sample(on, 3))

        def measure(q):
            self.steps.append((self.bits, q))
            lines.append("c[%d] = measure q[%d];" % (self.bits, q))
            self.bits += 1

        for q in range(n):
            if r.random() < 0.9:
                gate("ry", q, angle=round(r.uniform(0.3, 2.8), 3))
        some(range(n), r.randrange(4, 30))
        left = list(range(n))
        r.shuffle(left)
        stay = r.choice([0, 0, 1, 2, 3])
        if r.random() < 0.5:
            # (As at the end of many circuits: a last gate on each qubit, and all are measured.)
            for q in left:
                gate("ry", q, angle=angle())
        while len(left) > stay:
            for _ in range(min(r.choice([1, 1, 2, 5]), len(left) - stay)):
                measure(left.pop())
            if left and r.random() < 0.6:
                some(left, r.randrange(1, 5))
        self.text = ["OPENQASM 3.0;", 'include "stdgates.inc";', "qubit[%d] q;" % n, "bit[%d] c;" % self.bits, *lines]

    def expected(self, bits):
        state, self.chance = {0: 1.0}, 1.0
        for step in self.steps:
            if len(step) == 3:
                name, angle, on = step
                state = apply(state, H.matrix(name, [] if angle is None else [angle]), list(on))
                continue
            b, q = step
            state = {s: x for s, x in state.items() if s >> q & 1 == bits[b]}
            p = sum(abs(x) ** 2 for x in state.values())
            if p < 1e-9:
                return None
            self.chance *= p
            state = {s: x / p ** 0.5 for s, x in state.items()}
        return state


def check(slq2d, seed, folder, options=(), runs=None):
    was, before = random_qasm.Program, dict(os.environ)
    random_qasm.Program = Program
    try:
        for settings in SETTINGS:
            os.environ.update(settings)
            wrong = random_qasm.check(slq2d, seed, folder, options, runs)
            for name in settings:
                os.environ.pop(name)
            os.environ.update({k: v for k, v in before.items() if k in settings})
            if wrong:
                return "%s: %s" % (settings, wrong)
    finally:
        random_qasm.Program = was
    return None


if __name__ == "__main__":
    if sys.argv[1] == "show":
        print("\n".join(Program(int(sys.argv[2])).text))
        sys.exit()
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    runs, bad = int(sys.argv[4]) if len(sys.argv) > 4 else None, 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(first, first + count):
            wrong = check(slq2d, seed, folder, (), runs)
            if wrong:
                bad += 1
                print("%d: %s" % (seed, wrong), flush=True)
    print("%d programs, %d wrong" % (count, bad))
    sys.exit(1 if bad else 0)
