#!/usr/bin/env python3
"""Random programs of OpenQASM that measure qubits in the middle and go on by what is found.

    random_coins.py SLQ2D FIRST COUNT          checks these programs
    random_coins.py SLQ2D FIRST COUNT RUNS     runs each so often, and checks how often the outcomes come as well
    random_coins.py show N                     prints program N

Something is computed into a qubit from others, and taken back by a measurement: `h` (or something like it) on the qubit, a measurement,
and signs if 1 is found: the right ones, or some of them, or others, at once or after more gates, in one block or in several. There
are resets, exchanges, bits that are used again or set, blocks for the other outcome, blocks in blocks, and loops. The simulator
(see random_qasm.py) follows each outcome that is not to be seen in the end, and one of the states that this leaves has to be the
one that slq2d prints.
"""
import json, math, os, random, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from random_qasm import Gates, apply

class Program:
    def __init__(self, seed):
        r = self.r = random.Random("coins %d" % seed)
        self.gates = Gates(3)
        self.n, self.bits = r.randrange(3, 8), r.randrange(1, 7)
        self.text = ["OPENQASM 3.0;", 'include "stdgates.inc";', "qubit[%d] q;" % self.n, "bit[%d] c;" % self.bits]
        # (A number that is counted stands between parts of the circuit, and each of them begins with a state that is not known.)
        self.counted = r.random() < 0.15
        if self.counted:
            self.text.insert(3, "int k = 0;")
        # ("gate", matrix, qubits), ("measure", qubit, bit), ("reset", qubit), ("set", bit, value), ("if", bits and values, steps, steps)
        self.steps = []
        self.measured = 0
        self.later = []             # what is still to be done for what was measured: the qubit, the bit, and blocks
        self.known = set()          # bits that something was measured into
        for q in range(self.n):
            if r.random() < 0.6:
                self.gate(self.text, self.steps, "", ["h"], [q])
        for _ in range(r.randrange(2, 14)):
            self.part(self.text, self.steps, "")
        while self.later:
            self.block(*r.choice(self.later))

    def gate(self, text, steps, indent, words, qubits, values=()):
        """`words`: the name of a gate, with its arguments; `values`: what the first qubits have to be."""
        name = words[0]
        args = list(words[1:])
        mods = "".join("ctrl @ " if v else "negctrl @ " for v in values)
        text.append("%s%s%s%s %s;" % (indent, mods, name, "(%s)" % ", ".join(args) if args else "", ", ".join("q[%d]" % q for q in qubits)))
        m = self.gates.modified(["ctrl" if v else "negctrl" for v in values], name, [eval(a, {"pi": math.pi}) for a in args])
        steps.append(("gate", m, list(qubits)))

    def under(self, most, but=()):
        """Conditions on some qubits: these, and what they have to be."""
        r = self.r
        free = [q for q in range(self.n) if q not in but]
        qubits = r.sample(free, min(len(free), r.randrange(1, most + 1)))
        return qubits, [r.random() < 0.7 for _ in qubits]

    def moves(self, text, steps, indent, but=()):
        """Something that only moves basis states, perhaps with a factor."""
        r = self.r
        k = r.randrange(8)
        free = [q for q in range(self.n) if q not in but]
        if k == 0:
            self.gate(text, steps, indent, ["x"], [r.choice(free)])
        elif k == 1 and len(free) > 1:
            self.gate(text, steps, indent, ["swap"], r.sample(free, 2))
        elif k == 2:
            qubits, values = self.under(2, but)
            self.gate(text, steps, indent, [r.choice(["z", "s", "t"])] if r.random() < 0.7 else ["p", "0.3"], qubits, values[1:])
        else:
            t = r.choice(free)
            qubits, values = self.under(2, [*but, t])
            self.gate(text, steps, indent, [r.choice(["x", "x", "x", "x", "y"])], [*qubits, t], values)

    def turns(self, text, steps, indent, q):
        """Something like `h`, in one gate or in several."""
        r = self.r
        for w in r.choice([[["h"]]] * 8 + [[["u2", "0", "pi"]], [["s"], ["h"]], [["x"], ["h"]], [["h"], ["x"]], [["h"], ["z"]], [["ry", "pi/2"]], [["sx"]], [["h"], ["t"]],
                                         [["rz", "pi/2"], ["sx"], ["rz", "pi/2"]], [["h"], ["h"], ["h"]], [["ry", "0.7"]], [["y"], ["h"]], [["h"], ["h"]]]):
            self.gate(text, steps, indent, w, [q])

    def measure(self, text, steps, indent, q):
        b = self.r.randrange(self.bits)
        text.append("%sc[%d] = measure q[%d];" % (indent, b, q))
        steps.append(("measure", q, b))
        self.measured += 1
        self.known.add(b)
        return b

    def back(self):
        """What is computed into a qubit from others, and taken back by a measurement."""
        r, text, steps = self.r, self.text, self.steps
        t = r.randrange(self.n)
        if r.random() < 0.8:
            text.append("reset q[%d];" % t)
            steps.append(("reset", t))
        signs = []
        for _ in range(r.choice([1, 1, 2, 2, 3])):
            qubits, values = self.under(3, [t])
            self.gate(text, steps, "", ["x"], [*qubits, t], values)
            signs.append((qubits, values))
        for _ in range(r.choice([0, 0, 0, 1, 2])):
            self.moves(text, steps, "", [t] if r.random() < 0.8 else [])
        self.turns(text, steps, "", t)
        for _ in range(r.choice([0, 0, 0, 1, 2])):
            self.moves(text, steps, "", [t] if r.random() < 0.8 else [])
        if self.measured > 7:
            return
        b = self.measure(text, steps, "", t)
        others = [q for q in range(self.n) if q != t]

        def between(often):
            """Something on the other qubits, as a rule, before the next sign."""
            while r.random() < often:
                if r.random() < 0.6:
                    self.moves(text, steps, "", [t] if r.random() < 0.8 else [])
                elif r.random() < 0.7:
                    self.turns(text, steps, "", r.choice(others))
                else:
                    qubits, values = self.under(2, [t])
                    self.gate(text, steps, "", ["h"], [qubits[-1]], []) if len(qubits) < 2 else self.gate(text, steps, "", ["h"], qubits, values[:-1])
        between(0.25)
        if r.random() < 0.2:
            del signs[r.randrange(len(signs))]
        r.shuffle(signs)
        blocks = [[]]
        turned = r.random()
        if turned < 0.8:
            blocks[0].append(None)
        for s in signs:
            if r.random() < 0.3:
                blocks.append([])
            blocks[-1].append(s)
        if turned >= 0.6:
            blocks[-1].append(None)
        if r.random() < 0.2:
            blocks.append("reset")
        self.later.append((t, b, blocks))
        while self.later and r.random() < 0.8:
            between(0.2)
            self.block(*r.choice(self.later))

    def block(self, t, b, blocks):
        """The next thing that is done if this was found to be 1."""
        r, text, steps = self.r, self.text, self.steps
        block = blocks.pop(0)
        if not blocks:
            self.later = [x for x in self.later if x[2] is not blocks]
        if block == "reset":
            text.append("reset q[%d];" % t)
            steps.append(("reset", t))
            return
        yes, inner = [], []
        for s in block:
            if r.random() < 0.05:
                self.gate(inner, yes, "  ", ["z"], [t])
            if s is None:
                self.gate(inner, yes, "  ", ["x"], [t])
                continue
            qubits, values = s
            # (A sign where the last one is 0 is one of its own, or `x` before and after.)
            if values[-1]:
                self.gate(inner, yes, "  ", ["z"], qubits, values[:-1])
            elif r.random() < 0.5:
                self.gate(inner, yes, "  ", ["z"], qubits, values[:-1])
                if len(qubits) > 1:
                    self.gate(inner, yes, "  ", ["z"], qubits[:-1], values[:-2])
                elif r.random() < 0.5:
                    self.gate(inner, yes, "  ", ["gphase", "pi"], [])
            else:
                self.gate(inner, yes, "  ", ["x"], [qubits[-1]])
                self.gate(inner, yes, "  ", ["z"], qubits, values[:-1])
                self.gate(inner, yes, "  ", ["x"], [qubits[-1]])
        text.append("if (c[%d]) {" % b)
        text.extend(inner)
        text.append("}")
        steps.append(("if", [(b, 1)], yes, []))

    def part(self, text, steps, indent, depth=0):
        r = self.r
        k = r.random()
        if k < 0.35 and not depth:
            self.back()
        elif k < 0.6 or depth and k < 0.8:
            self.moves(text, steps, indent)
        elif k < 0.68:
            q = r.randrange(self.n)
            if r.random() < 0.3:
                qubits, values = self.under(2, [q])
                self.gate(text, steps, indent, ["h"], [*qubits, q], values)
            else:
                self.turns(text, steps, indent, q)
        elif k < 0.74 and self.measured < 6:
            self.measure(text, steps, indent, r.randrange(self.n))
        elif k < 0.78:
            q = r.randrange(self.n)
            text.append("%sreset q[%d];" % (indent, q))
            steps.append(("reset", q))
        elif k < 0.79 and self.counted:
            text.append(indent + "k = k + 1;")
        elif k < 0.8:
            b, v = r.randrange(self.bits), r.randrange(2)
            text.append("%sc[%d] = %d;" % (indent, b, v))
            steps.append(("set", b, v))
        elif k < 0.95 and depth < 2:
            b, v = r.randrange(self.bits), r.randrange(2)
            tests = [(b, v)]
            how = r.choice(["c[%d] == %d" % (b, v), "c[%d]" % b if v else "!c[%d]" % b])
            if r.random() < 0.2:
                d, w = r.randrange(self.bits), r.randrange(2)
                how += " && c[%d] == %d" % (d, w)
                tests.append((d, w))
            yes, no, a, z = [], [], [], []
            for _ in range(r.randrange(1, 4)):
                self.part(a, yes, indent + "  ", depth + 1)
            if r.random() < 0.3:
                for _ in range(r.randrange(1, 3)):
                    self.part(z, no, indent + "  ", depth + 1)
            text.append("%sif (%s) {" % (indent, how))
            text.extend(a)
            text.append(indent + "}" + (" else {" if z else ""))
            if z:
                text.extend(z)
                text.append(indent + "}")
            steps.append(("if", tests, yes, no))
        elif not depth:
            # The same several times.
            count, was = r.randrange(2, 4), self.measured
            a, inner = [], []
            for _ in range(r.randrange(1, 4)):
                self.part(a, inner, "  ", 2)
            self.measured = was + count * (self.measured - was)
            text.append("for int i in [1:%d] {" % count)
            text.extend(a)
            text.append("}")
            steps.extend(inner * count)

    def last(self, steps=None, later=None):
        """Which measurements are the last thing that is written to their bit, if they are done: their outcomes are to be seen in the end."""
        if steps is None:
            self.seen, later, steps = set(), set(), self.steps
        for s in reversed(steps):
            if s[0] == "if":
                a, b = set(later), set(later)
                self.last(s[2], a)
                self.last(s[3], b)
                later |= a | b
            elif s[0] in ("measure", "set"):
                b = s[2] if s[0] == "measure" else s[1]
                if s[0] == "measure" and b not in later and not self.twice(s):
                    self.seen.add(id(s))
                later.add(b)

    def twice(self, s):
        """(In a loop one step stands for several.)"""
        def count(steps):
            return sum((x is s) + (count(x[2]) + count(x[3]) if x[0] == "if" else 0) for x in steps)
        return count(self.steps) > 1

    def ends(self, final=None):
        """Every state in the end, with the bits and the probability; or only those with these bits."""
        self.last()
        def go(work, state, bits, chance):
            # (`work`: what is still to be done, the next part last.)
            while work:
                steps, k = work.pop()
                if k == len(steps):
                    continue
                work.append((steps, k + 1))
                s = steps[k]
                if s[0] == "gate":
                    state = apply(state, s[1], s[2]) if s[2] else {b: x * s[1][0][0] for b, x in state.items()}
                elif s[0] == "set":
                    bits = bits[:s[1]] + (s[2],) + bits[s[1] + 1:]
                elif s[0] == "if":
                    work.append((s[2] if all(bits[b] == v for b, v in s[1]) else s[3], 0))
                else:
                    # (What a reset finds is not to be seen.)
                    for v in (0, 1):
                        if s[0] == "measure" and final is not None and id(s) in self.seen and final[s[2]] != v:
                            continue
                        part = {b: x for b, x in state.items() if (b >> s[1] & 1) == v}
                        p = sum(abs(x) ** 2 for x in part.values())
                        if p < 1e-12:
                            continue
                        part = {(b & ~(1 << s[1]) if s[0] == "reset" else b): x / math.sqrt(p) for b, x in part.items()}
                        yield from go(list(work), part, bits[:s[2]] + (v,) + bits[s[2] + 1:] if s[0] == "measure" else bits, chance * p)
                    return
            if final is None or tuple(bits) == tuple(final):
                yield state, bits, chance
        yield from go([(self.steps, 0)], {0: 1 + 0j}, (0,) * self.bits, 1.0)

    def compare(self, printed):
        got, bits = {}, None
        for e in printed["entries"]:
            v = e["basis_state"]
            got[sum(1 << i for i, b in enumerate(v[0]) if b)] = complex(*e["amplitude"])
            bits = tuple(int(b) for b in v[-1])
        some = False
        for want, _, _ in self.ends(bits):
            some = True
            if all(abs(want.get(k, 0) - got.get(k, 0)) < 1e-8 for k in {*want, *got}):
                return None
        return "a state that no outcomes leave, with the bits %s" % (bits,) if some else "bits that cannot be: %s" % (bits,)

    def often(self, runs):
        chances = {}
        for _, bits, p in self.ends():
            chances[bits] = chances.get(bits, 0) + p
        n, seen = len(runs), {}
        for r in runs:
            bits = tuple(int(b) for b in r["entries"][0]["basis_state"][-1])
            seen[bits] = seen.get(bits, 0) + 1
        for bits in {*chances, *seen}:
            p, k = chances.get(bits, 0), seen.get(bits, 0)
            if abs(k - n * p) > 6 * math.sqrt(n * p * abs(1 - p)) + 4 or not p:
                return "the bits %s came %d times in %d runs, their probability is %s" % (bits, k, n, p)
        return None

def check(slq2d, seed, folder, runs=1):
    """What is wrong with these runs of a program, if anything."""
    p = Program(seed)
    f = os.path.join(folder, "c%d.qasm" % seed)
    with open(f, "w") as o:
        o.write("\n".join(p.text) + "\n")
    done = subprocess.run([slq2d, f, "--print-format=json-stream", "--seed=%d" % (seed + 1), *(["--repeat=%d" % runs] if runs > 1 else [])], capture_output=True, text=True, timeout=300)
    if done.returncode or done.stderr:
        return done.stderr[:500] or "status %d" % done.returncode
    printed = [json.loads(x) for x in done.stdout.strip().split("\n")]
    for x in printed[:10]:
        wrong = p.compare(x)
        if wrong:
            return wrong
    return p.often(printed) if runs > 1 else None

if __name__ == "__main__":
    if sys.argv[1] == "show":
        print("\n".join(Program(int(sys.argv[2])).text))
        sys.exit()
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    runs = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    bad = 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(first, first + count):
            wrong = check(slq2d, seed, folder, runs)
            if wrong:
                bad += 1
                print("%d: %s" % (seed, wrong), flush=True)
    print("%d programs, %d wrong" % (count, bad))
    sys.exit(1 if bad else 0)
