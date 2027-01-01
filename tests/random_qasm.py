#!/usr/bin/env python3
"""Random programs of OpenQASM, run by slq2d and by a small simulator here.

    random_qasm.py SLQ2D FIRST COUNT                     checks these programs
    random_qasm.py SLQ2D FIRST COUNT RUNS [OPTIONS]      runs each so often, and checks how often the outcomes come
    random_qasm.py show N                                prints program N

Programs with an even number are of version 2, the others of version 3. The
simulator knows only the gates `U` and `CX` (in version 3 `U`, `gphase` and
the modifiers) and takes every other gate from its definition in the library,
as a matrix on all its qubits. What is measured goes into bits that nothing
else is written to, so what slq2d prints says which outcomes it had, and the
state is compared with the one that these outcomes leave.
"""
import cmath, json, math, os, random, subprocess, sys, tempfile

PI = math.pi

# ---- Matrices ----
def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in cols] for row in a]

def dagger(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]

def unit(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]

def on(m, where, n):
    """The matrix m on qubits `where` (the first is the lowest bit of its index) of n."""
    size, k = 1 << n, len(where)
    r = [[0j] * size for _ in range(size)]
    mask = sum(1 << w for w in where)
    for j in range(size):
        a = sum((j >> w & 1) << b for b, w in enumerate(where))
        for i in range(1 << k):
            if m[i][a]:
                r[j & ~mask | sum((i >> b & 1) << w for b, w in enumerate(where))][j] = m[i][a]
    return r

def controlled(m, values):
    """Under conditions on qubits that come first: `values` says what each has to be."""
    c, n = len(values), len(m)
    want = sum(v << b for b, v in enumerate(values))
    r = unit(n << c)
    for i in range(n):
        for j in range(n):
            r[i << c | want][j << c | want] = m[i][j]
    return r

def power(m, k):
    if k == int(k):
        if k < 0:
            m, k = dagger(m), -k
        r = unit(len(m))
        for _ in range(int(k)):
            r = mul(m, r)
        return r
    if len(m) == 1:
        return [[cmath.exp(1j * principal(m[0][0]) * k)]]
    assert len(m) == 2, "only a gate on one qubit has other powers"
    (a, b), (c, d) = m
    s, q = (a + d) / 2, cmath.sqrt(((a - d) / 2) ** 2 + b * c)
    if abs(q) < 1e-9:
        return [[cmath.exp(1j * principal(s) * k), 0], [0, cmath.exp(1j * principal(s) * k)]]
    x, y = s + q, s - q
    fx, fy = cmath.exp(1j * principal(x) * k), cmath.exp(1j * principal(y) * k)
    return [[((m[i][j] - y * (i == j)) * fx - (m[i][j] - x * (i == j)) * fy) / (x - y) for j in range(2)] for i in range(2)]

def principal(z):
    t = cmath.phase(z)
    return PI if t < -PI + 1e-9 else 0.0 if abs(t) < 1e-12 else t

def u2(t, p, l):
    return [[complex(math.cos(t / 2)), -cmath.exp(1j * l) * math.sin(t / 2)],
            [cmath.exp(1j * p) * math.sin(t / 2), cmath.exp(1j * (p + l)) * math.cos(t / 2)]]

def u3(t, p, l):
    e = cmath.exp(1j * t)
    return [[(1 + e) / 2, -1j * cmath.exp(1j * l) * (1 - e) / 2], [1j * cmath.exp(1j * p) * (1 - e) / 2, cmath.exp(1j * (p + l)) * (1 + e) / 2]]

# ---- The libraries ----
# Name, arguments, qubits, definition: gates as `modifiers name(arguments) qubits`.
TWO = """
u3(t,p,l) q: U(t,p,l) q
u2(p,l) q: U(pi/2,p,l) q
u1(l) q: U(0,0,l) q
u0(g) q: U(0,0,0) q
u(t,p,l) q: U(t,p,l) q
p(l) q: U(0,0,l) q
cx c t: CX c t
id a: U(0,0,0) a
x a: U(pi,0,pi) a
y a: U(pi,pi/2,pi/2) a
z a: u1(pi) a
h a: u2(0,pi) a
s a: u1(pi/2) a
sdg a: u1(-pi/2) a
t a: u1(pi/4) a
tdg a: u1(-pi/4) a
rx(t) a: u3(t,-pi/2,pi/2) a
ry(t) a: u3(t,0,0) a
rz(f) a: u1(f) a
sx a: sdg a; h a; sdg a
sxdg a: s a; h a; s a
cz a b: h b; cx a b; h b
cy a b: sdg b; cx a b; s b
swap a b: cx a b; cx b a; cx a b
ch a b: h b; sdg b; cx a b; h b; t b; cx a b; t b; h b; s b; x b; s a
ccx a b c: h c; cx b c; tdg c; cx a c; t c; cx b c; tdg c; cx a c; t b; t c; h c; cx a b; t a; tdg b; cx a b
cswap a b c: cx c b; ccx a b c; cx c b
crx(l) a b: u1(pi/2) b; cx a b; u3(-l/2,0,0) b; cx a b; u3(l/2,-pi/2,0) b
cry(l) a b: ry(l/2) b; cx a b; ry(-l/2) b; cx a b
crz(l) a b: rz(l/2) b; cx a b; rz(-l/2) b; cx a b
cu1(l) a b: u1(l/2) a; cx a b; u1(-l/2) b; cx a b; u1(l/2) b
cp(l) a b: cu1(l) a b
cu3(t,p,l) c a: u1((l+p)/2) c; u1((l-p)/2) a; cx c a; u3(-t/2,0,-(p+l)/2) a; cx c a; u3(t/2,p,0) a
csx a b: h b; cu1(pi/2) a b; h b
cu(t,p,l,g) c a: p(g) c; cu3(t,p,l) c a
rxx(t) a b: u3(pi/2,t,0) a; h b; cx a b; u1(-t) b; cx a b; h b; u2(-pi,pi-t) a
rzz(t) a b: cx a b; u1(t) b; cx a b
rccx a b c: u2(0,pi) c; u1(pi/4) c; cx b c; u1(-pi/4) c; cx a c; u1(pi/4) c; cx b c; u1(-pi/4) c; u2(0,pi) c
rc3x a b c d: u2(0,pi) d; u1(pi/4) d; cx c d; u1(-pi/4) d; u2(0,pi) d; cx a d; u1(pi/4) d; cx b d; u1(-pi/4) d; cx a d; u1(pi/4) d; cx b d; u1(-pi/4) d; u2(0,pi) d; u1(pi/4) d; cx c d; u1(-pi/4) d; u2(0,pi) d
c3x a b c d: h d; cu1(pi/4) a d; cx a b; cu1(-pi/4) b d; cx a b; cu1(pi/4) b d; cx b c; cu1(-pi/4) c d; cx a c; cu1(pi/4) c d; cx b c; cu1(-pi/4) c d; cx a c; cu1(pi/4) c d; h d
c3sqrtx a b c d: h d; cu1(pi/8) a d; cx a b; cu1(-pi/8) b d; cx a b; cu1(pi/8) b d; cx b c; cu1(-pi/8) c d; cx a c; cu1(pi/8) c d; cx b c; cu1(-pi/8) c d; cx a c; cu1(pi/8) c d; h d
c4x a b c d e: h e; cu1(pi/2) d e; h e; c3x a b c d; h e; cu1(-pi/2) d e; h e; c3x a b c d; c3sqrtx a b c e
"""
THREE = """
p(l) a: ctrl @ gphase(l) a
x a: U(pi,0,pi) a; gphase(-pi/2)
y a: U(pi,pi/2,pi/2) a; gphase(-pi/2)
z a: p(pi) a
h a: U(pi/2,0,pi) a; gphase(-pi/4)
s a: pow(0.5) @ z a
sdg a: inv @ pow(0.5) @ z a
t a: pow(0.5) @ s a
tdg a: inv @ pow(0.5) @ s a
sx a: pow(0.5) @ x a
rx(t) a: U(t,-pi/2,pi/2) a; gphase(-t/2)
ry(t) a: U(t,0,0) a; gphase(-t/2)
rz(l) a: gphase(-l/2); U(0,0,l) a
cx a b: ctrl @ x a b
cy a b: ctrl @ y a b
cz a b: ctrl @ z a b
cp(l) a b: ctrl @ p(l) a b
crx(t) a b: ctrl @ rx(t) a b
cry(t) a b: ctrl @ ry(t) a b
crz(t) a b: ctrl @ rz(t) a b
ch a b: ctrl @ h a b
swap a b: cx a b; cx b a; cx a b
ccx a b c: ctrl @ ctrl @ x a b c
cswap a b c: ctrl @ swap a b c
cu(t,f,l,g) a b: p(g-t/2) a; ctrl @ U(t,f,l) a b
CX a b: ctrl @ x a b
phase(l) q: U(0,0,l) q
cphase(l) a b: ctrl @ phase(l) a b
id a: U(0,0,0) a
u1(l) q: U(0,0,l) q
u2(f,l) q: gphase(-(f+l+pi/2)/2); U(pi/2,f,l) q
u3(t,f,l) q: gphase(-(f+l+t)/2); U(t,f,l) q
"""

class Gates:
    """Gates by name, as matrices: `ctrl`, `negctrl`, `inv` and `pow` before the name of one."""
    def __init__(self, version):
        self.version, self.of, self.made = version, {}, {}
        for l in (TWO if version == 2 else THREE).strip().split("\n"):
            head, body = l.split(": ", 1)
            self.define(head, body)

    def define(self, head, body):
        name, _, rest = head.partition("(") if "(" in head.split(" ")[0] else (head.split(" ")[0], "", "")
        if rest:
            args, qubits = rest.split(")")
            args, qubits = args.split(","), qubits.split()
        else:
            args, qubits = [], head.split()[1:]
        self.of[name] = (args, qubits, [self.call(s) for s in body.split("; ") if s])

    @staticmethod
    def call(s):
        *mods, g = s.split(" @ ")
        k = g.find("(")
        if k >= 0 and k < (g + " ").find(" "):
            depth, e = 0, k
            while True:
                depth += (g[e] == "(") - (g[e] == ")")
                if not depth:
                    break
                e += 1
            name, args, qubits = g[:k], split(g[k + 1:e]), g[e + 1:].split()
        else:
            name, args, qubits = g.split(" ")[0], [], g.split(" ")[1:]
        return mods, name, args, qubits

    def shape(self, name):
        if name == "U":
            return 3, 1
        if name == "gphase":
            return 1, 0
        if name == "CX" and self.version == 2:
            return 0, 2
        a, q, _ = self.of[name]
        return len(a), len(q)

    def matrix(self, name, args):
        key = name, tuple(args)
        if key in self.made:
            return self.made[key]
        if name == "U":
            r = (u2 if self.version == 2 else u3)(*args)
        elif name == "gphase":
            r = [[cmath.exp(1j * args[0])]]
        elif name == "CX" and self.version == 2:
            r = controlled([[0j, 1 + 0j], [1 + 0j, 0j]], [1])
        else:
            names, qubits, body = self.of[name]
            known = dict(zip(names, args))
            r = unit(1 << len(qubits))
            for mods, g, a, q in body:
                m = self.modified(mods, g, [value(x, known) for x in a])
                r = mul(on(m, [qubits.index(x) for x in q], len(qubits)), r)
        if len(self.made) < 5000:
            self.made[key] = r
        return r

    def modified(self, mods, name, args):
        m = self.matrix(name, args)
        for x in reversed(mods):
            if x == "inv":
                m = dagger(m)
            elif x.startswith("pow"):
                m = power(m, value(x[4:-1], {}))
            else:
                n = int(x[x.index("(") + 1:-1]) if "(" in x else 1
                m = controlled(m, [0 if x.startswith("neg") else 1] * n)
        return m

def split(s):
    r, depth, last = [], 0, 0
    for k, c in enumerate(s):
        depth += (c == "(") - (c == ")")
        if c == "," and not depth:
            r.append(s[last:k])
            last = k + 1
    return r + [s[last:]]

def value(e, known):
    return eval(e.replace("^", "**").replace("π", "pi"), {"__builtins__": {}}, dict(known, pi=PI, sin=math.sin, cos=math.cos, exp=math.exp, sqrt=math.sqrt, ln=math.log))

def apply(state, m, where):
    """The matrix m on qubits `where` of a state, a dict from the numbers of basis states to amplitudes."""
    mask = sum(1 << w for w in where)
    r = {}
    for s, x in state.items():
        a = sum((s >> w & 1) << b for b, w in enumerate(where))
        for i, row in enumerate(m):
            if row[a]:
                t = s & ~mask | sum((i >> b & 1) << w for b, w in enumerate(where))
                r[t] = r.get(t, 0) + row[a] * x
    return {s: x for s, x in r.items() if abs(x) > 1e-14}

# ---- Programs ----
class Program:
    def __init__(self, seed):
        r = self.r = random.Random(seed)
        self.version = v = 2 + seed % 2
        self.gates = Gates(v)
        self.text = ['OPENQASM %d.0;' % v, 'include "%s";' % ("qelib1.inc" if v == 2 else "stdgates.inc")]
        # (Every tenth is a long one.)
        self.n = n = r.randrange(4, 9) if seed % 10 > 7 else r.randrange(1, 7)
        # (And every third has only gates that programs are made of that a machine can run.)
        self.few = r.choice([("h", "t", "tdg", "cx"), ("h", "cx", "ccx", "x", "s", "rz"), ("u1", "u2", "u3", "cx"), ("cx", "ccx", "x", "swap", "cz", "h")]) if seed % 6 in (2, 5) else None
        self.steps = []        # ("gate", matrix, qubits), ("measure", qubit, bit), ("if", bits, value, steps, steps)
        self.own = []
        for k in range(r.choice([0, 0, 1, 2])):
            self.define("own%d" % k)
        k = r.randrange(1, n) if n > 1 and r.random() < 0.4 else n
        self.regs = [("q", 0, k)] + ([("w", k, n - k)] if k < n else [])
        for a, _, m in self.regs:
            self.text.append("qreg %s[%d];" % (a, m) if v == 2 else "qubit[%d] %s;" % (m, a))
        self.qubit = {q: "%s[%d]" % (a, q - f) for a, f, m in self.regs for q in range(f, f + m)}
        self.bits = r.randrange(1, 7)
        self.text.append("creg c[%d];" % self.bits if v == 2 else "bit[%d] c;" % self.bits)
        self.used = 0
        # (And some measure only at their end.)
        self.last = seed % 7 in (3, 4)
        for _ in range(r.randrange(100, 300) if seed % 10 > 7 else r.randrange(1, 25)):
            self.step(self.text, self.steps, "")
        if self.last:
            for q in r.sample(range(n), min(n, r.randrange(1, self.bits + 1))):
                self.steps.append(("measure", q, self.used))
                self.text.append("measure %s -> c[%d];" % (self.qubit[q], self.used))
                self.used += 1
        if v == 2 and r.random() < 0.2:
            self.text.append("barrier q;")

    def angle(self):
        r, two = self.r, self.version == 2
        return r.choice([
            lambda: "pi/%d" % r.choice([2, 4, 8, 3]), lambda: "-pi/%d" % r.choice([2, 4, 8]), lambda: "%d*pi/4" % r.randrange(-8, 9),
            lambda: repr(round(r.uniform(-7, 7), 3)), lambda: "sin(%s)+0.5" % repr(round(r.uniform(-3, 3), 2)),
            lambda: "2%s%d*0.3" % ("^" if two else "**", r.randrange(0, 3)), lambda: "(%d+0.5)/(2.0+%d)" % (r.randrange(-3, 4), r.randrange(4))])()

    def pick(self, most, angle):
        """A gate on at most `most` qubits: its modifiers, name, arguments, and how many qubits it is on."""
        r, g = self.r, self.gates
        names = [x for x in list(g.of) + ["U"] + (["CX"] if self.version == 2 else ["gphase"]) if g.shape(x)[1] <= most]
        if self.few:
            names = [x for x in names if x in self.few]
        own = [x for x in self.own if g.shape(x)[1] <= most]
        name = r.choice(own) if own and r.random() < 0.3 else r.choice(names)
        params, qubits = g.shape(name)
        mods, more = [], 0
        if self.version == 3:
            whole = qubits > 1 or name in self.own
            for _ in range(r.choice([0, 0, 0, 1, 1, 2, 3])):
                k = r.randrange(5)
                if k == 0:
                    mods.append("inv")
                elif k == 1:
                    # (Of a gate under conditions, and of one that is several, only whole powers.)
                    mods.append("pow(%s)" % (r.choice(["2", "3", "-1", "-2", "0"]) if whole or more else r.choice(["2", "-1", "0.5", "-0.25", "1/3.0"])))
                elif qubits + more < most:
                    m = r.randrange(1, min(2, most - qubits - more) + 1)
                    mods.append(r.choice(["ctrl", "negctrl"]) + ("(%d)" % m if m > 1 or r.random() < 0.2 else ""))
                    more += m
        # (What a power is of is one that is known not to be under conditions: those stand before it.)
        first = [x for x in mods if "ctrl" in x]
        mods = first + [x for x in mods if "ctrl" not in x]
        if qubits + more == 0:
            more, mods = 1, ["ctrl"] + mods
        return mods, name, [angle() for _ in range(params)], qubits + more

    @staticmethod
    def written(mods, name, args, qubits):
        return "%s%s%s %s;" % ("".join(m + " @ " for m in mods), name, "(%s)" % ", ".join(args) if args else "", ", ".join(qubits))

    def define(self, name):
        r = self.r
        m, ps = r.randrange(1, min(self.n, 3) + 1), r.randrange(0, 3)
        def angle():
            if ps and r.random() < 0.7:
                return r.choice(["a%d", "-a%d/2", "a%d+pi/2", "2*a%d", "cos(a%d)"]) % r.randrange(ps)
            return self.angle()
        body, lines = [], []
        for _ in range(r.randrange(1, 6)):
            mods, g, args, k = self.pick(m, angle)
            q = ["b%d" % x for x in r.sample(range(m), k)]
            body.append((mods, g, args, q))
            lines.append("  " + self.written(mods, g, args, q))
        params, qubits = ["a%d" % i for i in range(ps)], ["b%d" % i for i in range(m)]
        self.text += ["gate %s%s %s {" % (name, "(%s)" % ", ".join(params) if ps else "", ", ".join(qubits))] + lines + ["}"]
        self.gates.of[name] = (params, qubits, body)
        self.own.append(name)

    def step(self, text, steps, indent, plain=False):
        r = self.r
        k = r.random()
        if k < 0.08 and self.used < self.bits and not plain and not self.last:
            q, c = r.randrange(self.n), self.used
            self.used += 1
            steps.append(("measure", q, c))
            text.append(indent + ("measure %s -> c[%d];" % (self.qubit[q], c) if self.version == 2 or r.random() < 0.5 else "c[%d] = measure %s;" % (c, self.qubit[q])))
            if r.random() < 0.3:
                steps.append(("reset", q))
                text.append(indent + "reset %s;" % self.qubit[q])
            return
        if k < 0.16 and self.used:
            # Under a condition on what was measured.
            yes, no, ty, tn = [], [], [], []
            if self.version == 2:
                v = r.randrange(1 << self.used)
                self.step(ty, yes, "", True)
                text.append("if(c==%d) %s" % (v, ty[0]))
                steps.append(("if", [(b, v >> b & 1) for b in range(self.bits)], False, yes, no))
                return
            b, v, other = r.randrange(self.used), r.randrange(2), r.random() < 0.3
            for _ in range(r.randrange(1, 4)):
                self.step(ty, yes, indent + "  ", True)
            if r.random() < 0.5:
                for _ in range(r.randrange(1, 3)):
                    self.step(tn, no, indent + "  ", True)
            how = r.choice(["c[%d] == %d" % (b, v), "c[%d] != %d" % (b, 1 - v), "c[%d]" % b if v else "!c[%d]" % b])
            tests = [(b, v)]
            if other:
                d, w = r.randrange(self.used), r.randrange(2)
                how += " && c[%d] == %d" % (d, w)
                tests.append((d, w))
            text.append(indent + "if (%s) {" % how)
            text.extend(ty)
            text.append(indent + "}" + (" else {" if tn else ""))
            if tn:
                text.extend(tn)
                text.append(indent + "}")
            steps.append(("if", tests, False, yes, no))
            return
        if k < 0.22 and self.version == 3 and self.n > 1 and not plain:
            # The same gate on one pair of neighbours after the other.
            a, f, m = r.choice(self.regs)
            if m > 1:
                by = r.choice([1, 1, 2])
                g = r.choice(["cx", "cz", "swap", "ch"])
                text.append(indent + "for int i in [0:%s%d] { %s %s[i], %s[i + 1]; }" % ("" if by == 1 else "2:", m - 2, g, a, a))
                for i in range(0, m - 1, by):
                    steps.append(("gate", self.gates.matrix(g, []), [f + i, f + i + 1]))
                return
        mods, name, args, k = self.pick(self.n, self.angle)
        m = self.gates.modified(mods, name, [value(x, {}) for x in args])
        a, f, size = r.choice(self.regs)
        if k == 1 and r.random() < 0.2:
            text.append(indent + self.written(mods, name, args, [a]))
            steps.extend(("gate", m, [q]) for q in range(f, f + size))
            return
        if k == 2 and len(self.regs) == 2 and self.regs[0][2] == self.regs[1][2] and r.random() < 0.4:
            text.append(indent + self.written(mods, name, args, ["w", "q"]))
            steps.extend(("gate", m, [self.regs[1][1] + j, j]) for j in range(size))
            return
        q = r.sample(range(self.n), k)
        text.append(indent + self.written(mods, name, args, [self.qubit[x] for x in q]))
        steps.append(("gate", m, q))

    def run(self, steps, state, bits):
        for s in steps:
            if s[0] == "gate":
                state = apply(state, s[1], s[2])
            elif s[0] == "measure":
                state = {b: x for b, x in state.items() if (b >> s[1] & 1) == bits[s[2]]}
                norm = math.sqrt(sum(abs(x) ** 2 for x in state.values()))
                if norm < 1e-7:
                    return None
                state = {b: x / norm for b, x in state.items()}
                self.chance *= norm ** 2
                self.seen.add(s[2])
            elif s[0] == "reset":
                state = {b & ~(1 << s[1]): x for b, x in state.items()}
            else:
                # (A bit that nothing was measured into yet is 0.)
                holds = all((bits[b] if b in self.seen else 0) == v for b, v in s[1])
                state = self.run(s[3] if holds else s[4], state, bits)
                if state is None:
                    return None
        return state

    def expected(self, bits):
        """The state where these are the outcomes, or None; `chance` is their probability then."""
        self.seen, self.chance = set(), 1.0
        return self.run(self.steps, {0: 1 + 0j}, bits)

    def compare(self, printed):
        entries = json.loads(printed.strip().split("\n")[-1])["entries"]
        got, bits = {}, None
        for e in entries:
            v = e["basis_state"]
            q = sum(v[:-1], [])
            got[sum(1 << i for i, b in enumerate(q) if b)] = complex(*e["amplitude"])
            bits = [int(b) for b in v[-1]]
        want = self.expected(bits)
        if want is None:
            return "outcomes that cannot be: %s" % bits
        for k in set(want) | set(got):
            if abs(want.get(k, 0) - got.get(k, 0)) > 1e-9:
                return "the amplitude of %s is %s, not %s" % ("".join(str(k >> i & 1) for i in range(self.n)), got.get(k, 0), want.get(k, 0))
        return None

    def compare_often(self, printed):
        """Whether the outcomes of many runs come as often as they should."""
        runs = [json.loads(x) for x in printed.strip().split("\n")]
        often = {}
        for r in runs:
            v = r["entries"][0]["basis_state"]
            bits = tuple(int(b) for b in (v[-1] if isinstance(v[-1], list) else v))  # (with `--bits` they are all there is)
            often[bits] = often.get(bits, 0) + 1
        n, left = len(runs), 1.0
        for bits, k in often.items():
            if self.expected(bits) is None:
                return "outcomes that cannot be: %s" % (bits,)
            p = self.chance
            left -= p
            if abs(k - n * p) > 6 * math.sqrt(n * p * abs(1 - p)) + 4:
                return "the outcomes %s came %d times in %d runs, their probability is %s" % (bits, k, n, p)
        # (Of many outcomes some do not come: one of a probability p with (1-p)^n, which times p is less than 1/(e·n).)
        if left > (25 + 2 ** len(bits) / 2) / n:
            return "outcomes with a probability of %s together were not among those of %d runs" % (left, n)
        return None

def check(slq2d, seed, folder, options=(), runs=None):
    """What is wrong with one run of the program, or with the outcomes of so many, if anything."""
    p = Program(seed)
    f = os.path.join(folder, "r%d.qasm" % seed)
    with open(f, "w") as o:
        o.write("\n".join(p.text) + "\n")
    if runs:
        options = [*options, "--repeat=%d" % runs]
    done = subprocess.run([slq2d, f, "--print-format=json-stream", "--seed=%d" % seed, *options], capture_output=True, text=True, timeout=300)
    if done.returncode or done.stderr:
        return done.stderr[:500] or "status %d" % done.returncode
    return p.compare_often(done.stdout) if runs else p.compare(done.stdout)

if __name__ == "__main__":
    if sys.argv[1] == "show":
        print("\n".join(Program(int(sys.argv[2])).text))
        sys.exit()
    slq2d, first, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    runs, options = int(sys.argv[4]) if len(sys.argv) > 4 else None, sys.argv[5:]
    bad = 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(first, first + count):
            wrong = check(slq2d, seed, folder, options, runs)
            if wrong:
                bad += 1
                print("%d: %s" % (seed, wrong), flush=True)
    print("%d programs, %d wrong" % (count, bad))
    sys.exit(1 if bad else 0)
