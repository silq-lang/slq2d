#!/usr/bin/env python3
"""Random statements on vectors of small numbers, and of vectors of bits, in superposition.

    python3 tests/random_vectors.py SILQ SLQ2D FIRST COUNT [SIZE]
    python3 tests/random_vectors.py show NUMBER [SIZE]

makes up COUNT programs, numbered from FIRST. Each has one or two vectors such as `uint[2]^4`, `int[3]^2`, `(𝔹^2)^3` or
`(uint[2]^2)^2`, which slq2d has in one word, a qubit or two and a small number, and statements that read and write
components and bits of components: at indices that are written out, that a loop counts, that a table has or that
a variable in superposition says, in the blocks of conditions on them, as whole vectors, slices and patterns, in functions,
with values that are there for a while, and with gates and phases between them. Now and then an index is out of range, also
where no basis state gets. slq2d has to end in the state that the simulator ends in, or to fail as it does: when no gate
waits and no state is spread out, when they do in all kinds of ways, on one thread and on several, and with a column for
each component (SLQ2D_LANES=0). With a SIZE of more than 10 the simulator is not asked.
"""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import LARGE, SMALL, apart


class Vectors:
    def __init__(self, rng, size):
        self.rng, self.size = rng, size
        kind = rng.choice(["uint", "uint", "uint", "int", "int", "bits", "nested"])
        self.kind = kind
        self.k = rng.randint(1, 3) if kind == "uint" else rng.randint(2, 3) if kind == "int" else 2 if kind == "nested" else rng.randint(2, 3)
        width = 2 * self.k if kind == "nested" else self.k
        self.n = rng.randint(2, max(2, min(5, (size - 2) // width))) if size <= 10 else rng.randint(2, max(2, (size - 3) // width))
        self.part = {"uint": f"uint[{self.k}]", "int": f"int[{self.k}]", "bits": f"𝔹^{self.k}", "nested": f"uint[{self.k}]^2"}[kind]
        # (Now and then with wide numbers, which fill a word or need two, and few qubits in superposition.)
        self.wide = size <= 10 and rng.random() < 0.3
        self.turns = 10  # so many gates that make more basis states are left then
        if self.wide:
            self.n = rng.choice([2, 2, 3, 4, 5, 8])
            self.k = width = max(2, rng.choice([64, 64, 63, 60, 48, 40, 80, 96]) // (self.n * (2 if kind == "nested" else 1)))
            self.part = {"uint": f"uint[{self.k}]", "int": f"int[{self.k}]", "bits": f"𝔹^{self.k}", "nested": f"uint[{self.k}]^2"}[kind]
        self.type = f"({self.part})^{self.n}"
        self.m = 2 if kind == "nested" else 1  # numbers in a component
        room = size - self.n * width if not self.wide else rng.choice([0, 1, 3, self.n * width + 3])
        self.two = room >= self.n * width + 1 and rng.random() < 0.6
        room -= self.n * width if self.two else 0
        self.c = room > 0
        room -= self.c
        self.w = min(room, 2) if room > 0 and rng.random() < 0.7 else 0  # a number that can say which component
        self.names = ["x", "y"][: 2 if self.two else 1]
        self.numbers = kind != "bits"
        self.table = [rng.randrange(self.n) for _ in range(rng.randint(2, 4))]
        self.made = 0
        self.lines = [f"{v}:={self.start()};" for v in self.names]
        if self.c:
            self.lines.append("c:=0:𝔹;")
        if self.w:
            self.lines.append(f"j:=0:uint[{self.w}];")
        self.lines.append(f"t:=[{','.join(map(str, self.table))}]:!ℕ[];")
        for v in self.names:
            for i in range(self.n):
                for b in range(self.k):
                    if rng.random() < (0.4 if not self.wide else 1.2 / self.k if b < self.k - 1 else 0.4):
                        self.lines.append(self.turned(self.bit(f"{v}[{i}]", b)))
        if self.c and rng.random() < 0.7:
            self.lines.append("c:=H(c);")
        for b in range(self.w):
            if rng.random() < 0.7:
                self.lines.append(f"j[{b}]:=H(j[{b}]);")
        for _ in range(rng.randint(3, 9) if size <= 10 else rng.randint(6, 16)):
            self.lines.append(rng.choice([self.change, self.change, self.change, self.loop, self.loop, self.gate, self.gate, self.phase,
                                          self.phase, self.under, self.under, self.while_, self.looked, self.whole, self.whole])())
        if rng.random() < 0.05:
            self.lines.append(self.beyond())

    def helpers(self):
        return f"""def like(const v:{self.type})lifted:{self.type}{{ return v; }}
def first(const v:{self.type})lifted:𝔹{{ return {self.bit('v[0]', 0)}∧{self.bit(f'v[{self.n - 1}]', self.k - 1)}; }}
def turnedRound(v:{self.type}):{self.type}{{ (v[0],v[{self.n - 1}]):=(v[{self.n - 1}],v[0]); return v; }}
def ends({','.join(f'const a{i}:{self.part}' for i in range(self.n))})lifted:𝔹{{ return {self.bit('a0', self.k - 1)}⊕{self.bit(f'a{self.n - 1}', 0)}; }}
def dealt({','.join(f'a{i}:{self.part}' for i in range(self.n))}){{ return ({','.join(f'a{(i + 1) % self.n}' for i in range(self.n))}); }}
"""

    def text(self):
        body = "\n\t".join(self.lines)
        given = self.names + ["c"] * self.c + ["j"] * bool(self.w)
        return f"{self.helpers()}def main(){{\n\t{body}\n\treturn ({','.join(given)},0);\n}}\n"

    def number(self):
        """A number that is written out."""
        low = -(1 << self.k - 1) if self.kind == "int" else 0
        return self.rng.randint(low, low + (1 << self.k) - 1)

    def constant(self):
        """A component that is written out."""
        if self.kind == "bits":
            return f"([{','.join(str(self.rng.randrange(2)) for _ in range(self.k))}]:!𝔹^{self.k})"
        if self.kind == "nested":
            return f"([{self.number()},{self.number()}]:!uint[{self.k}]^2)"
        return f"({self.number()}:!{self.part})"

    def start(self):
        rng = self.rng
        if rng.random() < 0.5:
            return f"vector({self.n},{self.constant()}) as {self.type}"
        return f"[{','.join(f'{self.constant()} as {self.part}' for _ in range(self.n))}] as {self.type}"

    def bit(self, component, b, inside=None):
        """A bit of a component."""
        if self.kind == "nested":
            return f"{component}[{self.rng.randrange(2) if inside is None else inside}][{b}]"
        return f"{component}[{b}]"

    def turned(self, place, times=1):
        g = self.rng.choice(["H(%s)", "H(%s)", "rotY(0.7,%s)", "X(%s)"])
        if self.wide and not g.startswith("X"):
            if self.turns < times:
                g = "X(%s)"
            else:
                self.turns -= times
        return f"{place}:={g % place};"

    def index(self, i):
        """The same index, written in one of several ways."""
        rng = self.rng
        ways = [str(i)] * 6 + [f"{i + 1}-1", f"x.length-{self.n - i}"]
        if i in self.table:
            ways.append(f"t[{self.table.index(i)}]")
        return rng.choice(ways) if rng.random() < 0.5 else str(i)

    def places(self, count):
        """Different components, of any of the vectors."""
        rng = self.rng
        every = [(v, i) for v in self.names for i in range(self.n)]
        chosen = rng.sample(every, min(count, len(every)))
        return [f"{v}[{i}]" if rng.random() < 0.9 else f"{v}[{self.index(i)}]" for v, i in chosen]

    def numbers_(self, component):
        """The number that a component is, or one of those in it."""
        return f"{component}[{self.rng.randrange(2)}]" if self.kind == "nested" else component

    def truth(self, at):
        """A truth value of components."""
        rng = self.rng
        a, *rest = at
        b = rest[0] if rest else a
        one, two = self.bit(a, rng.randrange(self.k)), self.bit(b, rng.randrange(self.k))
        ways = [one, one, f"¬{one}", f"{one}∧{two}", f"{one}∨¬{two}", f"({one}⊕{two})"]
        if rest:
            ways += [f"{a}={b}", f"{a}≠{b}", f"{a}={self.constant()}"]
            if self.numbers:
                x, y = self.numbers_(a), self.numbers_(b)
                ways += [f"{x}<{y}", f"{x}≤{y}", f"{x}={self.number()}", f"{x}+{y}>{self.number()}", f"({x}⊕{y})={self.number()}"]
        if self.c:
            ways += ["c", f"{one}∧c"]
        return rng.choice(ways)

    def change(self, at=None):
        """A statement that changes a component."""
        rng = self.rng
        a, *others = at or self.places(3)
        b = others[0] if others else None
        bit = self.bit(a, rng.randrange(self.k))
        ways = [f"{bit}:=X({bit});"]
        if self.numbers:
            x = self.numbers_(a)
            ways += [f"{x}{rng.choice(['+', '-', '⊕'])}={self.number()};"] * 2
        if b:
            cond = self.truth(others)
            ways += [f"({a},{b}):=({b},{a});", f"{bit}⊕={self.bit(b, rng.randrange(self.k))};", f"if {cond} {{ {bit}:=X({bit}); }}"]
            if self.numbers:
                y = self.numbers_(b)
                ways += [f"{x}{rng.choice(['+', '-', '⊕'])}={y};"] * 3 + [f"if {cond} {{ {x}+={self.number()}; }}", f"if {cond} {{ {x}-=1; }} else {{ {x}⊕=1; }}"]
        if self.c:
            ways.append(f"c⊕={bit};")
        return rng.choice(ways)

    def loop(self):
        rng, n, v = self.rng, self.n, self.rng.choice(self.names)
        i, j = ("i+1", "i") if rng.random() < 0.5 else ("i", "i+1")
        b = rng.randrange(self.k)
        a, z = f"{v}[{i}]", f"{v}[{j}]"
        all_ = [f"for b in 0..{self.k}{{ {self.turned(self.bit(f'{v}[i]', 'b', 0), n * self.k)} }}", f"{self.turned(self.bit(f'{v}[i]', b), n)}", f"if {self.bit(f'{v}[i]', b)} {{ phase(0.3·(i+1)); }}"]
        if self.c:
            all_ += [f"c⊕={self.bit(f'{v}[i]', b)};", f"if c {{ {self.bit(f'{v}[i]', b, 0)}:=X({self.bit(f'{v}[i]', b, 0)}); }}"]
        if self.numbers:
            all_ += [f"{self.numbers_(f'{v}[i]')}+=i%{1 << self.k - 1} as !{self.part if self.kind != 'nested' else f'uint[{self.k}]'};"]
        if rng.random() < 0.4:
            return f"for i in 0..{rng.choice([str(n), f'{v}.length'])}{{ {rng.choice(all_)} }}"
        ways = [f"{self.bit(a, b, 0)}⊕={self.bit(z, b, 1)};", f"({a},{z}):=({z},{a});", f"if {self.bit(z, b)} {{ {self.bit(a, 0, 0)}:=X({self.bit(a, 0, 0)}); }}", f"if {a}={z} {{ phase(0.4); }}"]
        if self.numbers:
            x, y = self.numbers_(a), self.numbers_(z)
            ways += [f"{x}+={y};", f"{x}-={y};", f"if {y}<{self.number()} {{ {x}+=1; }}"]
        return f"for i in 0..{rng.choice([str(n - 1), f'{v}.length-1'])}{{ {rng.choice(ways)} }}"

    def gate(self):
        rng = self.rng
        a, *others = self.places(2)
        place = self.bit(a, rng.randrange(self.k))
        ways = [self.turned(place)] * 4
        if others:
            ways.append(f"if {self.truth(others)} {{ {self.turned(place)} }}")
        if self.c:
            ways.append("c:=H(c);")
        return rng.choice(ways)

    def phase(self):
        rng = self.rng
        v = rng.choice(self.names)
        whole = [f"{v}=vector({self.n},{self.constant()})", f"{v}≠vector({self.n},{self.constant()})", f"first({v})", f"{v}<vector({self.n},{self.constant()})"]
        if self.two:
            whole += ["x=y", "x≤y", "x≠y"]
        return f"if {rng.choice(whole) if rng.random() < 0.4 else self.truth(self.places(2))} {{ phase({rng.choice(['0.4', 'π/4', '-1.1', 'π'])}); }}"

    def under(self):
        """Statements in the blocks of a condition."""
        rng = self.rng
        at = self.places(4)
        if len(at) < 3:
            return self.change()
        cond = "c" if self.c and rng.random() < 0.4 else self.truth(at[2:])
        saved, self.c = self.c, False
        first = self.change(at[:2]) if rng.random() < 0.7 else self.turned(self.bit(at[0], rng.randrange(self.k)))
        second = rng.choice([self.change(at[:2]), "phase(0.6);", self.turned(self.bit(at[1], rng.randrange(self.k)))])
        self.c = saved
        return f"if {cond} {{ {first} }}" + (f" else {{ {second} }}" if rng.random() < 0.5 else "")

    def while_(self):
        """A value that is there for a while."""
        rng = self.rng
        self.made += 1
        t = f"t{self.made}"
        a, b, *rest = self.places(3)
        values = [(self.truth([a, b]), "bit"), (f"dup({a})", "part")]
        if self.numbers:
            values.append((f"{self.numbers_(a)}{rng.choice(['+', '-', '⊕'])}{self.numbers_(b)}", "number"))
        value, what = rng.choice(values)
        bit = t if what == "bit" else self.bit(t, rng.randrange(self.k)) if what == "part" else f"{t}[{rng.randrange(self.k)}]"
        ways = [f"if {bit} {{ phase(0.7); }}"] * 2
        if rest:
            r = self.bit(rest[0], rng.randrange(self.k))
            ways += [f"{r}⊕={bit};", f"if {bit} {{ {r}:=X({r}); }}", f"{self.turned(r)} if {bit} {{ {r}:=X({r}); }}"]
        use = rng.choice(ways)
        return rng.choice([f"with {{ {t}:={value}; }} do {{ {use} }}", f"{t}:={value}; {use} forget({t}={value});"])

    def looked(self):
        """An index in superposition."""
        rng = self.rng
        if not self.w or (1 << self.w) > self.n:
            return self.change()
        v = rng.choice(self.names)
        self.made += 1
        t, a = f"t{self.made}", f"{v}[j]"
        bit = self.bit(a, rng.randrange(self.k))
        ways = [f"{t}:=dup({a}); if {self.bit(t, rng.randrange(self.k))} {{ phase(0.8); }} forget({t}={a});", f"if {bit} {{ phase(0.5); }}", f"{bit}:=X({bit});"]
        if self.numbers:
            ways += [f"{self.numbers_(a)}+={self.number()};"] * 2
        if self.c:
            ways.append(f"c⊕={bit};")
        return rng.choice(ways)

    def whole(self):
        """Vectors as a whole, and slices of them."""
        rng, n = self.rng, self.n
        v = rng.choice(self.names)
        self.made += 1
        t = f"t{self.made}"
        lo = rng.randrange(n)
        hi = rng.randint(lo + 1, n)
        ways = [f"{v}:=turnedRound({v});", f"{t}:=like({v}); if {self.bit(f'{t}[{rng.randrange(n)}]', rng.randrange(self.k))} {{ phase(0.9); }} forget({t}={v});",
                f"{t}:=dup({v}[{lo}..{hi}]); if {self.bit(f'{t}[0]', rng.randrange(self.k))} {{ phase(-0.4); }} forget({t}={v}[{lo}..{hi}]);",
                f"{t}:=dup({v}[0..{lo}])~dup({v}[{lo}..{n}]); if {t}={v} {{ phase(0.35); }} forget({t}={v});"]
        if n >= 2:
            m = rng.randrange(1, n)
            ways += [f"({t}a:({self.part})^{m})~({t}b:({self.part})^{n - m}):={v}; {v}:={t}b~{t}a;",
                     f"[{','.join(f'{t}_{i}' for i in range(n))}]:={v}; {v}:=[{','.join(f'{t}_{i}' for i in rng.sample(range(n), n))}];"]
        if n % 2 == 0:
            ways.append(f"({v}[0..{n // 2}],{v}[{n // 2}..{n}]):=({v}[{n // 2}..{n}],{v}[0..{n // 2}]);")
        if self.two:
            ways.append("(x,y):=(y,x);")
        if self.c:
            ways += [f"c⊕=first({v});", f"c⊕=ends({v});"]
        ways.append(f"{v}:=dealt({v});")
        return rng.choice(ways)

    def beyond(self):
        """An index that is out of range."""
        rng, n = self.rng, self.n
        b = rng.randrange(self.k)
        far = f"x[t[0]+{n}]"
        inner = self.bit("x[0]", f"t.length*{self.k}", 0)
        bit = self.bit(far, b)
        return rng.choice([f"{bit}:=X({bit});", f"{bit}:=H({bit});", f"if {bit} {{ phase(0.2); }}", f"{inner}:=X({inner});", f"{inner}:=H({inner});",
                           f"if {self.bit('x[0]', 0, 0)}∧¬{self.bit('x[0]', 0, 0)} {{ {self.bit('x[t[0]+1]', 0, 0)}:=X({self.bit('x[t[0]+1]', 0, 0)}); }}",
                           f"for i in 0..{n}{{ {self.bit('x[i+1]', b, 0)}⊕={self.bit('x[i]', b, 0)}; }}"])


def program(number, size=10):
    return Vectors(random.Random(f"vectors {number} {size}"), size).text()


def compare(silq, slq2d, number, size=10):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source = os.path.join(work, "vectors.slq")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number, size))
        said = None
        if size <= 10:
            said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=900, check=False)
        reference = states(said.stdout)[0] if said is not None and not said.returncode else None
        for ways in ({}, {"SLQ2D_LANES": "0"}):
            binary = os.path.join(work, "vectors" + "".join(ways))
            built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=900, check=False, env={**os.environ, **ways})
            if built.returncode:
                return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
            for settings in SMALL if size <= 10 else LARGE:
                ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
                settings = {**ways, **settings}
                if said is not None and said.returncode:
                    if ran.returncode == 0 or ran.stderr != said.stderr:
                        wrong.append(f"{number}, {settings}: does not fail as in the simulator: {ran.stderr[:300]!r}, {said.stderr[:300]!r}")
                    continue
                if ran.returncode or ran.stderr:
                    if size > 10:
                        reference = reference or ran.stderr
                        if reference == ran.stderr:
                            continue
                    wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
                    continue
                state = states(ran.stdout)[0]
                if reference is None:
                    reference = state
                elif isinstance(reference, str) or apart(reference, state) > 1e-10:
                    wrong.append(f"{number}, {settings}: another state{'' if isinstance(reference, str) else f', {apart(reference, state):.2g} apart'}")
    return wrong, False


def main(silq, slq2d, first, count, size="10"):
    bad = refused = same = 0
    for number in range(int(first), int(first) + int(count)):
        wrong, no_program = compare(silq, slq2d, number, int(size))
        if no_program:
            refused += 1
            if os.environ.get("REFUSED"):
                print("refused", wrong[0], flush=True)
        elif wrong:
            bad += 1
            print("\n".join(wrong), flush=True)
        else:
            same += 1
    print(f"{same} the same, {bad} wrong, {refused} that Silq refuses", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "show":
        print(program(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 10))
    else:
        sys.exit(main(*sys.argv[1:]))
