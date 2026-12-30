#!/usr/bin/env python3
"""Random statements on the components of arrays of qubits and registers, whose lengths only the running program knows.

    python3 tests/random_arrays.py SILQ SLQ2D FIRST COUNT [SIZE]
    python3 tests/random_arrays.py show NUMBER [SIZE]

makes up COUNT programs, numbered from FIRST. Each has an array of qubits and now and then one of small registers, some
other qubits, and statements that read and write their components: at indices that are written out, that a loop
counts, that a table has or that a variable in superposition says, by themselves, in the blocks of a condition, with
values that are there for a while, and with gates between them. Now and then an index is out of range, also where no
basis state gets. slq2d has to end in the state that the simulator ends in, or to fail as it does: when no gate waits
and no state is spread out, when they do in all kinds of ways, on one thread and on several, and with the arrays
as values of each row (SLQ2D_COMPONENTS=0). With a SIZE of more than 10 the simulator is not asked.
"""
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import LARGE, SMALL, apart

# (What the translator knows of an array that is made like this is its type.)
HELPERS = """def zeros(n:!ℕ){ r:=[]:𝔹[]; for i in 0..n{ r~=[0:𝔹]; } return r; }
def words(n:!ℕ){ r:=[]:uint[2][]; for i in 0..n{ r~=[i%4 as uint[2]]; } return r; }
def flipped(const x:𝔹)lifted ⇒ ¬x;
def both(const x:𝔹,const y:𝔹)lifted ⇒ x∧y;
"""


class Arrays:
    def __init__(self, rng, size):
        self.rng, self.size = rng, size
        self.n = rng.randint(3, min(size, 6) if size <= 10 else size - 4)
        room = size - self.n
        self.w = rng.randint(2, 3) if room >= 4 and rng.random() < 0.5 else 0
        self.lines = [f"q:=zeros({self.n});"]
        if self.w:
            self.lines.append(f"r:=words({self.w});")
        self.c = room - 2 * self.w > 0
        if self.c:
            self.lines.append("c:=0:𝔹;")
        self.table = [rng.randrange(self.n) for _ in range(rng.randint(2, 4))]
        self.lines.append(f"t:=[{','.join(map(str, self.table))}]:!ℕ[];")
        self.made = 0
        for i in range(self.n):
            if rng.random() < 0.6:
                self.lines.append(f"q[{i}]:={rng.choice(['H(q[%d])', 'rotY(0.7,q[%d])', 'X(q[%d])', 'H(q[%d])']) % i};")
        if self.c and rng.random() < 0.7:
            self.lines.append("c:=H(c);")
        for _ in range(rng.randint(3, 9) if size <= 10 else rng.randint(6, 16)):
            self.lines.append(rng.choice([self.step, self.step, self.step, self.loop, self.loop, self.gate, self.gate, self.phase, self.under, self.while_, self.looked, self.pair])())
        if rng.random() < 0.04:
            self.lines.append(self.beyond())

    def text(self):
        body = "\n\t".join(self.lines)
        given = ["q"] + ["r"] * bool(self.w) + ["c"] * self.c
        return f"{HELPERS}def main(){{\n\t{body}\n\treturn ({','.join(given)},0);\n}}\n"

    def places(self, count):
        """Different components of `q`, at indices of all kinds."""
        rng = self.rng
        chosen = rng.sample(range(self.n), min(count, self.n))
        # (Silq has to know that they are different, which it does where they are written in the same way.)
        way = rng.random()
        if way < 0.82:
            return [str(k) for k in chosen]
        if way < 0.96:
            return [f"q.length-{self.n - k}" for k in chosen]
        return [rng.choice([str(k), f"q.length-{self.n - k}", f"t[{self.table.index(k)}]" if k in self.table else str(k)]) for k in chosen]

    def value(self, others):
        """A truth value of other components."""
        rng = self.rng
        a = f"q[{others[0]}]"
        b = f"q[{others[1]}]" if len(others) > 1 else "c" if self.c else a
        c = rng.choice(["c", "¬c"]) if self.c else b
        return rng.choice([a, a, f"¬{a}", f"{a}∧{b}", f"{a}∨{b}", f"({a}⊕{b})", f"{a}∧¬{b}", f"both({a},{b})", f"flipped({a})", f"({a}∧{c})", c if self.c else a])

    def change(self, at=None):
        """A statement that changes a component."""
        rng = self.rng
        a, *others = at or self.places(3)
        if self.w and rng.random() < 0.3:
            k = rng.randrange(self.w)
            j = rng.choice([j for j in range(self.w) if j != k])
            return rng.choice([f"r[{k}]+={rng.randint(1, 3)};", f"r[{k}]-=r[{j}];", f"r[{k}]⊕={rng.randint(1, 3)};", f"r[{k}][{rng.randrange(2)}]⊕={self.value(others)};",
                               f"if {self.value(others)} {{ r[{k}]+=r[{j}]; }}", f"(r[{k}],r[{j}]):=(r[{j}],r[{k}]);"])
        if self.c and rng.random() < 0.15:
            return f"c⊕=q[{a}]∧q[{others[0]}];"
        return rng.choice([f"q[{a}]⊕={self.value(others)};", f"q[{a}]⊕={self.value(others)};", f"if {self.value(others)} {{ q[{a}]:=X(q[{a}]); }}",
                           f"if {self.value(others)} {{ q[{a}]:=X(q[{a}]); }} else {{ q[{a}]⊕={self.value(others)}; }}",
                           f"(q[{a}],q[{others[0]}]):=(q[{others[0]}],q[{a}]);", f"q[{a}]:=X(q[{a}]);"])

    def step(self):
        return self.change()

    def loop(self):
        rng, n = self.rng, self.n
        d = rng.randint(1, 2)
        back = rng.random() < 0.3
        i, j = ("i+%d" % d, "i") if rng.random() < 0.5 else ("i", "i+%d" % d)
        body = rng.choice([f"q[{i}]⊕=q[{j}];", f"if q[{j}] {{ q[{i}]:=X(q[{i}]); }}", f"with {{ t{self.made}:=q[{j}]∧¬q[{i}]; }} do {{ {'c' if self.c else 'q[%d]' % (n - 1)}⊕=t{self.made}; }}" if self.c else f"q[{i}]⊕=¬q[{j}];",
                           f"(q[{i}],q[{j}]):=(q[{j}],q[{i}]);", f"q[{i}]:=H(q[{i}]); q[{j}]⊕=q[{i}];", f"if q[{i}]&&q[{j}] {{ phase(0.3); }}"])
        self.made += 1
        bounds = f"{rng.choice([0, 0, 1])}..{rng.choice([str(n - d), f'q.length-{d}', f'q.length sub {d}'])}"
        return f"for i in {bounds}{{ {body} }}" if not back else f"for k in 0..q.length sub {d}{{ i:=q.length-{d + 1}-k; {body} }}"

    def gate(self):
        rng = self.rng
        a, b = self.places(2)
        return rng.choice([f"q[{a}]:=H(q[{a}]);", f"q[{a}]:=H(q[{a}]);", f"q[{a}]:=rotY(0.9,q[{a}]);", f"if q[{b}] {{ q[{a}]:=H(q[{a}]); }}", "c:=H(c);" if self.c else f"q[{a}]:=H(q[{a}]);"])

    def pair(self):
        """Two components that one statement takes out and puts back."""
        rng = self.rng
        a, b = self.places(2)
        self.made += 1
        s, t = f"s{self.made}", f"t{self.made}"
        one = lambda x: rng.choice([f"H({x})", f"H({x})", f"X({x})", f"rotY(0.9,{x})", x])
        within = [f"{s}:={one(s)};", f"{t}:={one(t)};", f"{t}⊕={s};", f"{s}⊕={t};", f"if {s} {{ {t}:=H({t}); }}", f"({s},{t}):=({t},{s});", f"if {s}∧{t} {{ phase(0.7); }}"]
        return rng.choice([f"(q[{a}],q[{b}]):=({one(f'q[{a}]')},{one(f'q[{b}]')});", f"(q[{a}],q[{b}]):=({one(f'q[{b}]')},{one(f'q[{a}]')});",
                           f"with {{ {s}:=q[{a}]; {t}:=q[{b}]; }} do {{ {' '.join(rng.choice(within) for _ in range(rng.randint(1, 4)))} }}"])

    def phase(self):
        rng = self.rng
        return f"if {self.value(self.places(2))} {{ phase({rng.choice(['0.4', 'π/4', '-1.1'])}); }}"

    def under(self):
        """Statements in the blocks of a condition."""
        rng = self.rng
        cond = "c" if self.c and rng.random() < 0.6 else None
        at = self.places(3)
        if not cond:
            cond, at = f"q[{at[0]}]", [k for k in at[1:]]
        if len(at) < 2:
            return self.change()
        a, b = at[:2]
        if rng.random() < 0.35:
            # (Loops inside of the blocks, whose counter has the name of that of other loops.)
            low, high = (1, self.n - 1) if cond == "q[0]" else (0, self.n - 1)
            if cond == "c" or cond == "q[0]":
                rounds = [f"for i in {low}..{high}{{ {body} }}" for body in ("q[i]:=X(q[i]);", "q[i]⊕=q[i+1];", "q[i+1]:=H(q[i+1]);", "if q[i] { phase(0.1·2^i); }",
                                                                              "if q[i+1] { q[i]:=X(q[i]); }", "(q[i],q[i+1]):=(q[i+1],q[i]);", "q[i]⊕=q[i+1]; phase(0.2·i);")]
                return f"if {cond} {{ {rng.choice(rounds)} }}" + (f" else {{ {rng.choice(rounds)} }}" if rng.random() < 0.3 else "")
        one = [f"q[{a}]⊕=q[{b}];", f"q[{a}]:=X(q[{a}]);", f"(q[{a}],q[{b}]):=(q[{b}],q[{a}]);", f"q[{a}]:=H(q[{a}]);", f"if q[{b}] {{ q[{a}]:=X(q[{a}]); }}"]
        first, second = rng.choice(one), rng.choice(one + ["phase(0.6);"])
        return f"if {cond} {{ {first} }}" + (f" else {{ {second} }}" if rng.random() < 0.5 else "")

    def while_(self):
        """A value that is there for a while."""
        rng = self.rng
        self.made += 1
        t = f"t{self.made}"
        a, b, *rest = self.places(4)
        value = f"q[{a}]∧q[{b}]"
        if not rest:
            return self.change()
        use = rng.choice([f"q[{rest[0]}]⊕={t};", f"if {t} {{ q[{rest[0]}]:=X(q[{rest[0]}]); }}", f"if {t} {{ phase(0.7); }}", f"q[{rest[0]}]:=H(q[{rest[0]}]); if {t} {{ q[{rest[0]}]:=X(q[{rest[0]}]); }}"])
        return rng.choice([f"with {{ {t}:={value}; }} do {{ {use} }}", f"{t}:={value}; {use} forget({t}={value});", f"{t}:=dup(q[{a}]); {use.replace(f'q[{rest[0]}]', f'q[{rest[0]}]')} forget({t}=q[{a}]);"])

    def looked(self):
        """An index in superposition."""
        rng = self.rng
        if self.w and self.n >= 4 and rng.random() < 0.7:
            if self.c:
                return f"c⊕=q[r[{rng.randrange(self.w)}]];"
            self.made += 1
            t, k = f"t{self.made}", rng.randrange(self.w)
            return f"{t}:=dup(q[r[{k}]]); if {t} {{ phase(0.8); }} forget({t}=q[r[{k}]]);"
        return self.change()

    def beyond(self):
        """An index that is out of range."""
        rng = self.rng
        k = rng.choice([self.n, self.n + 1])
        return rng.choice([f"q[{k}]⊕=q[0];", f"q[0]⊕=q[{k}];", f"if q[1] {{ q[{k}]:=X(q[{k}]); }}", f"for i in 0..q.length{{ q[i+1]⊕=q[i]; }}", f"if q[0]∧¬q[0] {{ q[{k}]⊕=q[1]; }}",
                           f"with {{ t0:=q[0]∧q[{k}]; }} do {{ q[1]⊕=t0; }}"])


def program(number, size=10):
    return Arrays(random.Random(f"arrays {number} {size}"), size).text()


def compare(silq, slq2d, number, size=10):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source = os.path.join(work, "arrays.slq")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number, size))
        said = None
        if size <= 10:
            said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=900, check=False)
        reference = None
        for ways, how in (({}, SMALL if size <= 10 else LARGE), ({"SLQ2D_COMPONENTS": "0"}, [{}])):
            binary = os.path.join(work, "arrays" + "".join(ways))
            built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=900, check=False, env={**os.environ, **ways})
            if built.returncode:
                return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
            for settings in how:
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
        if said is not None and not said.returncode and reference is not None and apart(states(said.stdout)[0], reference) > 1e-10:
            wrong.append(f"{number}: another state than in the simulator")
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
