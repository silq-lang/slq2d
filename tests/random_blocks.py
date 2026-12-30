#!/usr/bin/env python3
"""Random programs whose quantum conditions change numbers and arrays that have no quantum type.

    python3 tests/random_blocks.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_blocks.py show NUMBER

makes up COUNT programs, numbered from FIRST. In the blocks of conditions on qubits, one in the other, they change numbers
(`k+=1`), arrays of numbers and of arrays, components of them and of tuples, by themselves and in calls that change what
they are given, and use them there, as a function does that holds what they were before: in phases, sums, powers,
conditions, indices, bounds of loops, rounds of loops and calls, and in what is done to a register, an array of qubits, a
tuple and an array of arrays. The block for the other basis states has them as they were before
the condition, whichever way the blocks are done, and nothing has them after it (Silq does not allow it): then they are
defined anew. slq2d has to end in the state that the simulator ends in: as it is, when no gate waits and when they do (see
SMALL in random_walks.py).
"""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random_circuits import states
from random_walks import SMALL, apart

HELPERS = """\
def turn(x:𝔹,k:!ℕ){ phase(0.1·k); if k%2=1 { x:=H(x); } else { x:=S(x); } return x; }
def sum(xs:!ℕ[]){ s:=0; for x in xs { s+=x; } return s; }
def grown(xs:!ℕ[],k:!ℕ){ xs~=[k]; if k%2=0 { xs[0]+=1; } return xs; }
"""
# The variables without a quantum type, and what they can be defined as.
# (`1` is a truth value: what changes it has another type. Something in each is a larger number: truth values alone go on as qubits after a condition.)
KINDS = {"k": lambda rng: f"{rng.choice([0, 1, 1, 1, 2, 3, 4])}", "m": lambda rng: f"{rng.randint(-3, 3)}:!ℤ",
         "w": lambda rng: f"[{','.join(str(rng.randint(0, 3)) for _ in range(rng.randint(1, 3)))}]:!ℕ[]",
         "t": lambda rng: rng.choice(["({},{})", "({1},{0})"]).format(rng.choice([0, 1, 1, 2]), rng.randint(2, 3)),
         "u": lambda rng: rng.choice(["([{}],{})", "([{1}],{0})"]).format(rng.choice([0, 1, 1, 2]), rng.randint(2, 3)),
         "v": lambda rng: rng.choice(["[{},{}]", "[{1},{0}]", "[{1},{0},{0}]"]).format(rng.choice([0, 1, 1, 2]), rng.randint(2, 3)), "s": lambda rng: f"{rng.choice(['0.5', '1/4', '2'])}:!ℝ",
         "g": lambda rng: f"[{','.join('[' + ','.join(str(rng.randint(0, 3)) for _ in range(rng.randint(1, 2))) + ']' for _ in range(rng.randint(2, 3)))}]:!ℕ[][]"}


class Blocks:
    def __init__(self, rng):
        self.rng = rng
        self.plain = False  # blocks of single gates, sums and phases are made: statements that go over the rows together
        self.outside = set()  # what is there around the loop whose round is made
        self.held = False  # `h` is a function that holds some of them, as they were where it was made
        self.about = set(KINDS)  # what they change and use: one or two variables, so that a block uses what the other one changes

    def number(self, alive):
        """A number that is made of what there is."""
        alive = alive & self.about or alive
        ways = []
        if "k" in alive:
            ways += ["k", "k", "k+1", "2·k", "2^(k%4)"]
        if "m" in alive:
            ways += ["((m·m) coerce !ℕ)"]
        if "w" in alive:
            ways += ["w[0]", "w.length", "sum(w)", "3^(w[0]%3)"]
        if "t" in alive:
            ways += ["t[0]", "t[1]+t[0]", "2·t[1]+t[0]"]
        if "u" in alive:
            ways += ["u[0][0]+2·u[1]", "u[0].length", "u[1]"]
        if "v" in alive:
            ways += ["v[0]+2·v[1]", "v[1]", "v[v.length-1]"]
        if "g" in alive:
            ways += ["g[0][0]", "g[1].length+g.length", "sum(g[1])"]
        if "w" in alive and "k" in alive:
            ways += ["sum(grown(w,k))", "w[k%w.length]"]
        if self.held:
            ways += ["h(1)", "h(k%2)" if "k" in alive else "h(0)"]
        if self.plain:
            ways = [way for way in ways if "sum" not in way]
        return self.rng.choice(ways or [str(self.rng.randint(0, 3))])

    def change(self, alive):
        """A statement that changes one of them, and which."""
        rng = self.rng
        name = rng.choice(sorted(alive & self.about or alive))
        rest = alive - {name}
        what = {"k": [f"k+={rng.randint(1, 2)};", "k·=2;", f"k={self.number(rest)};", "k=k+1;"],
                "m": ["m-=1;", "m=-m;", f"m+={self.number(rest)};"],
                "w": [f"w~=[{self.number(rest)}];", "w[0]+=1;", f"w=[{self.number(rest)}];", "w[w.length-1]=2;"],
                "t": ["t[0]+=1;", "t[1]=3;", "t=(t[1],t[0]);", "(t[0],t[1])=(t[1],t[0]);"],
                "u": ["u[1]=0;", f"u[1]={self.number(rest)};", f"u[0][0]={self.number(rest)};", f"u[0]~=[{self.number(rest)}];", "u[1]+=1;", f"u[0]=[{self.number(rest)},1];",
                      "(u[0][0],u[1])=(u[1],u[0][0]);"],
                "v": ["v[0]=0;", f"v[1]={self.number(rest)};", "v[0]+=1;", "(v[0],v[1])=(v[1],v[0]);", f"v~=[{self.number(rest)}];", f"v=[{self.number(rest)},1];"],
                "s": ["s+=0.25;", "s·=2;"],
                "g": ["g[0][0]+=1;", f"g[1]~=[{self.number(rest)}];", f"g~=[[{self.number(rest)}]];", "g[1]=[2,1];", "g[g.length-1][0]=3;", "g=[g[1],g[0]];"]}[name]
        if name == "k" and rng.random() < 0.2:
            return f"while k<{rng.randint(2, 6)} {{ k+={rng.randint(1, 3)}; {self.use(alive, set())} }}", name
        if name == "w" and "k" in rest and rng.random() < 0.3:
            return rng.choice(["w=grown(w,k);", "w[k%w.length]+=1;"]), name
        if rng.random() < (0.35 if self.plain else 0.2):
            return f"if ({self.number(alive)})%2={rng.randint(0, 1)} {{ {rng.choice(what)} }}", name
        return rng.choice(what), name

    def step(self, alive):
        """What a round of a loop over `i` does."""
        ways = ["r+=2^i;", "r-=3^i+1;", "r[i%2]:=X(r[i%2]);", "r+=i^2+1;", "phase(0.03·2^i);"]
        if "w" in alive:
            ways.append("r+=w[i%w.length];")
        if "t" in alive:
            ways.append("r+=t[0]^i;")
        return self.rng.choice(ways)

    def use(self, alive, free):
        rng = self.rng
        number = self.number(alive)
        if self.plain and "e" in free and rng.random() < 0.3:
            at, k = rng.randint(0, 2), rng.randint(1, 2)
            return rng.choice([f"e[({number})%3]:=X(e[({number})%3]);", f"e[{at}]⊕=e[{(at + k) % 3}];", f"for i in 0..2 {{ e[i]⊕=e[i+1]; phase(0.02·{number}); }}",
                               f"for i in 0..{rng.randint(2, 3)} {{ e[i]:=X(e[i]); }}", f"if e[{at}] {{ phase(0.1·{number}); }}"])
        if self.plain and "r" in free and rng.random() < 0.7:
            at = rng.randint(0, 1)
            return rng.choice([f"r+={number};", f"r-={number};", f"r[{at}]:=X(r[{at}]);", f"for i in 0..{rng.randint(2, 3)} {{ {self.step(alive)} }}",
                               f"repeat {rng.randint(1, 3)} {{ r+={number}; }}"])
        ways = [f"phase({rng.choice(['0.1', '0.3', '0.07'])}·{number});"] * 3
        if self.plain:
            return ways[0]
        if "s" in alive:
            ways.append("phase(s);")
        if "k" in alive:
            ways.append(f"phase(0.02·((i:!ℕ)⇒i·k+1)({rng.randint(0, 3)}));")
        ways.append(f"for i in 0..({number})%3 {{ phase(0.05·i+0.02); }}")
        ways.append(f"if ({number})%2=0 {{ phase(0.4); }} else {{ phase(-0.2); }}")
        if "r" in free:
            ways += [f"r+={number};", f"r-={number};", f"r[({number})%2]:=X(r[({number})%2]);"]
            # (What the rounds of a loop compute: powers, places, looks into arrays.)
            step = self.step(alive)
            ways += [f"for i in 0..{rng.randint(1, 3)} {{ {step} }}", f"for i in {rng.randint(0, 1)}..({number})%3+1 {{ {step} phase(0.03·2^i); }}"]
            ways.append(f"with {{ r+={number}; }} do {{ if r[{rng.randint(0, 1)}] {{ phase(0.2·{number}); }} }}")
        if "e" in free:
            at, k = rng.randint(0, 2), rng.randint(1, 2)
            ways += [f"e[({number})%3]:={rng.choice(['X', 'H'])}(e[({number})%3]);", f"for i in 0..{rng.randint(2, 3)} {{ e[i]:=turn(e[i],{number}); }}",
                     f"if e[{at}] {{ e[{(at + k) % 3}]:=rotY(0.1·({number}),e[{(at + k) % 3}]); }}", f"with {{ e[{at}]⊕=e[{(at + k) % 3}]; }} do {{ if e[{at}] {{ phase(0.1·{number}); }} }}"]
        if "p" in free:
            ways += [f"p[1]+={number};", f"p[0]:={rng.choice(['X', 'H'])}(p[0]);", f"if p[0] {{ p[1]-={number}; }}", f"p[1][({number})%2]:=X(p[1][({number})%2]);", "(p[0],p[1]):=(X(p[0]),p[1]);"]
        if "d" in free:
            at = rng.randint(0, 1)
            ways += [f"d[({number})%2][0]:={rng.choice(['X', 'H'])}(d[({number})%2][0]);", f"d[{at}][1]⊕=d[{1 - at}][0];", f"for i in 0..2 {{ d[i][({number})%2]:=X(d[i][({number})%2]); }}",
                     f"if d[{at}][0] {{ phase(0.1·{number}); }}", f"if d[{at}][1] {{ d[{1 - at}][0]:=rotY(0.1·({number}),d[{1 - at}][0]); }}"]
        bits = sorted(free - set("repd"))
        if bits:
            q = rng.choice(bits)
            ways += [f"{q}:=turn({q},{number});", f"{q}:=rotY(0.2·({number}),{q});", f"if ({number})%2=1 {{ {q}:=X({q}); }}"]
        return rng.choice(ways)

    def block(self, depth, alive, free, count):
        """Statements; what is changed in them; what is still there after them is in `alive`."""
        rng = self.rng
        parts, changed = [], set()
        for _ in range(count):
            kind = rng.choice(["use", "use", "use", "change", "change", "if"] if self.plain else ["use", "use", "use", "change", "change", "gate", "if", "if", "loop", "anew"] if depth else ["if"] * 8 + ["gate", "change", "loop", "use"])
            if kind == "change" and alive:
                text, name = self.change(alive)
                parts.append(text)
                changed.add(name)
            elif kind == "gate" and free - set("repd"):
                q = rng.choice(sorted(free - set("repd")))
                parts.append(f"{q}:={rng.choice(['H', 'H', 'X', 'T'])}({q});")
            elif kind == "if" and depth < 3 and free:
                asked = rng.sample(sorted(free), rng.randint(1, min(2, len(free))))
                condition = rng.choice(["&&", "||"]).join(rng.choice(["", "", "¬"]) + ({"r": f"r[{rng.randint(0, 1)}]", "e": f"e[{rng.randint(0, 1)}]", "p": "p[0]", "d": f"d[{rng.randint(0, 1)}][{rng.randint(0, 1)}]"}.get(q, q)) for q in asked)
                inside = free - set(asked)
                before = self.plain, self.about
                if not self.plain and rng.random() < 0.7:
                    self.plain, self.about = True, set(rng.sample(sorted(KINDS), rng.randint(1, 2)))
                first, gone = self.block(depth + 1, set(alive), inside, rng.randint(1, 2 if self.plain else 4))
                text = f"if {condition} {{ {first} }}"
                if rng.random() < 0.7:
                    other, more = self.block(depth + 1, set(alive), inside, rng.randint(1, 2 if self.plain else 3))
                    text += f" else {{ {other} }}"
                    gone |= more
                self.plain, self.about = before
                parts.append(text)
                alive -= gone
                changed |= gone
            elif kind == "loop" and depth < 2:
                # (What the round changes under a quantum condition is defined in it.)
                k = rng.choice(["k", "m"])
                outside, self.outside = self.outside, self.outside | alive
                inner, _ = self.block(depth + 2, {k}, set(free), rng.randint(1, 3))
                self.outside = outside
                parts.append(f"for {k} in {rng.randint(0, 1)}..{rng.randint(1, 3)} {{ {inner} }}" if k not in alive else self.use(alive, free))
            elif kind == "anew" and set(KINDS) - alive - self.outside:
                name = rng.choice(sorted(set(KINDS) - alive - self.outside))
                parts.append(f"{name}:={KINDS[name](rng)};")
                alive.add(name)
                changed.add(name)
            else:
                parts.append(self.use(alive, free))
        return " ".join(parts), changed

    def program(self):
        rng = self.rng
        qubits = ["a", "b", "c"][:rng.randint(2, 3)]
        free = set(qubits) | {"r"} | ({"e"} if rng.random() < 0.6 else set())
        free |= {kind for kind in "pd" if rng.random() < 0.35}
        alive = set(KINDS)
        width = rng.choice(["uint[2]", "uint[2]", "int[3]", "uint[n]", "uint[61]", "int[64]", "uint[70]"])
        lines = [f"\t{q}:=H({rng.randint(0, 1)}:𝔹);" for q in qubits]
        lines += [f"\tn:={rng.randint(2, 4)};", f"\tr:=0:{width};", "\tr[0]:=H(r[0]);" if rng.random() < 0.5 else ""]
        if "e" in free:
            lines += [f"\te:={rng.choice(['[0:𝔹,1:𝔹,0:𝔹]', 'vector(3,0:𝔹) coerce 𝔹[]', '[]:𝔹[]; e~=[1:𝔹]; e~=[0:𝔹,1:𝔹]'])};", "\te[1]:=H(e[1]);" if rng.random() < 0.7 else ""]
        if "p" in free:
            lines += [f"\tp:=(0:𝔹,{rng.randint(0, 3)}:uint[2]);", rng.choice(["", "\tp[0]:=H(p[0]);", "\tp[1][0]:=H(p[1][0]);"])]
        if "d" in free:
            lines += [f"\td:={rng.choice(['[[0:𝔹,1:𝔹],[0:𝔹,0:𝔹]]', '[[0:𝔹,1:𝔹],[1:𝔹,0:𝔹]]:𝔹[][]'])};", rng.choice(["", "\td[0][0]:=H(d[0][0]);", "\td[1][1]:=H(d[1][1]);"])]
        lines += [f"\t{name}:={KINDS[name](rng)};" for name in sorted(KINDS)]
        if rng.random() < 0.4:
            self.held = True
            lines.append("\t" + rng.choice(["h:=λ(i:!ℕ)lifted⇒i+w[0]+t[1];", "h:=λ(i:!ℕ)lifted⇒g[i][0]+k;", "def h(i:!ℕ)lifted{ x:=dup(v); x[i]+=1; return x[0]+x[1]; }", "h:=λ(i:!ℕ)lifted⇒u[0].length+i·k;"]))
        for _ in range(rng.randint(5, 10)):
            lines.append("\t" + self.block(0, alive, free, 1)[0])
            for name in sorted(set(KINDS) - alive):
                if rng.random() < 0.6:
                    lines.append(f"\t{name}:={KINDS[name](rng)};")
                    alive.add(name)
        for q in qubits:
            lines.append(f"\t{q}:=H({q});")
        lines.append(f"\treturn ({','.join(qubits + sorted(free - set(qubits)))});")
        return HELPERS + "def main(){\n" + "\n".join(line for line in lines if line) + "\n}\n"


def program(number):
    return Blocks(random.Random(f"blocks {number}")).program()


def compare(silq, slq2d, number):
    """What is wrong with a program, and whether Silq takes it at all."""
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, binary = os.path.join(work, "blocks.slq"), os.path.join(work, "blocks")
        with open(source, "w", encoding="utf-8") as file:
            file.write(program(number))
        said = subprocess.run([silq, "--run", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=900, check=False)
        reference = states(said.stdout)[0] if not said.returncode else None
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={binary}", source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"{number}: {built.stdout[:600]}"], "error:" in built.stdout and "bug in slq2d" not in built.stdout and "unsupported" not in built.stdout
        for settings in [*SMALL, {"SLQ_CHECK": "1"}]:
            ran = subprocess.run([binary], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False, env={**os.environ, **settings})
            if said.returncode:
                if ran.returncode == 0 or ran.stderr != said.stderr:
                    wrong.append(f"{number}, {settings}: does not fail as in the simulator: {ran.stderr[:300]!r}, {said.stderr[:300]!r}")
            elif ran.returncode or ran.stderr:
                wrong.append(f"{number}, {settings}: {ran.returncode}, {ran.stderr[:600]}")
            elif apart(reference, states(ran.stdout)[0]) > 1e-10:
                wrong.append(f"{number}, {settings}: another state, {apart(reference, states(ran.stdout)[0]):.2g} apart")
    return wrong, False


def main(silq, slq2d, first, count):
    bad = refused = same = 0
    for number in range(int(first), int(first) + int(count)):
        wrong, no_program = compare(silq, slq2d, number)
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
        print(program(int(sys.argv[2])))
    else:
        sys.exit(main(*sys.argv[1:]))
