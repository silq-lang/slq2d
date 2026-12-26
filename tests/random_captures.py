"""Random functions that change variables that they captured and then call
themselves: such a call captures the variables as they are there, and the
function starts with types that have all of these values. The variables are
numbers (which can become fractions), qubits and bits that become qubits,
registers, arrays, tuples and functions. The calls stand at the end, in the
middle, in a loop, in a function inside, in one that calls the function in
turn, or in a block of a quantum condition. What slq2d prints has to be what
the simulator does.

    python3 tests/random_captures.py SILQ SLQ2D FIRST COUNT

A batch is a file of functions; those that Silq runs to the end go into one
build. The same number makes the same batch."""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 14  # in a batch


class Function:
    """One function around a function that calls itself."""

    def __init__(self, rng: random.Random, name: str):
        self.rng = rng
        self.name = name
        self.fresh = 0
        self.qubits = 0  # gates H so far, by how often they can run
        self.vars: dict[str, str] = {}  # name -> kind
        kinds = rng.sample(["n", "n", "r", "e", "ks", "ks", "b", "q", "q", "x", "x", "qs", "ps", "t", "f"], rng.randint(2, 4))
        if rng.random() < 0.6 and not set(kinds) & {"q", "b", "x"}:
            kinds.append("q")
        for k in kinds:
            self.vars[f"{k}{len(self.vars)}"] = k

    def name_(self, kind: str) -> str:
        self.fresh += 1
        return f"{kind}_{self.fresh}"

    def of(self, *kinds: str) -> list[str]:
        return [v for v, k in self.vars.items() if k in kinds]

    def initial(self, v: str) -> str:
        rng, kind = self.rng, self.vars[v]
        return {"n": lambda: rng.choice(["n", "0", "1", "3", "n+1"]),
                "r": lambda: rng.choice(["n", "1", "1/2"]),
                "e": lambda: "[]",
                "ks": lambda: rng.choice(["[1]", "[n,2]", "[4,5,6]", "[3]:!ℕ[]"]),
                "b": lambda: rng.choice(["0", "1:!𝔹", "1"]),
                "q": lambda: rng.choice(["0:𝔹", "H(0:𝔹)", "1:𝔹"]),
                "x": lambda: rng.choice(["0:uint[3]", "5:uint[3]", "2:int[4]"]),
                "qs": lambda: rng.choice(["[0:𝔹,1:𝔹]", "vector(2,0:𝔹)", "[0:𝔹]:𝔹[]", "([0:𝔹,0:𝔹]:𝔹[])"]),
                "ps": lambda: "([]:(!ℕ×!ℕ)[])",
                "t": lambda: rng.choice(["(1,2)", "(n,0:!ℤ)", "(2,[1])"]),
                "f": lambda: rng.choice(["λ(z:!ℕ)⇒z+1", "λ(z:!ℕ)⇒2*z", "one"])}[kind]()

    def number(self) -> str:
        """A natural number, small, of what is there."""
        rng = self.rng
        choices = ["i", "i", "1", "2", "i+1"] + self.of("n") * 2 + [f"{v}[0]" for v in self.of("ks")]
        choices += [f"{v}({rng.choice(['i', '1'])})" for v in self.of("f")] + [f"{v}.length" for v in self.of("e", "ks", "qs")]
        return rng.choice(choices)

    def bit(self) -> str:
        return self.rng.choice([f"{self.number()}%2==0", f"i%2==1", f"({self.number()})%3==1"])

    def qubit(self, but: str = "") -> str | None:
        found = [v for v in self.of("q") if v != but] + [f"{v}[0]" for v in self.of("qs") if v != but]
        return self.rng.choice(found) if found else None

    def change(self, v: str, times: int, depth: int = 0, quantum: bool = False) -> str:
        """A statement that changes a variable. `times`: how often it can run at most; `quantum`: under a quantum condition."""
        rng, kind = self.rng, self.vars[v]
        k = self.number
        if kind == "n":
            return rng.choice([f"{v}+=i;", f"{v}={v}*2+1;", f"{v}=({v}+{k()})%7;", f"{v}+=1;", f"{v}={k()};"])
        if kind == "r":
            return rng.choice([f"{v}={v}/2;", f"{v}+=1/3;", f"{v}={v}*3-{k()};", f"{v}=-{v};"])
        if kind == "e":
            return rng.choice([f"{v}~=[{k()}];", f"{v}~=[i];", f"{v}={v}~[{k()}];"])
        if kind == "ks":
            return rng.choice([f"{v}~=[{k()}];", f"{v}[0]+={k()};", f"{v}[{v}.length-1]=i;", f"{v}[0]=({v}[0]+{k()})%9;", f"{v}={v}[0..1]~{v};"])
        if kind == "ps":
            return rng.choice([f"{v}~=[(i,{k()})];", f"{v}={v}~[({k()},1)];"])
        if kind == "t":
            return rng.choice([f"{v}=({v}[0]+1,{v}[1]);", f"{v}=({k()},{v}[1]);"])
        if kind == "f":
            g, c = self.name_("g"), rng.choice(["1", "i"] + self.of("n"))
            if rng.random() < 0.3:
                return f"{v}={rng.choice(['one', 'λ(z:!ℕ)⇒z*3'])};"
            return f"{g}:={v}; {v}=λ(z:!ℕ)⇒{g}(z)+{c};"
        if kind == "b":
            if quantum or self.qubits + times > 5:
                return f"{v}:=X({v});" if rng.random() < 0.7 else f"{v}:=Z({v});"
            self.qubits += times
            return f"{v}:=H({v});"
        if kind == "q":
            c = self.qubit(v)
            options = [f"{v}:=X({v});"]
            if not quantum and self.qubits + times <= 5:
                options.append("H")
            if c and depth < 2:
                options += [f"if {c}{{ {v}:=X({v}); }}"] * 2
            r = rng.choice(options)
            if r == "H":
                self.qubits += times
                return f"{v}:=H({v});"
            return r
        if kind == "x":
            c = self.qubit()
            options = [f"{v}+=i;", f"{v}+=1;", f"{v}-=1;", f"{v}⊕=1;", f"{v}+=({k()})%4;"]
            if c and depth < 2:
                options += [f"if {c}{{ {v}+={rng.choice(['1', 'i', '2'])}; }}"] * 3
            return rng.choice(options)
        assert kind == "qs"
        c = self.qubit(v)
        options = [f"{v}[0]:=X({v}[0]);", f"{v}[i%{v}.length]:=X({v}[i%{v}.length]);"]
        if not quantum:
            options.append(f"{v}~=[{rng.choice(['0:𝔹', '1:𝔹'] + [f'dup({w})' for w in self.of('q')])}];")
        if c and depth < 2:
            options.append(f"if {c}{{ {v}[0]:=X({v}[0]); }}")
        return rng.choice(options)

    def changes(self, times: int, most: int = 3) -> list[str]:
        rng = self.rng
        r = []
        for v in rng.sample(list(self.vars), rng.randint(1, min(most, len(self.vars)))):
            one = self.change(v, times)
            roll = rng.random()
            classical = self.vars[v] not in ("b", "q", "x", "qs")
            if roll < 0.12:
                one = f"for j in 0..{rng.choice(['2', 'i', 'i%2+1'])}{{ {self.change(v, 3 * times)} }}" if self.vars[v] not in ("b", "f") else one
            elif roll < 0.3 and self.vars[v] != "b":
                other = self.change(v, times)
                one = f"if {self.bit()}{{ {one} }}" + (f"else{{ {other} }}" if rng.random() < 0.5 else "")
            elif roll < 0.4 and not classical and self.vars[v] == "x" and self.qubit():
                one = f"if {self.qubit()}{{ {self.change(v, times, 1, True)} }}else{{ {self.change(v, times, 1, True)} }}"
            r.append(one)
        return r

    def text(self) -> str:
        rng = self.rng
        names = list(self.vars)
        given = [v for v in names if self.vars[v] != "f"]
        applied = [f"{v}(3)" for v in self.of("f")]
        everything = ",".join(given + applied) + ("," if len(given + applied) == 1 else "")
        back = ",".join(given) + ("," if len(given) == 1 else "")
        out = [f"def {self.name}(n:!ℕ){{"]
        out += [f"\t{v}:={self.initial(v)};" for v in names]
        form = rng.choice(["end", "end", "end", "middle", "inside", "around", "turns", "twice"])
        if applied and form in ("middle", "twice", "around"):
            form = "end"
        last = [f"\t\t\t{s}" for s in self.changes(1, 2)] if rng.random() < 0.3 else []
        out += ["\tdef go(i:!ℕ){", "\t\tif i==0{", *last, f"\t\t\treturn ({everything});", "\t\t}"]
        out += [f"\t\t{s}" for s in self.changes(3)]
        if form == "end":
            out.append("\t\treturn go(i sub 1);")
        elif form == "inside":
            g = self.name_("g")
            more = " ".join(self.changes(3, 1)) if rng.random() < 0.4 else ""
            out.append(f"\t\t{g}:=λ(k:!ℕ){{ {more} return go(k); }};")
            out.append(f"\t\treturn {g}(i sub 1);")
        elif form == "turns":
            h = self.name_("h")
            out += [f"\t\tdef {h}(j:!ℕ){{", "\t\t\tif j==0{ return go(i sub 1); }", *[f"\t\t\t{s}" for s in self.changes(6, 2)], f"\t\t\treturn {h}(j sub 1);", "\t\t}",
                    f"\t\treturn {h}({rng.choice(['1', '2', 'i%2'])});"]
        else:
            call = f"({back}):=go(i sub 1);"
            if form == "around":
                out.append(f"\t\tfor l in 0..{rng.choice(['1', '2'])}{{ {call} }}")
            else:
                out.append(f"\t\t{call}")
            out += [f"\t\t{s}" for s in self.changes(3)]
            if form == "twice":
                out += [f"\t\t{call}", *[f"\t\t{s}" for s in self.changes(6, 1)]]
            out.append(f"\t\treturn ({back});")
        out += ["\t}", "\treturn go(n);", "}"]
        return "\n".join(out) + "\n"


def run(command: list[str], work: Path, timeout: int) -> tuple[int, str, str]:
    try:
        ran = subprocess.run(command, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False)
        return ran.returncode, ran.stdout, ran.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def compare(silq: str, slq2d: str, number: int) -> tuple[list[str], dict[str, int]]:
    rng = random.Random(number)
    count = {"same": 0, "not Silq": 0}
    different = []
    with tempfile.TemporaryDirectory(prefix="slq2d-captures-") as folder:
        work = Path(folder)
        good, text = [], "def one(z:!ℕ)lifted⇒z+1;\n"
        for k in range(FUNCTIONS):
            function = Function(rng, f"p{k}").text()
            calls = [f"p{k}({n})" for n in (0, 1, 2, 3)]
            (work / "one.slq").write_text(text.split("\n")[0] + "\n" + function, encoding="utf-8")
            outputs = []
            for call in calls:
                status, output, error = run([silq, f"--run={call}", "one.slq"], work, 60)
                if status:
                    break
                outputs.append((call, output))
            if not outputs:
                count["not Silq"] += 1
                continue
            text += function
            good += outputs
        (work / "captures.slq").write_text(text, encoding="utf-8")
        if not good:
            return different, count
        arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _ in good[1:]]
        status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "captures.slq"], work, 1800)
        if output == "".join(expected for _, expected in good):
            count["same"] += len(good)
            return different, count
        for call, expected in good:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "captures.slq"], work, 1200)
            if output != expected:
                different.append(f"batch {number}: {call}: silq {expected.strip()[:200]!r}, slq2d {output.strip()[:200]!r} {error[:300]!r}")
            else:
                count["same"] += 1
    return different, count


def main() -> int:
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    if sys.argv[3] == "show":
        rng = random.Random(int(sys.argv[4]))
        print("def one(z:!ℕ)lifted⇒z+1;")
        for k in range(FUNCTIONS):
            print(Function(rng, f"p{k}").text(), end="")
        return 0
    first, batches = int(sys.argv[3]), int(sys.argv[4])
    total = {"same": 0, "not Silq": 0}
    found = 0
    for number in range(first, first + batches):
        different, count = compare(silq, slq2d, number)
        for key, value in count.items():
            total[key] += value
        for line in different:
            print(line, flush=True)
        found += len(different)
    print(f"{total['same']} the same, {found} different; {total['not Silq']} functions not Silq", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
