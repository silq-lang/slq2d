"""Random functions on a superposition that return under quantum conditions and
print: what follows such a condition comes after both of its blocks, whichever
of them returns, in what is printed and in what fails first, and classical
variables, qubits, registers and arrays go on as the block left them that did
not return. The conditions stand inside one another, one after the other and in
loops. What slq2d prints has to be what the simulator does, and so has the
place where both fail.

    python3 tests/random_returns.py SILQ SLQ2D FIRST COUNT

A batch is a file of functions. The same number makes the same batch."""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 12  # in a batch
HELPERS = """def less(k:!ℕ)lifted:!ℕ{ return k sub 1; }
def next(const x:int[8])lifted:int[8]{ return x+1; }
def turned(p:𝔹){ p:=H(p); return p; }
def told(p:𝔹,k:!ℕ){ print(k); return X(p); }
"""


class Function:
    """One function: `const` qubits to branch on; a qubit, a number, an array and classical numbers to change."""

    def __init__(self, rng: random.Random, name: str):
        self.rng = rng
        self.name = name
        self.said = 0   # numbers printed so far
        self.inner = 0  # functions defined so far
        self.gates = 0  # gates H so far, by how often they can run
        self.silent = rng.random() < 0.35  # prints nothing: then what follows a condition can be done in its blocks
        self.fails = not self.silent and rng.random() < 0.3  # whether something in it can fail

    def condition(self) -> str:
        return self.rng.choice(["a", "b", "c", "a", "b", "c", "¬a", "a&&b", "a||c", "b==c", "a≠b"])

    def classical(self) -> str:
        rng = self.rng
        options = ["k+=1;", "k=(k*2+1)%7;", "m+=k;", "m=(m+3)%5;", "k+=m;", "(k,m):=(m,k);", "ks[0]+=1;", "ks~=[k];", "ks[0]=m;", "k=ks[0];"]
        if self.fails:
            options += ["m=k sub 2;", "k=less(m);", "assert(k<9);", "k=6 div (m+1);", "k=6 div m;"]
        return rng.choice(options)

    def quantum(self, times: int) -> str:
        rng = self.rng
        options = ["p:=X(p);", "x+=1;", "x+=k as !int[8];", "x+=next(3:!int[8]);", "xs[1]:=X(xs[1]);", "(xs[0],xs[2]):=(xs[2],xs[0]);", "x-=2;",
                   f"if {self.condition()}{{ x+={rng.choice(['1', '3', 'k as !int[8]'])}; }}", f"if {self.condition()}{{ xs[0]:=X(xs[0]); }}", "if p{ x+=1; }",
                   "p:=X(p);" if self.silent else "p:=told(p,k);", f"if {self.condition()}{{ p:=X(p); }}else{{ xs[2]:=X(xs[2]); }}"]
        one = rng.randrange(3)
        gates = ["p:=H(p);", f"xs[{one}]:=H(xs[{one}]);", "p:=turned(p);"] if self.gates + times <= 4 else []
        r = rng.choice(options + gates)
        if r in gates:
            self.gates += times
        return r

    def printed(self) -> str:
        self.said += 1
        return self.rng.choice([f"print({self.said});", f"print({self.said});", f"print(({self.said},k));", f"print([{self.said},k,m]);", f"print(({self.said},ks));"])

    def back(self) -> str:
        return f"return (p,x,xs,{self.rng.choice(['k', 'm', 'k+m', 'ks[0]', '7'])} as int[8]);"

    def statements(self, classical: bool, times: int, most: int = 3) -> list[str]:
        rng = self.rng
        r = []
        for _ in range(rng.randint(0, most)):
            roll = rng.random()
            r.append(self.printed() if roll < 0.4 and not self.silent else self.classical() if roll < 0.65 and classical else self.quantum(times))
        return r

    def block(self, depth: int, classical: bool, times: int, returns: bool) -> tuple[list[str], bool]:
        """The statements of a block, and whether it always returns. `classical`: classical variables can change in it."""
        lines, ended = self.body(depth, classical, times, 2)
        if returns and not ended:
            lines.append(self.back())
            ended = True
        return lines, ended

    def branch(self, depth: int, classical: bool, times: int) -> tuple[list[str], bool]:
        """A quantum condition."""
        rng = self.rng
        first, second = rng.choice([(True, False), (False, True), (False, True), (False, True), (False, False), (True, True)])
        # (What a block does to a classical variable makes it a quantum one, where both go on.)
        then, ends = self.block(depth + 1, classical and (first or second), times, first)
        othw, stops = self.block(depth + 1, classical and (first or second), times, second)
        lines = [f"if {self.condition()}{{", *[f"\t{line}" for line in then]]
        if othw or rng.random() < 0.3:
            lines += ["}else{", *[f"\t{line}" for line in othw]]
        else:
            stops = False
        return [*lines, "}"], ends and stops

    def around(self, depth: int, classical: bool, times: int) -> tuple[list[str], bool]:
        """A quantum condition in something else: a classical condition, a block that is undone afterwards, or behind a function
        that is defined there and holds what the variables are."""
        rng = self.rng
        roll = rng.random()
        if roll < 0.5:
            then, ends = self.block(depth + 1, classical, times, rng.random() < 0.15)
            othw, stops = self.block(depth + 1, classical, times, rng.random() < 0.15)
            lines = [f"if {rng.choice(['k%2==0', 'm<2', 'n==1', 'k≠m', 'ks[0]>1'])}{{", *[f"\t{line}" for line in then]]
            if othw:
                return [*lines, "}else{", *[f"\t{line}" for line in othw], "}"], ends and stops
            return [*lines, "}"], False
        if roll < 0.75:
            i, j = rng.sample(range(3), 2)
            what = rng.choice([f"xs[{i}]:=X(xs[{i}]);", f"if xs[{i}]{{ xs[{j}]:=X(xs[{j}]); }}", "x+=k as !int[8];", f"if {self.condition()}{{ x+=2; }}"])
            return [f"with{{ {what} }}do{{ {rng.choice(['p:=X(p);', 'if x<3{ p:=X(p); }', f'if xs[{i}]{{ p:=X(p); }}', 'if xs[1]&&a{ p:=X(p); }'])} }}"], False
        self.inner += 1
        name = f"g{self.inner}"
        lines = [rng.choice([f"def {name}(y:int[8]){{ y+=k as !int[8]; if {self.condition()}{{ y+=1; }} return y; }}",
                             f"{name}:=(y:int[8]){{ y+=(k+ks[0]) as !int[8]; return y; }};"])]
        if classical:
            lines += self.statements(classical, times, 1)
        inner, ended = self.branch(depth + 1, classical, times)
        return [*lines, f"x:={name}(x);", *inner], ended

    def body(self, depth: int, classical: bool, times: int, most: int = 3) -> tuple[list[str], bool]:
        rng = self.rng
        lines = self.statements(classical, times, most)
        for _ in range(rng.choice([1, 1, 2, 3] if depth == 0 else [0, 0, 1] if depth == 1 else [0, 0, 0, 1] if depth == 2 else [0])):
            if depth < 2 and rng.random() < 0.25:
                inner, ended = self.around(depth, classical, times)
                lines += inner
                if ended:
                    return lines, True
            elif depth == 0 and rng.random() < 0.2:
                inner, _ = self.body(depth + 1, classical, times * 2, 2)
                lines += [f"for i in 0..{rng.choice(['2', 'n%3'])}{{", *[f"\t{line}" for line in inner], "}"]
            else:
                inner, ended = self.branch(depth, classical, times)
                lines += inner
                if ended:
                    return lines, True
            lines += self.statements(classical, times, 2)
        return lines, False

    def text(self) -> str:
        lines, ended = self.body(0, True, 1)
        if not ended:
            lines.append(self.back())
        return "\n".join([f"def {self.name}(const a:𝔹,const b:𝔹,const c:𝔹,p:𝔹,x:int[8],xs:𝔹^3,n:!ℕ){{", "\tk:=n; m:=1; ks:=[n,2];", *[f"\t{line}" for line in lines], "}"]) + "\n"


def calls(rng: random.Random, name: str) -> list[str]:
    """Functions without parameters that call one: on a superposition of what it branches on, on basis states, and on some of both."""
    r = []
    for k, bits in enumerate((["H(0:𝔹)"] * 3, *[[rng.choice(["0:𝔹", "1:𝔹", "H(0:𝔹)"]) for _ in range(3)] for _ in range(3)])):
        r.append(f"def {name}_{k}(){{ a:={bits[0]}; b:={bits[1]}; c:={bits[2]}; r:={name}(a,b,c,{rng.choice(['0:𝔹', '1:𝔹', 'H(1:𝔹)'])},"
                 f"{rng.choice(['0', '5'])}:int[8],vector(3,{rng.choice(['0', '1'])}:𝔹),{rng.randrange(4)}); return (a,b,c,r); }}\n")
    return r


def run(command: list[str], work: Path, timeout: int) -> tuple[int, str, str]:
    try:
        ran = subprocess.run(command, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False)
        return ran.returncode, ran.stdout, ran.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def said(error: str) -> str:
    """The first line of an error, with its place."""
    return next((line for line in error.splitlines() if "error" in line), "")


def batch(number: int) -> list[tuple[str, list[str]]]:
    rng = random.Random(number)
    return [(Function(rng, f"f{k}").text(), calls(rng, f"f{k}")) for k in range(FUNCTIONS)]


def compare(silq: str, slq2d: str, number: int) -> tuple[list[str], dict[str, int]]:
    count = {"same": 0, "fail": 0, "not Silq": 0}
    different: list[str] = []
    with tempfile.TemporaryDirectory(prefix="slq2d-returns-") as folder:
        work = Path(folder)
        good, bad, text = [], [], HELPERS
        for function, callers in batch(number):
            (work / "one.slq").write_text(HELPERS + function + "".join(callers), encoding="utf-8")
            if run([silq, "one.slq"], work, 60)[0]:
                count["not Silq"] += 1
                continue
            text += function + "".join(callers)
        (work / "returns.slq").write_text(text, encoding="utf-8")
        for name in [line[4:line.index("(")] + "()" for line in text.splitlines() if line.startswith("def f") and "_" in line.split("(")[0]]:
            status, output, error = run([silq, f"--run={name}", "returns.slq"], work, 60)
            # (The simulator can fail where all basis states have returned, if a block has made an array longer.)
            if status >= 0 and "encountered quantum-dependent tuple length" not in error:
                (bad if status else good).append((name, output, said(error)))
        if good:
            arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _, _ in good[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "returns.slq"], work, 1800)
            if output == "".join(expected for _, expected, _ in good):
                count["same"] += len(good)
                good = []
        for call, expected, told in good + bad:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "returns.slq"], work, 1200)
            if (output, said(error)) != (expected, told):
                different.append(f"batch {number}: {call}: silq {expected.strip()[:300]!r} {told!r}, slq2d {output.strip()[:300]!r} {said(error) or error[:300]!r}")
            else:
                count["fail" if told else "same"] += 1
    return different, count


def main() -> int:
    if sys.argv[1] == "show":
        print(HELPERS + "".join(function + "".join(callers) for function, callers in batch(int(sys.argv[2]))), end="")
        return 0
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, batches = int(sys.argv[3]), int(sys.argv[4])
    total = {"same": 0, "fail": 0, "not Silq": 0}
    found = 0
    for number in range(first, first + batches):
        different, count = compare(silq, slq2d, number)
        for key, value in count.items():
            total[key] += value
        for line in different:
            print(line, flush=True)
        found += len(different)
    print(f"{total['same']} the same, {total['fail']} fail the same, {found} different; {total['not Silq']} functions not Silq", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
