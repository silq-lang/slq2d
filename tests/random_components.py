#!/usr/bin/env python3
"""Random functions that change the components of tuples and vectors, compared with the interpreter.

    python3 tests/random_components.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_components.py show NUMBER

Each function has a tuple or a vector, with others inside, of numbers, bits, qubits and registers, and changes it
component by component: a qubit is measured, a bit becomes a qubit, a component becomes a pair, changes places with
another one or is taken by a function while something else is written there, at indices that are written out or
computed. So the types of the variable change all the time, and what is a value of the program and what is
one in each basis state. (Only what is certain is measured.) The ways that slq2d keeps such a variable have to follow.
"""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 24
HELPERS = """def same[τ:*](x:τ)⇒x;
def pair[τ:*](x:τ)⇒(x,1:!ℕ);
def twoOf(x:𝔹)⇒[x,0:𝔹];
def turned[τ:*,σ:*](x:τ,y:σ)⇒(y,x);
"""


class Part:
    """What a component is: n a number, b a bit, q a qubit, c a classical register, u a quantum one, t a tuple, v a vector."""
    def __init__(self, kind: str, parts: list["Part"] | None = None, width: int = 0, certain: bool = True):
        self.kind, self.parts, self.width, self.certain = kind, parts, width, certain

    def quantum(self) -> bool:
        return self.kind in "qu" or any(p.quantum() for p in self.parts or [])

    def sure(self) -> bool:
        return self.certain and all(p.sure() for p in self.parts or [])

    def alike(self) -> str:
        return self.kind + str(self.width) + "".join(p.alike() for p in self.parts or []) + "."

    def measured(self) -> "Part":
        return Part({"q": "b", "u": "c"}.get(self.kind, self.kind), [p.measured() for p in self.parts] if self.parts is not None else None, self.width)

    def places(self, path: str) -> list[tuple[str, "Part"]]:
        r = [(path, self)]
        for i, p in enumerate(self.parts or []):
            r += p.places(f"{path}[{i}]")
        return r


class Function:
    def __init__(self, rng: random.Random, name: str):
        self.rng, self.name = rng, name
        self.gates = rng.random() < 0.7
        self.lines: list[str] = []
        self.taken = 0
        self.results: list[str] = []

    def leaf(self) -> tuple[str, Part]:
        k = self.rng.randrange(8)
        if k == 0:
            return f"{self.rng.randrange(5)}:!ℕ", Part("n")
        if k == 1:
            return f"{self.rng.randrange(2)}:!𝔹", Part("b")
        if k in (2, 3):
            return f"{self.rng.randrange(2)}:𝔹", Part("q")
        if k == 4 and self.gates:
            return f"H({self.rng.randrange(2)}:𝔹)", Part("q", certain=False)
        if k == 5:
            w = self.rng.choice([2, 3])
            return f"{self.rng.randrange(4)}:!uint[{w}]", Part("c", width=w)
        if k == 6:
            w = self.rng.choice([2, 3])
            return f"{self.rng.randrange(4)}:uint[{w}]", Part("u", width=w)
        return "dup(q)", Part("q", certain=False)

    def value(self, depth: int) -> tuple[str, Part]:
        k = self.rng.random()
        if depth and k < 0.25:
            many = self.rng.choice([1, 2, 2, 3])
            what = [self.value(depth - 1) for _ in range(many)]
            return "(" + ",".join(w[0] for w in what) + ("," if many == 1 else "") + ")", Part("t", [w[1] for w in what])
        if depth and k < 0.5:
            many = self.rng.choice([1, 2, 3])
            text, part = self.value(depth - 1)
            return "[" + ",".join([text] * many) + "]", Part("v", [Part(part.kind, part.parts, part.width, part.certain) for _ in range(many)])
        return self.leaf()

    def change(self, path: str, p: Part, fixed: bool) -> tuple[list[str], Part] | None:
        """Statements that change the component, and what it is then (`fixed`: of the same type)."""
        rng = self.rng
        ways: list[tuple[list[str], Part]] = []
        same = Part(p.kind, p.parts, p.width, p.certain)
        unsure = Part(p.kind, p.parts, p.width, False)
        if p.kind == "q":
            ways += [([f"{path}:=X({path});"], same), ([f"if q{{ {path}:=X({path}); }}"], unsure), ([f"if {path}{{ phase({rng.choice(['π', 'π/4', '1'])}); }}"], same)]
            if self.gates:
                ways += [([f"{path}:=H({path});"], unsure), ([f"if q{{ {path}:=H({path}); }}"], unsure)]
        elif p.kind == "u":
            ways += [([f"{path}+=1;"], same), ([f"if q{{ {path}+=2; }}"], unsure), ([f"{path}[{rng.randrange(p.width)}]:=X({path}[0]);" if p.width < 1 else f"{path}[0]:=X({path}[0]);"], same)]
            if self.gates:
                ways += [([f"{path}[1]:=H({path}[1]);"], unsure)]
        elif p.kind == "n":
            ways += [([f"{path}+={rng.randrange(1, 4)};"], same), ([f"{path}={rng.randrange(9)};"], same)]
        elif p.kind == "b":
            ways += [([f"{path}={rng.randrange(2)}:!𝔹;"], same)]
        elif p.kind == "c":
            ways += [([f"{path}+=1;"], same)]
        elif p.parts and len(p.parts) > 1:
            i, j = rng.sample(range(len(p.parts)), 2)
            if not fixed or p.parts[i].alike() == p.parts[j].alike():
                parts = list(p.parts)
                parts[i], parts[j] = parts[j], parts[i]
                ways += [([f"({path}[{i}],{path}[{j}]):=({path}[{j}],{path}[{i}]);"], Part(p.kind if p.parts[i].alike() == p.parts[j].alike() else "t", parts))] * 2
        if p.kind == "v" and len({x.alike() for x in p.parts}) == 1 and p.parts[0].kind in "qun":
            k = rng.randrange(len(p.parts))
            f = {"q": f"{path}[k]:=X({path}[k]);", "u": f"{path}[k]+=1;", "n": f"{path}[k]+=1;"}[p.parts[0].kind]
            ways += [([f"k:={k};", f], same)] * 2
        ways += [([f"{path}:=same({path});"], same)]
        if fixed:
            return rng.choice(ways)
        if p.quantum() and p.sure() and self.gates:
            ways += [([f"{path}:=measure({path});"], p.measured())] * 3
        if p.kind == "b" and self.gates:
            ways += [([f"{path}:=H({path});"], Part("q", certain=False))] * 2
        new, part = self.value(1)
        self.taken += 1
        ways += [([f"{path}:=({path},{new});"], Part("t", [p, part])), ([f"{path}:=({new},{path});"], Part("t", [part, p])), ([f"{path}:=pair({path});"], Part("t", [p, Part("n")])),
                 ([f"({path},f{self.taken}):=({new},()⇒{path});"], part), ([f"({path},f{self.taken}):=({new},()⇒{path});"], part)]
        if p.kind == "q":
            ways += [([f"{path}:=[{path},1:𝔹];"], Part("v", [p, Part("q")])), ([f"{path}:=twoOf({path});"], Part("v", [p, Part("q")]))]
        if p.kind == "u":
            ways += [([f"{path}:={path} as 𝔹^{p.width};"], Part("v", [Part("q", certain=p.certain) for _ in range(p.width)]))]
        if p.kind in "tv" and len(p.parts) == 2:
            ways += [([f"{path}:=turned({path}[0],{path}[1]);"], Part("t", p.parts[::-1])), ([f"{path}:=({path}[1],{path}[0]);"], Part("t", p.parts[::-1]))]
        if p.kind == "v" and p.parts[0].kind == "q":
            ways += [([f"{path}:={path}~[0:𝔹];"], Part("v", [*p.parts, Part("q")]))]
        way = rng.choice(ways)
        if "()⇒" in way[0][0]:
            self.results.append(f"f{self.taken}()")
        return way

    def put(self, whole: Part, path: str, new: Part, at: str) -> Part:
        """`whole`, which is at `at`, with `new` at `path`."""
        if path == at:
            return new
        rest = path[len(at) + 1:]
        i = int(rest[:rest.index("]")])
        parts = list(whole.parts)
        parts[i] = self.put(parts[i], path, new, f"{at}[{i}]")
        kind = whole.kind if whole.kind == "t" or len({p.alike() for p in parts}) == 1 else "t"
        return Part(kind, parts)

    def step(self, whole: Part, name: str, fixed: bool = False) -> tuple[list[str], Part]:
        path, p = self.rng.choice(whole.places(name))
        if fixed and path == name and self.rng.random() < 0.8 and whole.parts:
            path, p = self.rng.choice(whole.places(name)[1:])
        lines, new = self.change(path, p, fixed)
        return lines, self.put(whole, path, new, name)

    def text(self) -> str:
        rng = self.rng
        lines = []
        variables = {}
        for name in ["a", "b"][:rng.choice([1, 1, 2])]:
            value, part = self.value(2)
            while part.kind not in "tv":
                value, part = self.value(2)
            lines.append(f"{name}:={value};")
            variables[name] = part
        for _ in range(rng.choice([2, 3, 4, 5, 6])):
            name = rng.choice(list(variables))
            k = rng.random()
            if k < 0.7:
                what, variables[name] = self.step(variables[name], name)
                lines += what
            elif k < 0.8:
                what, part = self.step(variables[name], name, True)
                lines += [f"for i in 0..{rng.randrange(1, 3)}{{", *("\t" + w for w in what), "}"]
                variables[name] = part
            elif k < 0.88:
                what, part = self.step(variables[name], name, True)
                lines += [f"if n={rng.randrange(2)}{{", *("\t" + w for w in what), "}"]
                variables[name] = part
            elif k < 0.94 and len(variables) == 2:
                lines.append("(a,b):=(b,a);")
                variables["a"], variables["b"] = variables["b"], variables["a"]
            else:
                lines.append(f"{name}:=same({name});")
        back = ",".join([*variables, *self.results])
        return "\n".join([f"def {self.name}_(const q:𝔹,n:!ℕ){{", *("\t" + line for line in lines), f"\treturn ({back});", "}"]) + "\n"


def calls(rng: random.Random, name: str) -> list[str]:
    """Functions without parameters that call it."""
    r = [f"def {name}_0(){{ q:=H(0:𝔹); r:={name}_(q,{rng.randrange(2)}); return (q,r); }}\n"]
    if rng.random() < 0.5:
        r.append(f"def {name}_1(){{ q:={rng.randrange(2)}:𝔹; r:={name}_(q,{rng.randrange(2)}); return (q,r); }}\n")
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
    with tempfile.TemporaryDirectory(prefix="slq2d-components-") as folder:
        work = Path(folder)
        good, bad, text = [], [], HELPERS
        for function, callers in batch(number):
            (work / "one.slq").write_text(HELPERS + function + "".join(callers), encoding="utf-8")
            if run([silq, "one.slq"], work, 60)[0]:
                count["not Silq"] += 1
                continue
            text += function + "".join(callers)
        (work / "components.slq").write_text(text, encoding="utf-8")
        for name in [line[4:line.index("(")] + "()" for line in text.splitlines() if line.startswith("def f") and not line.split("(")[0].endswith("_")]:
            status, output, error = run([silq, f"--run={name}", "components.slq"], work, 60)
            if status >= 0:
                (bad if status else good).append((name, output, said(error)))
        if good:
            arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _, _ in good[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "components.slq"], work, 1800)
            if output == "".join(expected for _, expected, _ in good):
                count["same"] += len(good)
                good = []
        for call, expected, told in good + bad:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "components.slq"], work, 1200)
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
