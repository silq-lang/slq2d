#!/usr/bin/env python3
"""Random values of unions that bind numbers, and what the numbers are, compared with the interpreter.

    python3 tests/random_unions.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_unions.py show NUMBER

`vector(c+a+b,0:𝔹)` is a value of `⋃[k:!ℕ][n:!ℕ]. 𝔹^(c+k+n)`, and a function of a `𝔹^(c+k+n)` for any `k` and `n` can
say what they are: `a` and `b`, which the frontend finds in the types. Here lengths and types are made up, sums of
products of what the union binds and of the parameters of a function, which is given the same numbers each time or not.
Values become values of the union where they are defined, as arguments, as results, in arrays and tuples and in blocks.

Where the simulator says that it cannot determine the value of something bound, nothing is compared.
"""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 12
HELPERS = """def hidden(n:!ℕ){ b:=measure(H(0:𝔹)); return (n+b) sub b; }
"""
SAYS_NOTHING = "cannot determine the value of"


class Function:
    """`def NAME(a:!ℕ,b:!ℕ,c:!ℕ){ … }`: one to three values of a union, and what the numbers are that it binds."""

    def __init__(self, rng: random.Random, name: str):
        self.rng = rng
        self.name = name
        self.bound = ["k", "n", "m"][: rng.choice([1, 2, 2, 2, 3])]
        self.element = rng.choice(["𝔹", "𝔹", "!𝔹", "!ℕ", "uint[2]"])
        self.quantum = not self.element.startswith("!")
        # What the lengths are sums of: products of what is bound, of parameters and numbers.
        self.sums = [self.terms(self.bound)]
        for _ in range(rng.choice([0, 0, 0, 1, 1, 2])):
            self.sums.insert(rng.randrange(len(self.sums) + 1), self.terms(rng.sample(self.bound, rng.randrange(1, len(self.bound) + 1))))
        self.lines: list[str] = []

    def terms(self, names: list[str]) -> list[str]:
        rng = self.rng
        terms = [name if rng.random() < 0.6 else f"{rng.choice(['2', '3', 'c'])}·{name}" for name in names]
        if len(names) > 1 and rng.random() < 0.3:
            terms[0] = f"{names[0]}·{names[1]}"
        for _ in range(rng.choice([0, 1, 1, 2])):
            terms.append(rng.choice(["c", "c", "1", "2", "a", rng.choice(names), f"2·{rng.choice(names)}"]))
        rng.shuffle(terms)
        return terms

    def sum(self, terms: list[str]) -> str:
        """The terms, added up in some order of the additions."""
        terms = list(terms)
        while len(terms) > 1:
            i = 0 if self.rng.random() < 0.7 else self.rng.randrange(len(terms) - 1)
            left, right = terms[i], terms[i + 1]
            terms[i: i + 2] = [f"({left}+{right})" if len(terms) > 2 and self.rng.random() < 0.6 else f"{left}+{right}"]
        return terms[0]

    def member(self, names: dict[str, str] | None = None) -> str:
        """The type of a member, `𝔹^(c+k+n)`."""
        parts = [f"{self.element}^({self.written[i]})" for i in range(len(self.sums))]
        return "×".join(parts) if len(parts) > 1 else parts[0]

    def union(self) -> str:
        rng = self.rng
        how = rng.random()
        if how < 0.6:
            binders = "".join(f"[{name}:!ℕ]" for name in self.bound)
        elif how < 0.8:
            binders = "[" + ",".join(f"{name}:!ℕ" for name in self.bound) + "]"
        else:
            return "".join(f"⋃[{name}:!ℕ]. " for name in self.bound) + self.member()
        return f"⋃{binders}. {self.member()}"

    def value(self) -> str:
        """Something that is a value of the union, with numbers of its own for what is bound."""
        rng = self.rng
        given = {name: rng.choice(["a", "b", "b", "(a+1)", "(a+b)", "2", "(b+c)", "(2·a)", "(b sub 1)", "c"]) for name in self.bound}
        start = rng.choice(["0", "1"])
        parts = []
        for terms in self.sums:
            terms = ["·".join(given.get(factor, factor) for factor in term.split("·")) for term in terms]
            if rng.random() < 0.25:
                rng.shuffle(terms)
            parts.append(f"vector({self.sum(terms)},{start}:{self.element})")
        return f"({','.join(parts)})" if len(parts) > 1 else parts[0]

    def text(self) -> str:
        rng = self.rng
        self.written = [self.sum(terms) for terms in self.sums]
        union, member = self.union(), self.member()
        names = ",".join(self.bound)
        head = "".join(f"[{name}:!ℕ]" for name in self.bound) if rng.random() < 0.5 else "[" + ",".join(f"{name}:!ℕ" for name in self.bound) + "]"
        says = f"def what{head}(const y:{member})lifted⇒({names},7);"
        one, two = self.value(), self.value()
        gone = lambda *names: " " + " ".join(f"measure({name});" for name in names) if self.quantum else ""
        # (The same types for another parameter: `d` for `c`.)
        other = lambda text: text.replace("c", "d")
        inner = f"def what{head}(const y:{other(member)})lifted⇒({names},7); return what(y);"
        ways = {
            "stated": lambda: f"y:={one}:{union}; r:=what(y);{gone('y')}",
            "defined": lambda: f"x:={one}; y:=x:{union}; r:=what(y);{gone('y')}",
            "given": lambda: f"def of(const y:{union})⇒what(y); x:={one}; r:=of(x);{gone('x')}",
            "dependent": lambda: f"def of(d:!ℕ,const y:{other(union)}){{ {inner} }} x:={one}; r:=of(c,x);{gone('x')}",
            "square": lambda: f"def of[d:!ℕ](const y:{other(union)}){{ {inner} }} x:={one}; r:=of[c](x);{gone('x')}",
            "result": lambda: f"def give():{union}{{ return {one}; }} y:=give(); r:=what(y);{gone('y')}",
            "pair": lambda: f"y:=({one},{two}):({union})^2; (p,q):=y; r:=(what(p),what(q));{gone('p', 'q')}",
            "block": lambda: f"y:=if a==2 then {one}:{union} else {two}:{union}; r:=what(y);{gone('y')}",
            "assigned": lambda: f"y:={one}:{union}; z:=(y,1):({union})×!ℕ; (p,q):=z; r:=(what(p),q);{gone('p')}",
        }
        if not self.quantum:
            ways["returned"] = lambda: f"def give(d:!ℕ):{other(union)}{{ return {other(one)}; }} y:=give(c); r:=what(y);"
            ways["array"] = lambda: f"ys:=[]:({union})[]; ys~=[{one}]; ys~=[{two}]; r:=[what(y) for y in ys];"
            ways["tuple"] = lambda: f"ys:=({one},{two}):({union})[]; r:=[what(y) for y in ys];"
            ways["rounds"] = lambda: (f"ys:=[]:({union})[]; for i in 0..3{{ ys~=[{one.replace('a', '(a+i)')}]; }} r:=[what(y) for y in ys];")
            ways["written"] = lambda: f"ys:=({one},{one}):({union})[]; ys[1]={two}; r:=[what(y) for y in ys];"
        body = ways[rng.choice(sorted(ways))]()
        return f"def {self.name}(a:!ℕ,b:!ℕ,c:!ℕ){{\n\t{says}\n\t{body}\n\treturn r;\n}}\n"


def calls(rng: random.Random, name: str) -> list[str]:
    """One function that calls it, always with the same numbers, or two with other ones, which only the running program knows or not."""
    result = []
    c = rng.randrange(1, 6)
    known = rng.random() < 0.6
    for k in range(rng.choice([1, 1, 2])):
        numbers = [rng.randrange(1, 5), rng.randrange(1, 5), c if rng.random() < 0.6 else rng.randrange(1, 6)]
        given = [str(n) if known or rng.random() < 0.4 else f"hidden({n})" for n in numbers]
        result.append(f"def {name}_{k}()⇒{name}({','.join(given)});\n")
    return result


def batch(number: int) -> list[tuple[str, list[str]]]:
    rng = random.Random(number)
    return [(Function(rng, f"f{k}").text(), calls(rng, f"f{k}")) for k in range(FUNCTIONS)]


def run(command: list[str], work: Path, limit: int) -> tuple[int, str, str]:
    try:
        result = subprocess.run(command, cwd=work, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return -1, "", "too long"
    return result.returncode, result.stdout, result.stderr


def said(error: str) -> str:
    return next((line.split("error: ", 1)[1] for line in error.splitlines() if "error: " in line), "")


def compare(silq: str, slq2d: str, number: int) -> tuple[list[str], dict[str, int]]:
    count = {"same": 0, "fail": 0, "not Silq": 0, "not said": 0}
    different: list[str] = []
    with tempfile.TemporaryDirectory(prefix="slq2d-unions-") as folder:
        work = Path(folder)
        good, bad, text = [], [], HELPERS
        for function, callers in batch(number):
            (work / "one.slq").write_text(HELPERS + function + "".join(callers), encoding="utf-8")
            if run([silq, "one.slq"], work, 60)[0]:
                count["not Silq"] += 1
                continue
            text += function + "".join(callers)
        (work / "unions.slq").write_text(text, encoding="utf-8")
        for name in [line[4:line.index("(")] + "()" for line in text.splitlines() if line.startswith("def f") and "_" in line.split("(")[0]]:
            status, output, error = run([silq, f"--run={name}", "unions.slq"], work, 60)
            if SAYS_NOTHING in error:
                count["not said"] += 1
            elif status >= 0:
                (bad if status else good).append((name, output, said(error)))
        if good:
            arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _, _ in good[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "unions.slq"], work, 1800)
            if output == "".join(expected for _, expected, _ in good):
                count["same"] += len(good)
                good = []
        for call, expected, told in good + bad:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "unions.slq"], work, 1200)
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
    total = {"same": 0, "fail": 0, "not Silq": 0, "not said": 0}
    found = 0
    for number in range(first, first + batches):
        different, count = compare(silq, slq2d, number)
        for key, value in count.items():
            total[key] += value
        for line in different:
            print(line, flush=True)
        found += len(different)
    print(f"{total['same']} the same, {total['fail']} fail the same, {found} different; {total['not said']} that the simulator does not know, "
          f"{total['not Silq']} functions not Silq", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
