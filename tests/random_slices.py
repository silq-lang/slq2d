#!/usr/bin/env python3
"""Random functions that move the components of vectors around, whole slices at a time, compared with the interpreter.

    python3 tests/random_slices.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_slices.py show NUMBER

Each function has one or two vectors, short ones and long ones, of qubits, bits, numbers, registers, rows of these or
pairs. Slices and components of them change places, in one statement or in several, within one vector, with those of
the other one and with those of one of its rows; functions turn them round; they are copied, set, split off and put
together again; under conditions on a qubit and on a number, and in loops. The places are written out, or known
only to the running program. In D a slice is a view of an array, and nothing of that may be seen.

To see the same with short vectors and small numbers in the layouts of long and large ones:
SLQ2D_LONG_TUPLE=2 SLQ2D_WORD_BITS=1 (see README).
"""
from __future__ import annotations

import random
import subprocess
import sys
import tempfile
from pathlib import Path

FUNCTIONS = 16
HELPERS = """def same[τ:*](x:τ)⇒x;
def flip[n:!ℕ](v:𝔹^n)mfree{ for i in 0..n{ v[i]:=X(v[i]); } return v; }
def turned[τ:*,n:!ℕ](v:τ^n)mfree{ for i in 0..n div 2{ (v[i],v[n-1-i]):=(v[n-1-i],v[i]); } return v; }
def halves[τ:*,n:!ℕ](v:τ^n,const k:!ℕ)mfree{ if 2·k≤n{ (v[0..k],v[k..2·k]):=(v[k..2·k],v[0..k]); } return v; }
def hidden(n:!ℕ){ b:=measure(H(0:𝔹)); return (n+b) sub b; }
"""


class Type:
    """What a component is: q a qubit, b a bit, u and c a quantum and a classical register, n a number, a row or a pair of these."""
    def __init__(self, kind: str, inner: "Type | None" = None, count: int = 0):
        self.kind, self.inner, self.count = kind, inner, count

    def text(self) -> str:
        if self.kind == "row":
            inner = self.inner.text()
            return (f"({inner})" if "×" in inner or "^" in inner else inner) + f"^{self.count}"
        return {"q": "𝔹", "b": "!𝔹", "u": "uint[3]", "c": "!uint[3]", "n": "!ℕ", "pair": "𝔹×!ℕ", "bits": "!𝔹×!ℕ"}[self.kind]

    def value(self, rng: random.Random) -> str:
        if self.kind == "row":
            return "(" + ",".join(self.inner.value(rng) for _ in range(self.count)) + ("," if self.count == 1 else "") + ")"
        return {"q": lambda: str(rng.randrange(2)), "b": lambda: str(rng.randrange(2)), "u": lambda: str(rng.randrange(8)), "c": lambda: str(rng.randrange(8)),
                "n": lambda: str(rng.randrange(10)), "pair": lambda: f"({rng.randrange(2)},{rng.randrange(10)})", "bits": lambda: f"({rng.randrange(2)},{rng.randrange(10)})"}[self.kind]()

    def quantum(self) -> bool:
        return self.kind in ("q", "u", "pair") or self.kind == "row" and self.inner.quantum()


class Variable:
    def __init__(self, name: str, of: Type, count: int):
        self.name, self.of, self.count = name, of, count


class Function:
    def __init__(self, rng: random.Random, name: str):
        self.rng, self.name, self.taken = rng, name, 0
        self.lines: list[str] = []
        self.results: list[str] = []
        self.hidden: dict[str, int] = {}
        self.sure = rng.random() < 0.6  # no superposition but that of the condition
        kinds = ["q", "q", "q", "u", "u", "b", "c", "n", "pair", "bits"]
        of = Type(rng.choice(kinds))
        if rng.random() < 0.35:
            of = Type("row", of, rng.choice([2, 3, 4, 4, 6, 20]))
        count = rng.choice([4, 5, 6, 6, 8, 8, 12, 20, 36, 70] if of.kind != "row" else [2, 3, 4, 6, 20])
        if of.kind == "row" and of.count == 20 and count == 20:
            count = 3
        self.variables = [Variable("x", of, count)]
        if rng.random() < 0.4:
            self.variables.append(Variable("y", of, count if rng.random() < 0.6 else rng.choice([4, 6, 8, 20])))

    def base(self, most: int) -> tuple[str, int]:
        """Where places are counted from: 0, or a variable that only the running program knows."""
        if self.rng.random() < 0.5 or most < 1:
            return "", 0
        fits = [v for v, k in self.hidden.items() if k <= most]
        if fits and self.rng.random() < 0.7:
            name = self.rng.choice(fits)
            return name, self.hidden[name]
        name, value = f"k{len(self.hidden)}", self.rng.randrange(0, most + 1)
        self.hidden[name] = value
        self.lines.append(f"{name}:=hidden({value});")
        return name, value

    def at(self, base: tuple[str, int], place: int) -> str:
        name, value = base
        if not name:
            return str(place)
        return name if place == value else f"{name}+{place - value}" if place > value else f"{name} sub {value - place}"

    def row(self) -> tuple[str, Type, int]:
        """A vector: a variable or one of its rows."""
        v = self.rng.choice(self.variables)
        if v.of.kind == "row" and self.rng.random() < 0.5:
            i = self.rng.randrange(v.count)
            return f"{v.name}[{i}]", v.of.inner, v.of.count
        return v.name, v.of, v.count

    def changed(self, part: str, of: Type, count: int) -> str:
        """A part, or what a function makes of it (`count`: 0 for one component)."""
        k = self.rng.random()
        if not count:
            return f"X({part})" if of.kind == "q" and k < 0.4 else f"same({part})" if k < 0.5 else part
        if k < 0.6:
            return part
        if k < 0.7:
            return f"same({part})"
        if of.kind == "q" and k < 0.8:
            return f"flip({part})"
        return f"turned({part})" if k < 0.93 else f"halves({part},{self.rng.randrange(0, count // 2 + 1)})"

    def places(self, many: int, count: int, length: int) -> list[int] | None:
        """Where `many` parts of `length` components begin that have nothing in common."""
        free = count - many * length
        if free < 0:
            return None
        cuts = sorted(self.rng.randrange(free + 1) for _ in range(many))
        starts = [c + i * length for i, c in enumerate(cuts)]
        self.rng.shuffle(starts)
        return starts

    def statement(self) -> list[str]:
        rng = self.rng
        path, of, count = self.row()
        k = rng.random()
        if k < 0.6:  # parts of the same length change places, in one vector
            length = rng.choice([0, 1, 1, 2, 2, 3, count // 2, count // 2, count // 3])
            many = rng.choice([1, 2, 2, 2, 3])
            starts = self.places(many, count, max(length, 1))
            if starts is None:
                return []
            base = self.base(min(starts))
            parts = [f"{path}[{self.at(base, s)}]" if not length else f"{path}[{self.at(base, s)}..{self.at(base, s + length)}]" for s in starts]
            values = parts[:]
            rng.shuffle(values)
            values = [self.changed(v, of, length) for v in values]
            targets = ",".join(parts)
            rest = ",".join(values)
            if many > 1:
                targets, rest = f"({targets})", f"({rest})"
            return [f"{targets}{'=' if not of.quantum() and rng.random() < 0.5 else ':='}{rest};"]
        if k < 0.75:  # with another vector
            other, of2, count2 = self.row()
            if other == path or other.startswith(path) or path.startswith(other) or of2.text() != of.text():
                return []
            length = rng.choice([1, 2, 3, min(count, count2)])
            if length > min(count, count2):
                return []
            a, b = rng.randrange(count - length + 1), rng.randrange(count2 - length + 1)
            base = self.base(min(a, b))
            p, q = f"{path}[{self.at(base, a)}..{self.at(base, a + length)}]", f"{other}[{self.at(base, b)}..{self.at(base, b + length)}]"
            return [f"({p},{q}):=({self.changed(q, of, length)},{self.changed(p, of, length)});"]
        length = rng.randrange(1, count + 1)
        a = rng.randrange(count - length + 1)
        base = self.base(a)
        part = f"{path}[{self.at(base, a)}..{self.at(base, a + length)}]"
        if k < 0.83:  # a copy, which goes its own way
            self.taken += 1
            r = f"r{self.taken}"
            self.results.append(r)
            copy = part if not of.quantum() and rng.random() < 0.5 else f"dup({part})"
            if rng.random() < 0.2:
                copy = f"turned({copy})"
            lines = [f"{r}:={copy};"]
            i, j = rng.randrange(length), rng.randrange(length)
            if rng.random() < 0.3 and i != j:
                lines.append(f"({r}[{i}],{r}[{j}]):=({r}[{j}],{r}[{i}]);")
            elif rng.random() < 0.3 and of.kind in "qucn":
                lines.append(f"{r}[{i}]:=X({r}[{i}]);" if of.kind == "q" else f"{r}[{i}]+=1;")
            elif rng.random() < 0.3 and not of.quantum():
                lines.append(f"{r}[{i}..{length}]={part[:part.rindex('[')]}[{self.at(base, a + i)}..{self.at(base, a + length)}];")
            elif rng.random() < 0.3 and not of.quantum() and of.kind == "n":
                self.results.append(f"s{self.taken}")
                lines += [f"s{self.taken}:=0;", f"for e in {part}{{ {path}[{self.at(base, a + j)}]=100; s{self.taken}+=e; }}"]
            return lines
        if k < 0.86 and not of.quantum():  # onto itself, a few places on
            b = rng.randrange(count - length + 1)
            base = self.base(min(a, b))
            return [f"{path}[{self.at(base, a)}..{self.at(base, a + length)}]={path}[{self.at(base, b)}..{self.at(base, b + length)}];"]
        if k < 0.9 and not of.quantum():
            return [f"{part}=vector({length},{of.value(rng)}:{of.text()});"]
        if of.kind == "q":
            i = f"{path}[{self.at(base, a)}]"
            return [f"{i}:={'X' if self.sure else rng.choice(['X', 'H'])}({i});"]
        if of.kind in "ucn":
            return [f"{path}[{self.at(base, a)}]+=1;"]
        return [f"{path}:=same({path});"]

    def whole(self) -> list[str]:
        """Statements that take a vector apart and put it together."""
        v = self.rng.choice(self.variables)
        if v.count < 2:
            return []
        k = self.rng.randrange(1, v.count)
        t = v.of.text()
        t = f"({t})" if "×" in t or "^" in t else t
        k1 = self.at(self.base(k), k) if self.rng.random() < 0.3 else str(k)
        if k1 == str(k):
            lines = [f"(h:{t}^{k})~(t:{t}^{v.count - k}):={v.name};"]
        else:
            lines = [f"(h:{t}^({k1}))~(t:{t}[]):={v.name} as {t}[];"]
        n = min(k, v.count - k)
        way = self.rng.randrange(4)
        if way == 0:
            lines += ["(h[0],t[0]):=(t[0],h[0]);"]
        elif way == 1 and k1 == str(k):
            lines += [f"(h[0..{n}],t[0..{n}]):=(t[0..{n}],h[0..{n}]);"]
        elif way == 2 and v.of.kind == "q":
            lines += ["t[0]:=X(t[0]);"]
        elif way == 3 and v.of.kind in "ucn":
            lines += ["h[0]+=1;"]
        return lines + [f"{v.name}:=(h~t) as {t}^{v.count};"]

    def text(self) -> str:
        rng = self.rng
        for v in self.variables:
            t = v.of.text()
            t = f"({t})" if "×" in t or "^" in t else t
            self.lines.append(f"{v.name}:=({','.join(v.of.value(rng) for _ in range(v.count))}):{t}^{v.count};")
            if v.of.kind == "q" and not self.sure:
                i = rng.randrange(v.count)
                self.lines.append(f"{v.name}[{i}]:=H({v.name}[{i}]);")
        for _ in range(rng.choice([2, 3, 3, 4, 5])):
            k, mark = rng.random(), self.taken
            what = self.whole() if k > 0.92 else self.statement()
            if self.taken > mark or not what or k > 0.92:
                self.lines += what
            elif k < 0.12:
                self.lines += ["if q{", *("\t" + w for w in what), "}"]
            elif k < 0.2:
                self.lines += [f"if n={rng.randrange(2)}{{", *("\t" + w for w in what), "}"]
            elif k < 0.3:
                self.lines += [f"for i in 0..{rng.randrange(1, 4)}{{", *("\t" + w for w in what), "}"]
            else:
                self.lines += what
        back = ",".join([v.name for v in self.variables] + self.results)
        return "\n".join([f"def {self.name}_(const q:𝔹,n:!ℕ){{", *("\t" + line for line in self.lines), f"\treturn ({back});", "}"]) + "\n"


def calls(rng: random.Random, name: str) -> list[str]:
    """Functions without parameters that call it."""
    r = [f"def {name}_0(){{ q:=H(0:𝔹); r:={name}_(q,{rng.randrange(2)}); return (q,r); }}\n"]
    if rng.random() < 0.6:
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
    with tempfile.TemporaryDirectory(prefix="slq2d-slices-") as folder:
        work = Path(folder)
        good, bad, text = [], [], HELPERS
        for function, callers in batch(number):
            (work / "one.slq").write_text(HELPERS + function + "".join(callers), encoding="utf-8")
            if run([silq, "one.slq"], work, 60)[0]:
                count["not Silq"] += 1
                continue
            text += function + "".join(callers)
        (work / "slices.slq").write_text(text, encoding="utf-8")
        for name in [line[4:line.index("(")] + "()" for line in text.splitlines() if line.startswith("def f") and not line.split("(")[0].endswith("_") and line[5].isdigit()]:
            status, output, error = run([silq, f"--run={name}", "slices.slq"], work, 60)
            if status >= 0:
                (bad if status else good).append((name, output, said(error)))
        if good:
            arguments = [f"--run={good[0][0]}"] + [f"--and-run={call}" for call, _, _ in good[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "slices.slq"], work, 1800)
            if output == "".join(expected for _, expected, _ in good):
                count["same"] += len(good)
                good = []
        for call, expected, told in good + bad:
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "slices.slq"], work, 1200)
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
