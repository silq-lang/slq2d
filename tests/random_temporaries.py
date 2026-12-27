#!/usr/bin/env python3
"""Random Silq programs that compute values from registers in superposition, use them and take them back.

    python3 tests/random_temporaries.py SILQ SLQ2D FIRST COUNT [DIRECTORY]

runs COUNT programs, numbered from FIRST, through the simulator and through slq2d and compares the whole state, and where a
program fails, where and how. A program has registers of two to four qubits and a few qubits, and defines variables from them
(`s:=x+y;`, `t:=f(s);`), turns phases by these, changes registers that nothing depends on, and forgets the variables again:
with the value that they were made with, with another one that is the same, now and then with a wrong one, or without a word,
as a block, a round of a loop or a function ends. slq2d finds out which of these variables no row has to hold and which
values need not be computed again. Each program also runs with gates that wait and on several threads, where the amplitudes
have to be the same but for their last digits. Programs that differ are kept in DIRECTORY."""
from __future__ import annotations

import cmath
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

THREADS = {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}
SETTINGS = [{"SLQ_FULL_ROWS": "0", "SLQ_CHECK": "1"},
            {"SLQ_FULL_ROWS": "1", "SLQ_CHECK": "1"},
            {"SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1", "SLQ_PASS_BITS": "2"},
            {"SLQ_FULL_ROWS": "4", "SLQ_CHECK": "1", **THREADS}]

HEAD = """def sq(const a:uint[N])lifted:uint[N]{ return a·a; }
def low(const a:uint[N])lifted:𝔹{ return a[0]; }
def least(const a:uint[N],const b:uint[N])lifted:uint[N]{ if a<b { return a; } return b; }
def loud(const a:uint[N],k:!ℕ)lifted:uint[N]{ r:=0:uint[N]; for i in 0..k { r+=a; } return r; }
"""


class Maker:
    """Makes up one program. What is there is known by name: `x`, `y`, `z` are registers and `b`, `c` qubits; `t0`, `t1` … are
    the variables that it makes, each with what it was made of, and what that depends on."""

    def __init__(self, number: int):
        self.rng = random.Random(f"temporaries {number}")
        self.width = self.rng.choice([2, 2, 3])
        self.names = 0
        self.wrong = self.rng.random() < 0.08  # (one that fails)
        self.made: dict[str, tuple[str, set[str], str]] = {}  # its value, what that mentions, and whether it is `word` or `bit`

    def words(self, without=()):
        return [v for v in ("x", "y", *(t for t, m in self.made.items() if m[2] == "word")) if v not in without]

    def bits(self, without=()):
        return [v for v in ("b", "c", *(t for t, m in self.made.items() if m[2] == "bit")) if v not in without]

    def word(self, depth=0, without=()) -> str:
        rng = self.rng
        a = rng.choice(self.words(without))
        kind = rng.randrange(10) if depth < 2 else 0
        n = self.width
        if kind <= 1:
            return a if depth else f"{a}+{rng.randrange(1, 2 ** n)}"
        if kind == 2:
            return f"({self.word(depth + 1, without)}+{self.word(depth + 1, without)})"
        if kind == 3:
            return f"({self.word(depth + 1, without)}-{a})"
        if kind == 4:
            return f"({a}·{rng.randrange(2, 7)})"
        if kind == 5:
            return f"({a}⊕{rng.choice(self.words(without))})"
        if kind == 6:
            return f"sq({a})"
        if kind == 7:
            return f"least({a},{self.word(depth + 1, without)})"
        if kind == 8:
            return f"loud({a},{rng.randrange(0, 4)})"
        return f"({a} div {rng.randrange(1, 4)})"

    def bit(self, depth=0, without=()) -> str:
        rng = self.rng
        kind = rng.randrange(9) if depth < 2 else 0
        a = rng.choice(self.words(without))
        q = rng.choice(self.bits(without)) if self.bits(without) else f"low({a})"
        if kind == 0:
            return q if depth else f"!{q}"
        if kind == 1:
            return f"{a}[{rng.randrange(self.width)}]" if depth else f"dup({a}[{rng.randrange(self.width)}])"
        if kind == 2:
            return f"({self.bit(depth + 1, without)}∧{self.bit(depth + 1, without)})"
        if kind == 3:
            return f"({q}⊕{self.bit(depth + 1, without)})"
        if kind == 4:
            return f"({a}<{rng.randrange(1, 2 ** self.width)})"
        if kind == 5:
            return f"({a}={self.word(depth + 1, without)})"
        if kind == 6:
            return f"low({a})"
        if kind == 7:
            return f"(!{self.bit(depth + 1, without)})"
        return f"({self.word(depth + 1, without)}≥{a})"

    @staticmethod
    def mentioned(text: str) -> set[str]:
        return set(re.findall(r"(?<![\w])(x|y|b|c|t\d+)(?![\w(])", text))

    def needed(self) -> set[str]:
        """What a variable that is there was made of."""
        r: set[str] = set()
        for _, uses, _ in self.made.values():
            r |= uses
        return r

    def another(self, value: str, kind: str) -> str:
        """A value that is the same as another one, written in another way."""
        rng = self.rng
        if kind == "word":
            return rng.choice([f"{value}+0", f"({value}+1)-1", f"0+({value})", f"({value})⊕0"])
        return rng.choice([f"!(!({value}))", f"({value})⊕0", f"({value})∧1"])

    def define(self, kind: str, value: str) -> str:
        name = f"t{self.names}"
        self.names += 1
        self.made[name] = (value, self.mentioned(value), kind)
        return f"{name}:={value};"

    def forget(self, name: str, how: float) -> list[str]:
        value, _, kind = self.made.pop(name)
        if self.wrong and self.rng.random() < 0.3:
            return [f"forget({name}={value}+1);" if kind == "word" else f"forget({name}=!({value}));"]
        if how < 0.55:
            return [f"forget({name}={value});"]
        if how < 0.7:
            return [f"forget({name}={self.another(value, kind)});"]
        if how < 0.8:
            return [f"forget({name});"]
        if how < 0.9:
            # (It is another variable by then.)
            other = f"t{self.names}"
            self.names += 1
            return [f"{other}:={name};", f"forget({other}={value});"]
        change = f"{name}+=1;" if kind == "word" else f"{name}:=X({name});"
        after = f"{value}+1" if kind == "word" else f"!({value})"
        return [change, f"forget({name}={after});"]

    def statements(self, count: int, depth: int, fixed: set[str]) -> list[str]:
        """Some statements, after which there is what was there before, that leave alone what `fixed` names."""
        rng = self.rng
        out: list[str] = []
        before = set(self.made)
        for _ in range(count):
            roll = rng.random()
            mine = [t for t in self.made if t not in before]
            busy = self.needed() | fixed
            if roll < 0.3:
                kind = rng.choice(["word", "word", "bit"])
                out.append(self.define(kind, self.word() if kind == "word" else self.bit()))
            elif roll < 0.55:
                out.append(f"if {self.bit()} {{ phase({rng.randrange(1, 60)}/10); }}")
            elif roll < 0.7 and mine:
                # (One that nothing else was made of.)
                free = [t for t in mine if t not in self.needed()]
                out += self.forget(rng.choice(free), rng.random())
            elif roll < 0.8:
                free = [v for v in ("x", "y", "b", "c") if v not in busy]
                if free:
                    v = rng.choice(free)
                    if v in "bc":
                        out.append(rng.choice([f"{v}:=H({v});", f"{v}:=X({v});", f"if {self.bit(1, (v,))} {{ {v}:=X({v}); }}"]))
                    else:
                        i = rng.randrange(self.width)
                        out.append(rng.choice([f"{v}[{i}]:=H({v}[{i}]);", f"{v}+={rng.randrange(1, 4)};", f"{v}⊕={rng.randrange(1, 4)};", f"if {self.bit(1, (v,))} {{ {v}+={rng.randrange(1, 4)}; }}"]))
            elif roll < 0.85 and mine and not (set("xy") <= fixed):
                # (What it depends on changes and changes back.)
                v = rng.choice([w for w in "xy" if w not in fixed])
                out.append(f"{v}+=1; {v}-=1;")
            elif depth < 3 and rng.random() < 0.5:
                out.append(self.around(depth, busy))
            elif depth < 2:
                kind = rng.randrange(3)
                k = rng.randrange(1, 4)
                if kind == 0:
                    body = self.statements(rng.randrange(2, 5), depth + 1, busy)
                    out.append(f"for i{depth} in 0..{k} {{ {' '.join(body)} }}")
                elif kind == 1:
                    condition = self.bit(1)
                    body = self.statements(rng.randrange(1, 4), depth + 1, busy | self.mentioned(condition))
                    out.append(f"if {condition} {{ {' '.join(body)} }}")
                else:
                    body = self.statements(rng.randrange(1, 4), depth + 1, busy)
                    out.append(f"if {k}>{rng.randrange(1, 4)} {{ {' '.join(body)} }}")
        # What is left goes: in the order that lets each go, or without a word.
        silent = rng.random() < 0.5
        while mine := [t for t in self.made if t not in before]:
            free = [t for t in mine if t not in self.needed()]
            t = rng.choice(free)
            if silent and depth:
                self.made.pop(t)
            else:
                out += self.forget(t, rng.random())
        return out

    def around(self, depth: int, busy: set[str]) -> str:
        """`with { … } do { … }`: variables and changes that go again after the second block."""
        rng = self.rng
        first, mine = [], []
        touched: set[str] = set()
        for _ in range(rng.randrange(1, 4)):
            free = [v for v in ("x", "y", "b", "c") if v not in busy | self.needed()]
            if rng.random() < 0.5 or not free:
                kind = rng.choice(["word", "word", "bit"])
                first.append(self.define(kind, self.word() if kind == "word" else self.bit()))
                mine.append(f"t{self.names - 1}")
                continue
            v = rng.choice(free)
            if v in "bc":
                change = rng.choice([f"{v}:=X({v});", f"{v}⊕={self.bit(1, (v,))};"])
            else:
                change = rng.choice([f"{v}+={self.word(1, (v,))};", f"{v}-={rng.randrange(1, 4)};", f"{v}⊕={self.word(1, (v,))};", f"{v}[0]:=X({v}[0]);"])
            if rng.random() < 0.2:
                change = f"if {self.bit(1, (v,))} {{ {change} }}"
            first.append(change)
            touched |= self.mentioned(change)
        # (Now and then the block changes what the first one used, and then what is taken back is something else.)
        body = self.statements(rng.randrange(1, 4), depth + 1, busy | (touched if rng.random() < 0.8 else set()))
        for t in mine:
            self.made.pop(t)
        return f"with {{ {' '.join(first)} }} do {{ {' '.join(body)} }}"

    def program(self) -> str:
        rng = self.rng
        head = HEAD.replace("N", str(self.width))
        lines = []
        function = rng.random() < 0.4
        if function:
            body = self.statements(rng.randrange(3, 7), 1, set())
            lines += [f"def work(x:uint[{self.width}],y:uint[{self.width}],b:𝔹,c:𝔹)mfree{{", *("\t" + s for s in body), "\treturn (x,y,b,c);", "}"]
        lines += ["def main(){", f"\tx:=0:uint[{self.width}]; y:={rng.randrange(0, 2 ** self.width)}:uint[{self.width}]; b:=0:𝔹; c:=0:𝔹;",
                  f"\tfor k in 0..{self.width} {{ x[k]:=H(x[k]); }}", f"\ty[{(i := rng.randrange(self.width))}]:=H(y[{i}]);", "\tb:=H(b);"]
        lines += ["\t" + s for s in self.statements(rng.randrange(4, 10), 0, set())]
        if function:
            lines.append("\t(x,y,b,c):=work(x,y,b,c);")
        lines += ["\treturn (x,y,b,c);", "}"]
        return head + "\n".join(lines) + "\n"


def program(number: int) -> str:
    return Maker(number).program()


def said(error: str) -> str | None:
    return next((line[line.index("error: "):] for line in error.splitlines() if "error: " in line), None)


def same(a: str, b: str) -> bool:
    """Whether two states are printed as the same, but for the last digits of the numbers."""
    if a == b:
        return True
    term = re.compile(r"([+-]? ?)√([0-9.e-]+)(?:∠ ?(-?[0-9.]+))? · \|(.*)⟩")

    def state(text: str) -> dict[str, complex] | None:
        r = {}
        for line in text.splitlines():
            m = term.search(line)
            if not m:
                return None
            r[m[4].strip()] = (-1 if "-" in m[1] else 1) * math.sqrt(float(m[2])) * cmath.exp(1j * float(m[3] or 0))
        return r
    x, y = state(a), state(b)
    return x is not None and y is not None and all(abs(x.get(k, 0) - y.get(k, 0)) < 2e-5 for k in x.keys() | y.keys())


def compare(silq: str, slq2d: str, number: int, work: Path) -> tuple[str, str]:
    """`refused`, `same`, `fails` (both do, in the same way) or `different`, and what there is to say about it."""
    (work / "p.slq").write_text(program(number), encoding="utf-8")

    def run(command, env=None):
        try:
            r = subprocess.run(command, cwd=work, capture_output=True, text=True, timeout=300, env={**os.environ, **(env or {})}, check=False)
        except subprocess.TimeoutExpired:
            return None, "", ""
        return r.returncode, r.stdout, r.stderr
    code, out, err = run([silq, "--run", "p.slq"])
    if code is None or code and "error: bad forget" not in err:
        return "refused", (err.strip().splitlines() or ["(it takes too long)"])[0]
    built, _, problem = run([slq2d, "--dflags=-O0", "--exe=p", "p.slq"])
    if built != 0:
        return "different", f"not built: {problem[:400]}"
    for k, settings in enumerate(SETTINGS):
        got = run(["./p"], settings)
        fine = (got[1] == out if k == 0 else same(got[1], out)) if code == 0 else said(got[2]) == said(err)
        if (got[0] == 0) != (code == 0) or not fine:
            return "different", f"{settings}: {got[0]}\n{got[1][:700]}{got[2][:500]}--- instead of {code}\n{out[:700]}{err[:500]}"
    return ("same" if code == 0 else "fails"), ""


def main() -> int:
    silq, slq2d, first, count = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    keep = Path(sys.argv[5]) if len(sys.argv) > 5 else None
    counts: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="slq2d-temporaries-") as where:
        for number in range(first, first + count):
            verdict, note = compare(silq, slq2d, number, Path(where))
            counts[verdict] = counts.get(verdict, 0) + 1
            if verdict == "different":
                print(f"{number}: {note}", flush=True)
                if keep:
                    keep.mkdir(parents=True, exist_ok=True)
                    (keep / f"t{number}.slq").write_text(program(number), encoding="utf-8")
            elif verdict == "refused" and os.environ.get("REFUSED"):
                print(f"{number}: refused: {note}", flush=True)
    print(", ".join(f"{counts.get(k, 0)} {k}" for k in ("same", "fails", "refused", "different")))
    return 1 if counts.get("different") else 0


if __name__ == "__main__":
    sys.exit(main())
