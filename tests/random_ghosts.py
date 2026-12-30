"""Random functions without gates whose quantum conditions decide between blocks
that can fail on what is classical: slq2d translates them for one basis state,
where the block that the state does not take runs as a ghost (`ghostBlock` in
slq2d.d). The two blocks of a condition define the same variables, or change
those from before, numbers and arrays, classical and quantum; there are loops,
returns and calls, and what is classical in either block fails now and then.
Each is called on basis states, also in a loop with the same classical arguments
(`h…`), where it runs without ghosts once it is known that nothing classical
fails, and once on a superposition (`g…`), where it runs for each row and the
ghosts after the rows. What slq2d prints, or fails with, has to be what the
simulator does. (Where a call on a superposition fails in two places, slq2d can
tell the other one: it comes to them row by row, the simulator statement by
statement. Those are counted apart.)

    python3 tests/random_ghosts.py SILQ SLQ2D FIRST COUNT

A batch is a file of functions. The calls that Silq runs to the end go into two
builds, those on basis states and the others; of those that fail, a few are
built each on its own. The same number makes the same batch."""
from __future__ import annotations

import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HELPERS = """def less(n:!ℕ)lifted:!ℕ{ return n sub 1; }
def lowered(n:!ℕ,const x:int[8])lifted:int[8]{ k:=n sub 1; return x+(k as !int[8]); }
def picked(const a:int[8][],i:!ℕ)lifted:int[8]{ return dup(a[i]); }
def either(const q:𝔹,n:!ℕ,const x:int[8])lifted:int[8]{ if q{ y:=x+(1:!int[8]); } else{ y:=x+((n sub 2) as !int[8]); } return y; }
def early(const q:𝔹,n:!ℕ)lifted:int[8]{ if q{ return 1:int[8]; } k:=n sub 2; return k as int[8]; }
def chosen(const a:int[8][],const x:int[8])lifted:int[8]{ return dup(a[x]); }
def counted(c:!int[8]^3,i:!ℕ,const q:𝔹,const x:int[8])lifted:!int[8]^3×int[8]{
	d:=c;
	d[0]+=1;
	if q{ y:=x+d[0]; }else{ y:=x+d[i]; }
	d[i]=d[0]+(less(i+1) as !int[8]);
	return (d,y);
}
def spread(v:int[8]^20,i:!ℕ,const q:𝔹,const x:int[8])lifted:int[8]^20{ w:=dup(v); w[1]+=x; if q{ w[i]=dup(x); }else{ w[i+15]+=1; } return w; }
def broad(const x:int[8],const q:𝔹)lifted:int[8]^20{ v:=vector(20,dup(x)); if q{ v[3]+=1; } return v; }
def total(const x:int[8],const y:int[8])lifted:int[8]{ return x+y; }
def shared(const x:int[8],const y:int[8])lifted:int[8]{ z:=x div y; return z+1; }
def among(const a:int[8][],const x:int[8])lifted:int[8]{ return dup(a[x]); }
def up(x:int[8],const y:int[8])qfree:int[8]{ x+=y; return x; }
"""


class Function:
    """One function: its variables by kind, as they are where the text has got to."""

    def __init__(self, rng: random.Random, name: str, earlier: list[str] | None = None):
        self.rng = rng
        self.name = name
        self.earlier = earlier or []  # functions that it can call
        self.count = 0
        self.loops = 0
        # kinds: n (!ℕ), c (!int[8]), y (int[8]), N (!ℕ[]), C (!int[8]^3), Y (int[8]^3), L (int[8][])
        self.scope: dict[str, str] = {"n0": "n", "n1": "n", "x0": "y", "x1": "y", "l0": "L"}
        self.fixed = set(self.scope)  # parameters, which are `const`
        # How many quantum conditions are around, how many were around each definition, and from how many on a
        # definition can be changed to something classical: in the block of a condition only what is defined in it,
        # unless the other block returns.
        self.depth = 0
        self.born = dict.fromkeys(self.scope, 0)
        self.least = 0

    def names(self, kinds: str) -> list[str]:
        return [name for name, kind in self.scope.items() if kind in kinds]

    def fresh(self, kind: str) -> str:
        self.count += 1
        name = f"{kind}{'v' if kind.islower() else 'w'}{self.count}"
        self.born[name] = self.depth
        return name

    def nat(self, depth: int = 2) -> str:
        r = self.rng
        known = self.names("n")
        pick = r.random()
        if depth == 0 or pick < 0.45:
            return r.choice(known) if known and r.random() < 0.75 else str(r.randrange(4))
        a, b = self.nat(depth - 1), self.nat(depth - 1)
        if pick < 0.58:
            return f"({a}+{b})"
        if pick < 0.78:
            return f"({a}+{r.randrange(3, 7)} sub {b})" if r.random() < 0.85 else f"({a} sub {b})"
        if pick < 0.84:
            return f"({a} div ({b}+{r.choice('1111110')}))"
        if pick < 0.90:
            return f"less({a}+{r.choice('111110')})"
        lists = self.names("NCYL")
        if lists and pick < 0.96:
            return f"{r.choice(lists)}.length"
        lists = self.names("N")
        return f"{r.choice(lists)}[{self.index()}]" if lists else a

    def index(self) -> str:
        r = self.rng
        return r.choice("0000012") if r.random() < 0.85 else self.nat(1)

    def classical(self, depth: int = 1) -> str:
        r = self.rng
        known, lists = self.names("c"), self.names("C")
        pick = r.random()
        if known and pick < 0.35:
            return r.choice(known)
        if lists and pick < 0.5:
            return f"{r.choice(lists)}[{self.index()}]"
        if depth and pick < 0.65:
            return f"({self.classical(0)}+{self.classical(0)})"
        if depth and pick < 0.77:
            # (Functions whose types are quantum: what they give for something classical is classical.)
            return r.choice([f"total({self.classical(0)},{self.classical(0)})", f"shared({self.classical(0)},{r.choice(['1:!int[8]', self.classical(0)])})",
                             f"among([{self.classical(0)},{self.classical(0)},{self.classical(0)}]:!int[8][],{self.index()} as !int[8])"])
        return f"({self.nat(1)} as !int[8])"

    def quantum(self, depth: int = 2) -> str:
        r = self.rng
        known, lists = self.names("y"), self.names("YL")
        pick = r.random()
        if pick < 0.3 or depth == 0:
            return f"dup({r.choice(known)})" if known else f"({r.randrange(5)}:int[8])"
        if pick < 0.5:
            return f"({self.quantum(depth - 1)}+{self.classical()})"
        if pick < 0.6 and lists:
            return f"dup({r.choice(lists)}[{self.index()}])"
        if pick < 0.7:
            return f"lowered({self.nat(1)}+{r.choice('111110')},{r.choice(known)})" if known else f"({r.randrange(5)}:int[8])"
        if pick < 0.76 and self.names("L"):
            return f"picked({r.choice(self.names('L'))},{self.index()})"
        if pick < 0.83 and known:
            return f"either({self.condition()},{self.nat(1)}+{r.choice('222220')},{r.choice(known)})"
        if pick < 0.88:
            return f"early({self.condition()},{self.nat(1)}+{r.choice('222220')})"
        if pick < 0.90:
            return f"(if {self.condition()} then {self.quantum(depth - 1)} else {self.quantum(depth - 1)})"
        if pick < 0.95 and known:
            x = r.choice(known)
            return r.choice([
                f"counted({self.value('C')},{self.index()},{self.condition()},{x})[1]",
                f"spread(broad({x},{self.condition()}),{r.choice('0123')},{self.condition()},{x})[{self.index()}]",
                f"broad({x},{self.condition()})[{self.index()}]",
                self.call() if self.earlier and depth and not self.loops else f"broad({x},q0)[1]",
                self.call() if self.earlier and depth and not self.loops else f"dup({x})",
                f"chosen({r.choice(self.names('L'))},{x})" if r.random() < 0.3 else f"lowered(1,{x})",
            ])
        if pick < 0.985 and self.names("L"):
            return r.choice([f"among({r.choice(self.names('L'))},{self.index()} as int[8])", f"dup({r.choice(self.names('L'))}[{self.index()} as int[8]])",
                             f"(({self.nat(1)} as int[8]) div ({self.nat(1)}+{r.choice('1110')} as int[8]))"])
        return f"({self.classical()} as int[8])"

    def call(self) -> str:
        """A component of what an earlier function gives."""
        r = self.rng
        known = self.names("y")
        return (f"{r.choice(self.earlier)}({self.condition()},{self.condition()},{r.choice(known)},{r.choice(known)},"
                f"{self.nat(1)},{self.nat(1)},{r.choice(self.names('L'))})[{r.randrange(2)}]")

    def condition(self) -> str:
        r = self.rng
        a = r.choice(self.names("y"))
        return r.choice([f"{a}={r.randrange(6)}", f"{a}<{r.randrange(6)}", f"{a}≠{r.randrange(4)}", "q0", "q1", "q0", "q1"])

    def value(self, kind: str, length: int = 0) -> str:
        r = self.rng
        if kind == "n":
            return self.nat()
        if kind == "c":
            return self.classical()
        if kind == "y":
            return self.quantum()
        if kind == "N":
            return "[" + ",".join(self.nat(1) for _ in range(r.randrange(1, 4))) + "]:!ℕ[]"
        if kind == "C":
            return "[" + ",".join(self.classical() for _ in range(3)) + "]:!int[8]^3"
        if kind == "Y":
            return "[" + ",".join(self.quantum(1) for _ in range(3)) + "]:int[8]^3"
        # (`length`: in both blocks of a condition, where only a vector of the same length is there after it.)
        return "[" + ",".join(self.quantum(1) for _ in range(length or r.randrange(1, 4))) + "]" + ("" if length else ":int[8][]")

    def change(self) -> str | None:
        """A statement that changes a variable from before (under a quantum condition, one that can be quantum after it)."""
        r = self.rng
        own = [name for name in self.names("ncyNCYL") if name not in self.fixed
               and (self.scope[name] not in "nN" or self.born[name] >= self.least)]
        if not own:
            return None
        name = r.choice(own)
        kind = self.scope[name]
        controlled = self.born[name] < self.least
        if kind == "n":
            return f"{name}={self.nat()};"
        if kind in "cy":
            new = self.quantum() if kind == "y" or controlled and r.random() < 0.4 else self.classical()
            if kind == "c" and new.startswith(("dup", "lowered", "picked", "either", "early", "(if")) or kind == "c" and "dup(" in new:
                self.scope[name] = "y"
                return f"{name}={new};"
            return f"{name}{r.choice(['=', '+='])}{new};"
        if kind == "N":
            return r.choice([f"{name}[{self.index()}]={self.nat(1)};", f"{name}~=[{self.nat(1)}];"])
        if kind == "C":
            if controlled and r.random() < 0.3:
                self.scope[name] = "Y"
                return f"{name}[{self.index()}]={self.quantum(1)};"
            return f"{name}[{self.index()}]={self.classical()};"
        # (Under a quantum condition, both blocks have to give an array the same length: see `conditional`.)
        if kind == "L" and self.depth == self.born[name] and r.random() < 0.3:
            return f"{name}~=[{self.quantum(1)}];"
        if r.random() < 0.3:
            # (Components that are replaced, or change places: which ones is read on both sides.)
            i, j = self.index(), self.index()
            return r.choice([f"{name}[{i}]:=up({name}[{i}],{self.classical(0)});", f"({name}[{i}],{name}[{j}]):=({name}[{j}],{name}[{i}]);"])
        new = self.quantum(1)
        return f"{name}[{self.index()}]{r.choice(['=', '+='])}{new};" if f"({name}," not in new and f"({name}[" not in new else None

    def block(self, size: int, depth: int, returns: bool) -> list[str]:
        r = self.rng
        lines: list[str] = []
        for _ in range(size):
            pick = r.random()
            if pick < 0.34:
                kind = r.choice("nccyyyyNCYYL")
                name = self.fresh(kind)
                lines.append(f"{name}:={self.value(kind)};")
                self.scope[name] = kind
            elif pick < 0.54:
                changed = self.change()
                if changed:
                    lines.append(changed)
            elif pick < 0.60:
                lines.append(f"assert({self.nat(1)}{r.choice('<≤')}{r.randrange(5, 24)});")
            elif pick < 0.92 and depth:
                lines += self.conditional(depth, returns)
            elif depth and self.loops < 2:
                counter = f"i{self.loops}"
                self.loops += 1
                before = dict(self.scope)
                self.scope[counter] = "n"
                self.fixed.add(counter)
                inside = self.block(r.randrange(1, 3), depth - 1, returns)
                self.scope = {name: kind if self.scope[name] == kind else self.scope[name] for name, kind in before.items()}
                self.loops -= 1
                lines += [f"for {counter} in 0..{r.randrange(1, 4)}{{"] + ["\t" + line for line in inside] + ["}"]
        return lines

    def conditional(self, depth: int, returns: bool) -> list[str]:
        """A quantum condition: both blocks define the same new variables, in their own ways."""
        r = self.rng
        quantum = r.random() < 0.88
        condition = self.condition() if quantum else f"{self.nat(1)}<{r.randrange(5)}"
        # (What only one block defines is not there after the condition, also where the other returns.)
        early = r.random() < 0.3 and returns
        returning = r.choice([0, 0, 1]) if early else None
        around = self.depth, self.least
        if quantum:
            self.depth += 1
            if not early:
                self.least = self.depth
        shared = [] if early else [(self.fresh(kind), kind) for kind in r.sample("yyyYYL", r.randrange(0, 3))]
        length = r.randrange(1, 4)
        arrays = [name for name in self.names("L") if name not in self.fixed]
        longer = r.choice(arrays) if arrays and not early and r.random() < 0.5 else None
        before = dict(self.scope)
        scopes = []
        blocks = []
        for which in range(2):
            self.scope = dict(before)
            added = self.quantum(0)
            inside = self.block(r.randrange(0, 3), depth - 1, returns)
            if which == returning:
                blocks.append(inside + [f"return ({self.quantum(1)},{self.quantum(1)});"])
                scopes.append(None)
                continue
            order = list(shared)
            r.shuffle(order)
            if longer:
                inside.insert(r.randrange(len(inside) + 1) if all(not line.startswith(("\t", "}", "if", "for")) for line in inside) else 0,
                              f"{longer}~=[{added}];")
            for name, kind in order:
                inside.append(f"{name}:={self.value(kind, length)};")
                self.scope[name] = kind
                if r.random() < 0.3:
                    inside += self.block(1, 0, False)
            blocks.append(inside)
            scopes.append(dict(self.scope))
        self.depth, self.least = around
        live = [scope for scope in scopes if scope is not None]
        merged = dict(before)
        for name, kind in shared:
            merged[name] = kind
        for name in before:
            kinds = {scope[name] for scope in live if name in scope}
            merged[name] = kinds.pop() if len(kinds) == 1 else before[name].replace("c", "y").replace("C", "Y")
        # (A classical variable that a block changed is quantum after the condition, unless the other one returns.)
        for name, kind in before.items():
            text = "\n".join(blocks[0] + blocks[1])
            if quantum and not early and kind in "cC" and re.search(rf"\b{name}(\[[^=]*\])?(=|\+=|:=)", text):
                merged[name] = {"c": "y", "C": "Y"}[kind]
        self.scope = merged
        lines = [f"if {condition}{{"] + ["\t" + line for line in blocks[0]]
        if blocks[1] or shared or longer or r.random() < 0.7:
            lines += ["}else{"] + ["\t" + line for line in blocks[1]]
        return lines + ["}"]

    def text(self) -> str:
        r = self.rng
        lines = self.block(r.randrange(2, 5), 2, True)
        while not any(line.startswith("if") for line in lines):
            lines += self.conditional(2, True)
        lines += self.conditional(1, True)
        quantum = [name for name in self.names("yYL") if name not in self.fixed]
        result = "+".join([r.choice(self.names("y"))] + [f"{name}[0]" for name in self.names("YL") if name not in self.fixed])
        # (Everything that is quantum goes into what is printed, by its components and its last definition.)
        first = "+".join([name if self.scope[name] == "y" else f"{name}[{name}.length-1]" for name in quantum]) or "x0"
        lines.append(f"return (({first}) as int[8],({result}) as int[8]);")
        head = f"def {self.name}(const q0:𝔹,const q1:𝔹,const x0:int[8],const x1:int[8],n0:!ℕ,n1:!ℕ,const l0:int[8][])lifted:int[8]×int[8]{{"
        return "\n".join([head] + ["\t" + line for line in lines] + ["}"])


def batch(number: int, functions: int = 24) -> tuple[str, list[str]]:
    rng = random.Random(f"ghosts {number}")
    texts, calls = [HELPERS], []
    for k in range(functions):
        texts.append(Function(rng, f"f{k}", [f"f{j}" for j in range(max(0, k - 4), k)]).text())
        for _ in range(3):
            args = [f"{rng.randrange(2)}:𝔹", f"{rng.randrange(2)}:𝔹", f"{rng.randrange(5)}:int[8]", f"{rng.randrange(5)}:int[8]",
                    str(rng.randrange(5)), str(rng.randrange(5)), "[" + ",".join(f"{rng.randrange(5)}:int[8]" for _ in range(rng.randrange(1, 5))) + "]"]
            calls.append(f"f{k}({','.join(args)})")
        args[rng.randrange(2)] = "q"
        args[rng.choice([2, 3])] = "dup(x)"
        texts.append(f"def g{k}(){{ q:=H(0:𝔹); x:=(if q then {rng.randrange(5)}:int[8] else {rng.randrange(5)}:int[8]); r:=f{k}({','.join(args)}); return (q,x,r); }}")
        calls.append(f"g{k}()")
        # (With the same classical arguments again and again, and others that are quantum: at the second such call it is
        # found out whether anything classical can fail, and if not, the others run without ghosts.)
        same = f"{rng.randrange(1, 5)},{rng.randrange(1, 5)}"
        values = [f"{rng.randrange(5)}:int[8]" for _ in range(rng.randrange(1, 5))]
        for _ in range(4):
            calls.append(f"f{k}({rng.randrange(2)}:𝔹,{rng.randrange(2)}:𝔹,{rng.randrange(5)}:int[8],{rng.randrange(5)}:int[8],{same},[{','.join(values)}])")
        repeated = f"f{k}(i%2=1,(i div 2)%2=1,(i%5) as !int[8],((3*i+1)%5) as !int[8],{same},[{','.join(['(i%4) as !int[8]'] * len(values))}])"
        texts.append(f"def h{k}(){{ r:=[]:int[8][]; for i in 0..6{{ r~=[{repeated}[0]]; r~=[{repeated}[1]]; }} return r; }}")
        calls.append(f"h{k}()")
    return "\n".join(texts) + "\n", calls


def run(command: list[str], cwd: str, timeout: int = 600, settings: dict[str, str] | None = None) -> tuple[int, str, str]:
    ran = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, check=False,
                         env={**os.environ, **(settings or {})})
    return ran.returncode, ran.stdout, ran.stderr


def said(error: str) -> str:
    """The first line of an error, with its place."""
    return next((line for line in error.splitlines() if "error" in line), "")


def compare(silq: str, slq2d: str, number: int, functions: int = 24, failures: int = 6) -> tuple[list[str], dict[str, int]]:
    """The differences of a batch, and how many calls were compared."""
    text, calls = batch(number, functions)
    count = {"same": 0, "fail": 0, "elsewhere": 0, "not Silq": 0}
    different: list[str] = []
    with tempfile.TemporaryDirectory(prefix="slq2d-ghosts-") as work:
        # A function that the frontend refuses is left out: which those are, it says by the lines.
        pieces = re.split(r"(?m)^(?=def f\d+\()", text)
        path = Path(work) / "ghosts.slq"
        for _ in range(len(pieces)):
            path.write_text("".join(pieces), encoding="utf-8")
            status, output, error = run([silq, "ghosts.slq"], work)
            places = {int(line) for line in re.findall(r"ghosts\.slq:(\d+):\d+: error", output + error)}
            if not places:
                break
            at, kept = 1, []
            for piece in pieces:
                end = at + piece.count("\n")
                if not any(at <= line < end for line in places):
                    kept.append(piece)
                at = end
            if len(kept) == len(pieces):
                return [f"batch {number}: {said(output + error)}"], count
            count["not Silq"] += len(pieces) - len(kept)
            pieces = kept
        there = {name for piece in pieces for name in re.findall(r"(?m)^def ([fgh]\d+)\(", piece)}
        calls = [call for call in calls if call.split("(")[0] in there]
        good, bad = [], []
        for call in calls:
            status, output, error = run([silq, f"--run={call}", "ghosts.slq"], work, 120)
            (bad if said(output + error) else good).append((call, output, said(output + error)))
        for kind in ("fh", "g"):
            part = [one for one in good if one[0][0] in kind]
            if not part:
                continue
            arguments = [f"--run={part[0][0]}"] + [f"--and-run={call}" for call, _, _ in part[1:]]
            status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "ghosts.slq"], work, 1200)
            if output == "".join(expected for _, expected, _ in part):
                count["same"] += len(part)
                continue
            # (Which: each on its own.)
            for call, expected, _ in part:
                status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "ghosts.slq"], work, 1200)
                if output != expected:
                    different.append(f"batch {number}: {call}: silq {expected.strip()!r}, slq2d {output.strip()!r} {said(output + error)[:200]!r}")
                else:
                    count["same"] += 1
        rng = random.Random(number)
        for call, _, expected in rng.sample(bad, min(failures, len(bad))):
            # (Behind calls with the same classical arguments that do not fail, if there are any.)
            key = call.split(":int[8],", 2)[-1].split(",[")[0], call.split("(")[0], call.count(":int[8]")
            before = [] if call[0] != "f" else [(one, told) for one, told, _ in good
                                                if (one.split(":int[8],", 2)[-1].split(",[")[0], one.split("(")[0], one.count(":int[8]")) == key]
            if before:
                arguments = [f"--run={before[0][0]}"] + [f"--and-run={one}" for one, _ in before[1:]] + [f"--and-run={call}"]
                status, output, error = run([slq2d, "--no-cache", "--dflags=-O0", *arguments, "ghosts.slq"], work, 1200)
                if (output, said(error)) != ("".join(told for _, told in before), expected):
                    different.append(f"batch {number}: {call} after {[one for one, _ in before]}: silq {expected[:200]!r}, slq2d {output.strip()!r} {said(output + error)[:200]!r}")
                    continue
            status, output, error = run([slq2d, "--dflags=-O0", f"--run={call}", "ghosts.slq"], work, 1200)
            if call[0] == "g" and said(output + error) not in ("", expected):
                count["elsewhere"] += 1
            elif said(output + error) != expected:
                different.append(f"batch {number}: {call}: silq {expected[:200]!r}, slq2d {output.strip()!r} {said(output + error)[:200]!r}")
            else:
                count["fail"] += 1
    return different, count


def main() -> int:
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, batches = int(sys.argv[3]), int(sys.argv[4])
    total = {"same": 0, "fail": 0, "elsewhere": 0, "not Silq": 0}
    found = 0
    for number in range(first, first + batches):
        different, count = compare(silq, slq2d, number)
        for key, value in count.items():
            total[key] += value
        for line in different:
            print(line, flush=True)
        found += len(different)
    print(f"{total['same']} the same, {total['fail']} fail the same, {total['elsewhere']} fail elsewhere, {found} different; "
          f"{total['not Silq']} functions not Silq", flush=True)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
