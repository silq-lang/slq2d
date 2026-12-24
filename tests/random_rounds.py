#!/usr/bin/env python3
"""Random Silq programs with loops over a register in superposition whose rounds update integers and residues.

    python3 tests/random_rounds.py SILQ SLQ2D FIRST COUNT [SLQ2D OPTION...]

runs COUNT programs, numbered from FIRST, through the simulator and through
slq2d and compares what they print, to the last character, and the message
where both fail. A program puts a register `x` of three to five qubits in a
uniform superposition and then has a few loops over its bits, nested ones
and ones with classical conditions among them, whose statements add to,
take from and multiply integers and residues (`y`, `z`, `r`) under a
condition on a bit of `x` or on two, with values that the round computes:
powers, remainders, divisions by numbers that can be zero, calls of a
function of the program that can fail, conversions, residues raised to a
power of two, and phases. It ends with the state of `x` and of those it
updated, so nothing is random. slq2d computes such values for every round
before the rows go through the loop, stretch by stretch: the test is that
this gives what the simulator gives, and fails where it fails.

`program(number)` gives the text of a program, for the tests.
"""
import os
import random
import subprocess
import sys
import tempfile

HEAD = """def sq(i:!ℕ):!ℕ{ s:=0; for j in 0..i+1 { s+=j·j+1; } return s; }
def picky(i:!ℕ):!ℕ{ assert(i≠PICKY); return 2·i+1; }
"""


def value(rng, counters, width):
    """A classical value of the rounds: an integer that the counters give."""
    i = rng.choice(counters)
    j = rng.choice(counters)
    kinds = [f"2^{i}", f"2^({i}+{j})", f"(3^({i}+1))%{rng.choice([7, 11, 101, 1000])}", f"({i}·{rng.randrange(1, 9)}+{rng.randrange(0, 5)}) div {rng.randrange(1, 4)}",
             f"sq({i})", f"{rng.randrange(1, 20)} div ({rng.randrange(1, 4)}-{i})" if rng.random() < 0.3 else f"{rng.randrange(1, 20)} div ({i}+1)",
             f"picky({i})", f"floor(sqrt({i}+{rng.randrange(1, 30)})) coerce !ℕ", f"(5^{i}) % 2^{width}", f"{i}+{j}"]
    return rng.choice(kinds)


def statement(rng, counters, bits, modulus, star):
    """One statement of a round."""
    i = rng.choice(counters)
    first = f"x[{i}%{bits}]"
    second = f"x[({i}+1)%{bits}]"
    condition = rng.choice([first, first, f"{first}∧{second}", f"!{first}", f"{first}⊕{second}"])
    kind = rng.choice(["add", "add", "sub", "xor", "mul residue", "add residue", "star", "phase", "plain", "else"])
    if kind == "add":
        return f"if {condition} {{ y+={value(rng, counters, 8)}; }}"
    if kind == "sub":
        return f"if {condition} {{ y-={value(rng, counters, 8)}; }}"
    if kind == "xor":
        return f"if {condition} {{ y⊕=({value(rng, counters, 8)}) coerce !uint[8]; }}"
    if kind == "mul residue":
        return f"if {condition} {{ z·=({value(rng, counters, 8)}) coerce !ℤmod[{modulus}]; }}"
    if kind == "add residue":
        return f"if {condition} {{ z+=({value(rng, counters, 8)}) coerce !ℤmod[{modulus}]; }}"
    if kind == "star":
        return f"if {condition} {{ r·=({star[1]} coerce !ℤstar[{star[0]}])^(2^{i}); }}"
    if kind == "phase":
        return f"if {condition} {{ phase(π/2^({i}+1)); }}"
    if kind == "plain":
        return f"y+={value(rng, counters, 8)};"
    return f"if {condition} {{ y+={value(rng, counters, 8)}; }} else {{ z-=({value(rng, counters, 8)}) coerce !ℤmod[{modulus}]; }}"


def loop(rng, depth, counters, bits, modulus, star):
    name = f"i{depth}"
    counters = counters + [name]
    lo = rng.choice(["0", "0", "1"]) if depth == 0 else rng.choice(["0", counters[-2]])
    hi = str(bits) if depth == 0 else str(rng.randrange(1, bits + 1))
    body = []
    for _ in range(rng.randrange(1, 4)):
        roll = rng.random()
        if roll < 0.2 and depth < 1:
            body.append(loop(rng, depth + 1, counters, bits, modulus, star))
        elif roll < 0.3:
            body.append(f"if {name}%2==0 {{ {statement(rng, counters, bits, modulus, star)} }} else {{ {statement(rng, counters, bits, modulus, star)} }}")
        else:
            body.append(statement(rng, counters, bits, modulus, star))
    return f"for {name} in {lo}..{hi} {{ {' '.join(body)} }}"


def program(number):
    rng = random.Random(number)
    bits = rng.randrange(3, 6)
    modulus = rng.choice([7, 13, 17, 101, 2**70 + 1])
    star = rng.choice([(15, 7), (21, 2), (35, 3), (15, 5), (101, 7)])
    lines = [HEAD.replace("PICKY", str(rng.choice([2, 3, 7, 9]))), "def main(){"]
    lines.append(f"\tx:=0:uint[{bits}];")
    lines.append(f"\tfor k in 0..{bits} {{ x[k]:=H(x[k]); }}")
    lines.append(f"\ty:={rng.randrange(0, 256)}:uint[8];")
    lines.append(f"\tz:={rng.randrange(1, 7)}:ℤmod[{modulus}];")
    lines.append(f"\tr:=1:ℤstar[{star[0]}];")
    lines += ["\t" + loop(rng, 0, [], bits, modulus, star) for _ in range(rng.randrange(1, 4))]
    lines += ["\treturn (x,y,z,r);", "}"]
    return "\n".join(lines) + "\n"


def main():
    silq, slq2d, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    options = sys.argv[5:]
    different = 0
    work = tempfile.mkdtemp(prefix="rounds")
    for number in range(first, first + count):
        path = os.path.join(work, f"p{number}.slq")
        with open(path, "w", encoding="utf-8") as file:
            file.write(program(number))
        reference = subprocess.run([silq, "--run", path], capture_output=True, text=True, timeout=600, check=False)
        ours = subprocess.run([slq2d, "--dflags=-O0", "--run"] + options + [path], capture_output=True, text=True, timeout=600, check=False)
        def said(ran):
            return next((line[line.index("error: "):] for line in ran.stderr.splitlines() if "error: " in line), None)
        if reference.returncode == 1 and not said(reference):
            print(number, "refused by Silq:", reference.stderr.strip().splitlines()[:1])
            continue
        if (reference.returncode, reference.stdout, said(reference)) != (ours.returncode, ours.stdout, said(ours)):
            different += 1
            print(number, "DIFFERENT", path)
            print(reference.stdout[:600], reference.stderr[:300], "---", ours.stdout[:600], ours.stderr[:300], sep="\n")
        else:
            print(number, "same,", len(reference.stdout.splitlines()), "terms" if reference.returncode == 0 else f"(both fail: {said(reference)})")
        sys.stdout.flush()
    print("different:", different)
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
