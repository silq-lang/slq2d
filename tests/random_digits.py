#!/usr/bin/env python3
"""Random small programs, whose amplitudes are compared to the last digit.

    python3 tests/random_digits.py SILQ SLQ2D FIRST COUNT
    python3 tests/random_digits.py show NUMBER

makes up COUNT programs, numbered from FIRST: gates, rotations and phases on up to six qubits, some of them under conditions on
others. What each tool prints with `--print-format=json-stream`, which has 18 digits of each number, has to be the same text.

(There is no `rotX` or `rotY` by π: that is `X` or `Y` but for a rest of 6·10⁻¹⁷, which the simulator adds to an amplitude or leaves
out, whichever of the two rows it comes to first.)
"""
import os
import random
import subprocess
import sys
import tempfile

ANGLES = ["π/4", "π/2", "π/3", "-π/4", "-π/2", "2·π/3", "π/8", "0.3", "1.7", "-2.1", "0"]


def program(number: int, name: str = "main") -> str:
    rng = random.Random(number)
    n = rng.choice([1, 1, 2, 2, 3, 4, 5, 6])
    lines = [f"def {name}(){{"] + [f"\tq{i}:=0:𝔹;" for i in range(n)]
    angle = lambda: rng.choice(ANGLES)
    turn = lambda: rng.choice([*ANGLES, "π", "-π"])
    for _ in range(rng.randint(3, 10 + 2 * n)):
        i = rng.randrange(n)
        q, kind = f"q{i}", rng.random()
        if kind < 0.3:
            lines.append(f"\t{q}:=H({q});")
        elif kind < 0.5:
            lines.append(f"\t{q}:=rotZ({turn()},{q});")
        elif kind < 0.66:
            lines.append(f"\t{q}:={rng.choice(['rotX', 'rotY'])}({angle()},{q});")
        elif kind < 0.72:
            lines.append(f"\t{q}:={rng.choice('XYZ')}({q});")
        elif kind < 0.78:
            lines.append(f"\tphase({turn()});")
        elif kind < 0.84:
            lines.append(f"\tif {q}{{ phase({turn()}); }}")
        elif n > 1:
            control = f"q{rng.choice([j for j in range(n) if j != i])}"
            gate = rng.choice([f"{q}:=X({q});", f"{q}:=X({q});", f"{q}:=H({q});", f"{q}:=rotZ({turn()},{q});", f"phase({turn()});"])
            lines.append(f"\tif {control}{{ {gate} }}")
    return "\n".join([*lines, "\treturn (" + ",".join(f"q{i}" for i in range(n)) + ("," if n == 1 else "") + ");", "}"]) + "\n"


def compare(silq: str, slq2d: str, numbers: list[int]) -> list[int]:
    """Those of the programs with these numbers in which a digit differs."""
    with tempfile.TemporaryDirectory(prefix="slq2d-digits-") as directory:
        path = os.path.join(directory, "digits.slq")
        with open(path, "w", encoding="utf-8") as file:
            file.write("".join(program(number, f"m{number}") for number in numbers))
        say = lambda tool, calls: subprocess.run([tool, "--print-format=json-stream", *calls, path], text=True, stdout=subprocess.PIPE,
                                                 stderr=subprocess.PIPE, timeout=600, check=False)
        # (What slq2d says, a line for each program, after one build for all of them.)
        ours = say(slq2d, [f"--run=m{numbers[0]}()", *(f"--and-run=m{number}()" for number in numbers[1:])])
        lines = [line for line in ours.stdout.split("\n") if line.strip()]
        if ours.returncode or len(lines) != len(numbers):
            raise AssertionError(f"slq2d: {ours.returncode}, {len(lines)} lines for {len(numbers)} programs: {ours.stderr[:600]}")
        return [number for number, line in zip(numbers, lines) if say(silq, [f"--run=m{number}()"]).stdout.strip() != line.strip()]


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "show":
        print(program(int(sys.argv[2])), end="")
        return 0
    if len(sys.argv) != 5:
        print(__doc__, file=sys.stderr)
        return 2
    silq, slq2d = sys.argv[1:3]
    first, count = int(sys.argv[3]), int(sys.argv[4])
    different: list[int] = []
    for start in range(first, first + count, 25):
        different += compare(silq, slq2d, list(range(start, min(start + 25, first + count))))
    print(f"{count - len(different)} the same, {len(different)} different{': ' * bool(different)}{', '.join(map(str, different))}")
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
