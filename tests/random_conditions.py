#!/usr/bin/env python3
"""Random Silq programs with quantum conditions around gates, calls and loops.

    python3 tests/random_conditions.py SILQ SLQ2D FIRST COUNT [SLQ2D OPTION...]

runs COUNT programs, numbered from FIRST, through the simulator and through
slq2d and compares what they print, to the last character: every program ends
with the state of four qubits, an integer and a vector of three qubits, so
nothing is random. A program is a few statements, each of them a gate on a
qubit or on a component of the vector, a call of a function that applies
gates, an addition, a phase, or a conditional on a qubit, on two, on a
component or on the integer, whose blocks are more of the same; a variable
that a condition reads is not changed under it, which is all that Silq asks.

`program(number)` gives the text of a program, for the tests.
"""
import os
import random
import subprocess
import sys
import tempfile

HEAD = """def bounce(x:𝔹){ y:=H(0:𝔹); y:=H(y); forget(y=0); return X(x); }
def turn(x:𝔹){ return H(x); }
def both(const c:𝔹,x:𝔹){ if c { x:=H(x); } else { x:=bounce(x); } return x; }
"""
QUBITS = [f"q{index}" for index in range(4)]


def statements(rng, depth, fixed, count):
    return " ".join(statement(rng, depth, fixed) for _ in range(count))


def statement(rng, depth, fixed):
    """One statement; `fixed` are the variables that a condition around it reads."""
    kinds = ["h", "x", "call", "both", "add", "add under", "temporary", "phase", "rotation", "component", "component under"]
    if depth > 0:
        kinds += ["if", "if", "if integer", "if two", "if component", "loop", "value"]
    kind = rng.choice(kinds)
    free = [name for name in QUBITS if name not in fixed]
    qubit = rng.choice(free) if free else None
    if kind == "h" and qubit:
        return f"{qubit}:=H({qubit});"
    if kind == "x" and qubit:
        return f"{qubit}:=X({qubit});"
    if kind == "rotation" and qubit:
        return f"{qubit}:=rotY({rng.choice(['π/3', 'π/5', '1.3'])},{qubit});"
    if kind == "call" and qubit:
        return f"{qubit}:={rng.choice(['turn', 'bounce'])}({qubit});"
    if kind == "both" and qubit:
        control = rng.choice([name for name in QUBITS if name != qubit])
        return f"{qubit}:=both({control},{qubit});"
    if kind == "component" and "v" not in fixed:
        index = rng.randrange(0, 3)
        return f"v[{index}]:={rng.choice(['H', 'X', 'turn', 'bounce'])}(v[{index}]);"
    if kind == "component under" and "v" not in fixed:
        index = rng.randrange(0, 3)
        return f"if {rng.choice(QUBITS)} {{ v[{index}]:={rng.choice(['H', 'X'])}(v[{index}]); }}"
    if kind == "if component":
        then = statements(rng, depth - 1, fixed | {"v"}, rng.randrange(1, 3))
        return f"if v[{rng.randrange(0, 3)}] {{ {then} }}"
    if kind == "add" and "x" not in fixed:
        return f"x+={rng.randrange(1, 8)};"
    if kind == "add under" and "x" not in fixed:
        return f"if {rng.choice(QUBITS)} {{ x+={rng.randrange(1, 8)}; }}"
    if kind == "temporary":
        name = f"t{depth}"
        between = f"if {name} {{ x+=1; }} if {name} {{ x-=1; }} " if "x" not in fixed and rng.random() < 0.5 else ""
        return f"{name}:=H(0:𝔹); {between}{name}:=H({name}); forget({name}=0);"
    if kind == "phase":
        return f"if {rng.choice(QUBITS)} {{ phase({rng.choice(['π/4', 'π/2', '0.7'])}); }}"
    if kind == "if":
        control = rng.choice(QUBITS)
        inside = fixed | {control}
        then = statements(rng, depth - 1, inside, rng.randrange(1, 4))
        if rng.random() < 0.6:
            return f"if {control} {{ {then} }} else {{ {statements(rng, depth - 1, inside, rng.randrange(0, 3))} }}"
        return f"if {control} {{ {then} }}"
    if kind == "if integer" and "x" not in fixed:
        then = statements(rng, depth - 1, fixed | {"x"}, rng.randrange(1, 3))
        return f"if x{rng.choice(['==', '<', '!='])}{rng.randrange(0, 8)} {{ {then} }}"
    if kind == "if two":
        first, second = rng.sample(QUBITS, 2)
        then = statements(rng, depth - 1, fixed | {first, second}, rng.randrange(1, 3))
        return f"if {first}{rng.choice(['&&', '||', '⊕'])}{second} {{ {then} }}"
    if kind == "loop":
        control = rng.choice(QUBITS)
        body = statements(rng, 0, fixed | {control}, rng.randrange(1, 3))
        return f"if {control} {{ for i{depth} in [0..{rng.randrange(1, 4)}) {{ {body} }} }}"
    if kind == "value" and qubit:
        control = rng.choice([name for name in QUBITS if name != qubit])
        return f"{qubit}:=if {control} then {rng.choice(['H', 'X', 'turn'])}({qubit}) else {rng.choice(['H', 'bounce', ''])}({qubit});"
    return "x+=0;" if "x" not in fixed else "if q0 { phase(0.1); }"


def program(number):
    rng = random.Random(number)
    lines = [HEAD, "def main(){"]
    lines += [f"\t{name}:={rng.choice(['H(0:𝔹)', 'H(0:𝔹)', '0:𝔹', '1:𝔹'])};" for name in QUBITS]
    lines.append(f"\tx:={rng.randrange(0, 8)}:uint[3];")
    lines.append("\tv:=vector(3,0:𝔹);")
    lines += ["\t" + statement(rng, 3, frozenset()) for _ in range(rng.randrange(3, 8))]
    lines += ["\treturn (" + ",".join(QUBITS) + ",x,v);", "}"]
    return "\n".join(lines) + "\n"


def main():
    silq, slq2d, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    options = sys.argv[5:]
    different = 0
    work = tempfile.mkdtemp(prefix="conditions")
    for number in range(first, first + count):
        path = os.path.join(work, f"p{number}.slq")
        with open(path, "w", encoding="utf-8") as file:
            file.write(program(number))
        reference = subprocess.run([silq, "--run", path], capture_output=True, text=True, timeout=600, check=False)
        ours = subprocess.run([slq2d, "--dflags=-O0", "--run"] + options + [path], capture_output=True, text=True, timeout=600, check=False)
        if (reference.returncode, reference.stdout) != (ours.returncode, ours.stdout):
            different += 1
            print(number, "DIFFERENT", path)
            print(reference.stdout[:600], reference.stderr[:300], "---", ours.stdout[:600], ours.stderr[:300], sep="\n")
        else:
            print(number, "same,", len(reference.stdout.splitlines()), "terms" if reference.returncode == 0 else "(both fail)")
        sys.stdout.flush()
    print("different:", different)
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
