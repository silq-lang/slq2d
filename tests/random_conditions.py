#!/usr/bin/env python3
"""Random Silq programs with quantum conditions around gates, calls and loops.

    python3 tests/random_conditions.py SILQ SLQ2D FIRST COUNT [SLQ2D OPTION...]

runs COUNT programs, numbered from FIRST, through the simulator and through
slq2d and compares what they print, to the last character: every program ends
with the state of four qubits, an integer, a vector of three qubits, an array
of qubits, a pair of a qubit and an integer, and three variables that start
as classical ones and become quantum when one of the others is added to them,
somewhere in the program or never; so nothing is random. A
program is a few statements, each of them a gate on a qubit or on a component,
a call of a function that applies gates (to a qubit, to the array, to the
pair), an addition, a phase, or a conditional on a qubit, on two, on a
component or on the integer, whose blocks are more of the same; a variable
that a condition reads is not changed under it, which is all that Silq asks.
The array grows between the statements of the program, and how long it is is
read as a number.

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
def flip(a:𝔹[]){ if a.length>1 { a[1]:=H(a[1]); } return a; }
def twist(p:𝔹×uint[2]){ (b,n):=p; n+=1; if b { n+=1; } return (H(b),n); }
"""
QUBITS = [f"q{index}" for index in range(4)]


def statements(rng, depth, fixed, count, length):
    return " ".join(statement(rng, depth, fixed, length) for _ in range(count))


def statement(rng, depth, fixed, length, top=False):
    """One statement; `fixed` are the variables that a condition around it
    reads, `length` is how long the array is (in a list: a statement of the
    program itself can make it longer)."""
    kinds = ["h", "x", "call", "both", "add", "add under", "temporary", "phase", "rotation", "component", "component under",
             "array", "array under", "pair", "pair call", "how long", "mix", "mix", "mix", "mix under", "gate on mixed"]
    if depth > 0:
        kinds += ["if", "if", "if integer", "if two", "if component", "loop", "value", "if array", "if pair", "if mixed"]
    if top:
        kinds += ["array call", "longer"]
    kind = rng.choice(kinds)
    free = [name for name in QUBITS if name not in fixed]
    qubit = rng.choice(free) if free else None
    if kind == "array" and "a" not in fixed:
        index = rng.randrange(0, length[0])
        return f"a[{index}]:={rng.choice(['H', 'X', 'turn', 'bounce'])}(a[{index}]);"
    if kind == "array under" and "a" not in fixed:
        index = rng.randrange(0, length[0])
        return f"if {rng.choice(QUBITS)} {{ a[{index}]:={rng.choice(['H', 'X'])}(a[{index}]); }}"
    if kind == "if array":
        then = statements(rng, depth - 1, fixed | {"a"}, rng.randrange(1, 3), length)
        return f"if a[{rng.randrange(0, length[0])}] {{ {then} }}"
    if kind == "array call" and "a" not in fixed:
        return "a:=flip(a);"
    if kind == "longer" and "a" not in fixed and length[0] < 4:
        length[0] += 1
        return f"a:=a~[{rng.choice(['H(0:𝔹)', '1:𝔹'])}];"
    if kind == "how long" and "x" not in fixed:
        return "x+=a.length;"
    if kind == "pair" and "p" not in fixed:
        return f"p[0]:={rng.choice(['H', 'X', 'turn'])}(p[0]);"
    if kind == "pair call" and "p" not in fixed:
        return "p:=twist(p);"
    if kind == "if pair":
        then = statements(rng, depth - 1, fixed | {"p"}, rng.randrange(1, 3), length)
        return f"if {rng.choice(['p[0]', 'p[1]==1', 'p[1]<2'])} {{ {then} }}"
    if kind in ("mix", "mix under", "gate on mixed"):
        name = rng.choice(["c", "n", "w"])
        if name not in fixed:
            index = rng.randrange(0, 2)
            if kind == "gate on mixed":
                return {"c": "c:=H(c);", "n": f"n[{index}]:=H(n[{index}]);", "w": f"w[{index}]:=X(w[{index}]);"}[name]
            first, second = rng.sample(QUBITS, 2)
            change = {"c": f"c⊕={first};", "n": f"n+=dup({first}) as uint[2];", "w": f"w[{index}]⊕={first};"}[name]
            return change if kind == "mix" else f"if {second} {{ {change} }}"
    if kind == "if mixed":
        condition, name = rng.choice([("c", "c"), ("n==1", "n"), ("n[1]", "n"), ("w[0]", "w"), ("w[1]", "w")])
        then = statements(rng, depth - 1, fixed | {name}, rng.randrange(1, 3), length)
        return f"if {condition} {{ {then} }}"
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
        then = statements(rng, depth - 1, fixed | {"v"}, rng.randrange(1, 3), length)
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
        then = statements(rng, depth - 1, inside, rng.randrange(1, 4), length)
        if rng.random() < 0.6:
            return f"if {control} {{ {then} }} else {{ {statements(rng, depth - 1, inside, rng.randrange(0, 3), length)} }}"
        return f"if {control} {{ {then} }}"
    if kind == "if integer" and "x" not in fixed:
        then = statements(rng, depth - 1, fixed | {"x"}, rng.randrange(1, 3), length)
        return f"if x{rng.choice(['==', '<', '!='])}{rng.randrange(0, 8)} {{ {then} }}"
    if kind == "if two":
        first, second = rng.sample(QUBITS, 2)
        then = statements(rng, depth - 1, fixed | {first, second}, rng.randrange(1, 3), length)
        return f"if {first}{rng.choice(['&&', '||', '⊕'])}{second} {{ {then} }}"
    if kind == "loop":
        control = rng.choice(QUBITS)
        body = statements(rng, 0, fixed | {control}, rng.randrange(1, 3), length)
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
    lines.append(f"\ta:=[{rng.choice(['H(0:𝔹)', '0:𝔹'])},{rng.choice(['0:𝔹', '1:𝔹'])}]:𝔹[];")
    lines.append(f"\tp:=({rng.choice(['H(0:𝔹)', '1:𝔹'])},{rng.randrange(0, 4)}:uint[2]);")
    lines.append(f"\tc:={rng.choice(['true', 'false'])};")
    lines.append(f"\tn:={rng.randrange(0, 4)}:!uint[2];")
    lines.append("\tw:=[1,0]:!𝔹^2;")
    length = [2]
    lines += ["\t" + statement(rng, 3, frozenset(), length, True) for _ in range(rng.randrange(3, 10))]
    lines += ["\treturn (" + ",".join(QUBITS) + ",x,v,a,p,c,n,w);", "}"]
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
