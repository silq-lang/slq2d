#!/usr/bin/env python3
"""Random rounds of Grover's search and the like: reflections that wait in a full state, and what comes between them.

    python3 tests/random_reflections.py SILQ SLQ2D FIRST COUNT

makes up COUNT batches of six programs, numbered from FIRST, each with a register
of 12 to 14 qubits that goes through rounds of an oracle (a phase where it is a
value, or where a function of it says so) and a diffusion (H on its bits, a phase
where it is a value or is not, by some angle, and H again), with another qubit or
register before it or after it at times, other gates between the rounds, and as
many rounds as the gates that can wait at once (see `qReflectionTail`) or more. It
compares all amplitudes: those of slq2d when no gate waits (one gate after the
other) with those when they do, with rows and with amplitudes alone from pass to
pass, on one thread and on several; and those of the first program of a batch
with the simulator's. They have to be the same but for rounding.
"""
import os
import random
import subprocess
import sys
import tempfile

from random_circuits import states

PER_BATCH = 6
SETTINGS = [{"SLQ_FULL_ROWS": "0"},
            {"SLQ_CHECK": "1", "SLQ_THREADS": "1"},
            {"SLQ_CHECK": "1", "SLQ_DENSE_ROWS": "0"},
            {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "64"},
            {"SLQ_CHECK": "2", "SLQ_PASS_BITS": "9", "SLQ_THREADS": "2", "SLQ_PARALLEL_ROWS": "64"}]
HELPERS = """def diffuse[n:!ℕ](x:uint[n],const v:!uint[n],φ:!ℝ)mfree:uint[n]{
	for k in 0..n { x[k]:=H(x[k]); }
	if x≠v { phase(φ); }
	for k in 0..n { x[k]:=H(x[k]); }
	return x;
}
def diffuseAt[n:!ℕ](x:uint[n],const v:!uint[n],φ:!ℝ)mfree:uint[n]{
	for k in 0..n { x[k]:=H(x[k]); }
	if x=v { phase(φ); }
	for k in 0..n { x[k]:=H(x[k]); }
	return x;
}
def mark[n:!ℕ](x:uint[n],const v:!uint[n],φ:!ℝ)mfree:uint[n]{ if x=v { phase(φ); } return x; }
"""


class Program:
    def __init__(self, rng, name, small):
        self.rng = rng
        k = 12 if small else rng.choice([12, 12, 13, 14])
        self.k = k
        lines, results = [], []
        before = rng.random() < 0.3
        extra = rng.choice([None, None, "bit", "bit", "pair"])
        if extra and before:
            lines.append(self.extra(extra))
        lines.append(f"x:=0:uint[{k}]; for i in 0..{k} {{ x[i]:=H(x[i]); }}")
        if extra and not before:
            lines.append(self.extra(extra))
        if rng.random() < 0.3:
            lines.append(f"def f(y:uint[{k}])lifted:𝔹 ⇒ y={rng.randrange(2**k)} || y={rng.randrange(2**k)};")
            oracle = "if f(x) { phase(π); }"
        else:
            oracle = None
        rounds = rng.choice([1, 2, 5, 12, 20, 25]) if small else rng.choice([3, 10, 30, 45, 60, 80])
        body = []
        for _ in range(rng.randint(1, 2)):
            body.append(oracle if oracle and rng.random() < 0.7 else f"x:=mark(x,{rng.randrange(2**k)}:!uint[{k}],{self.angle()});")
        value = rng.choice([0, 0, rng.randrange(2**k)])
        body.append(f"x:={rng.choice(['diffuse', 'diffuse', 'diffuseAt'])}(x,{value}:!uint[{k}],{self.angle()});")
        if rng.random() < 0.25:
            body.insert(rng.randrange(len(body) + 1), self.between(extra))
        lines.append(f"for r in 0..{rounds} {{ {' '.join(body)} }}")
        if rng.random() < 0.4:
            lines.append(self.between(extra))
        results.append("x")
        if extra:
            results.append("q")
        self.text = f"def {name}(){{\n\t" + "\n\t".join(lines) + f"\n\treturn ({','.join(results)},0);\n}}\n"

    def angle(self):
        return self.rng.choice(["π", "π", "π", "π/3", "0.7", "-1.1"])

    def extra(self, kind):
        return "q:=H(0:𝔹);" if kind == "bit" else "q:=0:uint[2]; q[0]:=H(q[0]); q[1]:=H(q[1]);"

    def between(self, extra):
        """A gate or a phase that is not part of a reflection."""
        rng, k = self.rng, self.k
        bit = rng.randrange(k)
        some = [f"x[{bit}]:=rotY({rng.choice(['0.3', '1.2'])},x[{bit}]);", f"x[{bit}]:=H(x[{bit}]);", f"if x[{bit}] {{ phase(0.4); }}",
                f"x:=mark(x,{rng.randrange(2**k)}:!uint[{k}],0.9);"]
        if extra == "bit":
            some += [f"if q {{ x:=mark(x,5:!uint[{k}],π); }}", "q:=H(q);", f"if x[{bit}] {{ q:=X(q); }}"]
        elif extra == "pair":
            some += ["if q[0] { phase(0.25); }", "q[1]:=H(q[1]);"]
        return rng.choice(some)


def batch(number):
    return HELPERS + "".join(Program(random.Random(f"{number} {k}"), f"g{k}", k == 0).text for k in range(PER_BATCH))


def close(a, b, tolerance):
    return a.keys() == b.keys() and all(abs(a[key] - b[key]) <= tolerance for key in a)


def compare(silq, slq2d, number):
    """What is wrong with a batch, as a list of texts."""
    text = batch(number)
    wrong = []
    with tempfile.TemporaryDirectory() as work:
        source, program = os.path.join(work, "reflections.slq"), os.path.join(work, "reflections")
        with open(source, "w", encoding="utf-8") as file:
            file.write(text)
        calls = ["--run=g0()"] + [f"--and-run=g{k}()" for k in range(1, PER_BATCH)]
        built = subprocess.run([slq2d, "--print-format=json-stream", f"--exe={program}", *calls, source], text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=900, check=False)
        if built.returncode:
            return [f"batch {number}: slq2d: {built.stdout[:2000]}"]
        reference = None
        for settings in SETTINGS:
            ran = subprocess.run([program], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900, check=False,
                                 env={**os.environ, **settings})
            if ran.returncode or ("SLQ_CHECK" not in settings or settings["SLQ_CHECK"] != "2") and ran.stderr:
                wrong.append(f"batch {number}, {settings}: {ran.returncode}, {ran.stderr[:1000]}")
                if reference is None:
                    break
                continue
            if reference is None:
                reference = states(ran.stdout)
                continue
            for k, (a, b) in enumerate(zip(reference, states(ran.stdout), strict=True)):
                # (Each round rounds: the gates H, one after the other, do not keep the norm, a reflection does.)
                if not close(a, b, 1e-11):
                    wrong.append(f"batch {number}, {settings}: g{k} has another state")
        if reference is not None:
            said = subprocess.run([silq, "--run=g0()", "--print-format=json-stream", source], text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=3000, check=False)
            if not close(states(said.stdout)[0], reference[0], 1e-11):
                wrong.append(f"batch {number}: g0 has another state than in the simulator")
    return wrong


def main(silq, slq2d, first, count):
    bad = 0
    for number in range(int(first), int(first) + int(count)):
        wrong = compare(silq, slq2d, number)
        bad += len(wrong)
        print(f"batch {number}: " + ("the same" if not wrong else "\n".join(wrong)), flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
