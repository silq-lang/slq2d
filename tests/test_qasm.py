"""Programs of OpenQASM 2 and 3, run by slq2d: programs that check themselves,
made-up ones against the simulator of random_qasm.py, what is wrong with a
program, and the options. (Nothing here needs the Silq interpreter.)"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402
import random_ands  # noqa: E402
import random_loops  # noqa: E402
import random_coins  # noqa: E402
import random_groups  # noqa: E402
import random_outcomes  # noqa: E402
import random_parts  # noqa: E402
import random_qasm  # noqa: E402
from random_circuits import states  # noqa: E402
from random_walks import apart  # noqa: E402

PROGRAMS = Path(__file__).resolve().parent / "qasm"

# What is wrong with these, and where.
WRONG = [
    ("OPENQASM 2.0; qreg q[2]; h q[0];", 'the gate `h` is not defined: `include "qelib1.inc";` has it'),
    ("qreg q[2]; h q[0];", 'the gate `h` is not defined: `include "stdgates.inc";` has it'),
    ('include "qelib1.inc"; qreg q[2]; h q[2];', "the index 2 is out of range: there are 0 to 1"),
    ('include "qelib1.inc"; qreg q[2]; cx q[0], q[0];', "the same qubit twice in one gate"),
    ('include "qelib1.inc"; qreg q[2]; qreg r[3]; cx q, r;', "registers of 2 and of 3 qubits in one gate"),
    ('include "qelib1.inc"; qreg q[2]; rx q[0];', "`rx` takes 1 argument, not 0"),
    ('include "qelib1.inc"; qreg q[2]; cx q[0];', "`cx` is done to 2 qubits, not to 1"),
    ('include "qelib1.inc"; qreg q[2]; creg c[3]; measure q -> c;', "2 qubits are measured into 3 bits"),
    ('include "qelib1.inc"; qreg q[2]; creg q[3];', "`q` is defined twice"),
    ('include "qelib1.inc"; qreg q[2]; h r[0];', "`r` is not defined"),
    ('include "qelib1.inc"; opaque g a; qreg q[2]; g q[0];', "nothing says what the gate `g` does: it is `opaque`"),
    ('include "qelib1.inc"; gate g a { h b; } qreg q[2];', "`b` is not defined"),
    ('include "qelib1.inc"; qreg q[2]; h q[0]', "expected `;`, not the end of the file"),
    ("OPENQASM 4.0;", "OpenQASM 4.0 is not supported, but 2.0, 3.0 and 3.1"),
    ("OPENQASM 3.0; int x = y;", "`y` is not defined"),
    ("OPENQASM 3.0; const int x = 1; x = 2;", "`x` cannot be assigned to"),
    ("OPENQASM 3.0; int n = 3; qubit[n] q;", "the size of a register has to be a whole number that is known before the program runs"),
    ("OPENQASM 3.0; bit[3] b = \"01\";", "`bit[2]` cannot be converted to `bit[3]`"),
    ("OPENQASM 3.0; break;", "outside of a loop"),
    ("OPENQASM 3.0; return 1;", "`return` outside of a subroutine"),
    ("OPENQASM 3.0; qubit q; int n = 1; def f() { n = 2; }", "`n` is a variable of the program, which a subroutine does not see"),
    ("OPENQASM 3.0; qubit[2] q; def f(qubit a, qubit b) { } f(q[0], q[0]);", "the same qubit twice in one call"),
    ("OPENQASM 3.0; def f(int a) -> int { return a; } int n = f(1, 2);", "`f` takes 1 argument, not 2"),
    ("OPENQASM 3.0; complex[float[64]] c;", "complex numbers are not supported"),
    ("OPENQASM 3.0; extern f(int) -> int;", "`extern` functions are not supported"),
    ("OPENQASM 3.0; input angle a;", "the input `a` has no value: `--run=a=…` gives it one"),
    ("OPENQASM 3.0; int x = 1 / 0;", "division by zero"),
    ("OPENQASM 3.0; qubit q; pow(0.5) @ g q;", "the gate `g` is not defined"),
    ('OPENQASM 3.0; include "stdgates.inc"; gate g a, b { cx a, b; h a; } qubit[2] q; pow(0.5) @ g q[0], q[1];',
     "only a gate on one qubit, under any conditions, can be taken to a power that is not an integer"),
]
# What goes wrong only when they run.
FAILS = [
    ("int n = 3; qubit[3] q; x q[n];", "index out of bounds"),
    ("int n = 3; bit[3] b; b[n] = 1;", "index out of bounds"),
    ("int n = 0; int m = 5 / n;", "division by zero"),
    ("int n = 0; int m = 5 % n;", "division by zero"),
    ("int n = 0; for int i in [0:n:5] { }", "a range with the step 0"),
    ("int n = 1; qubit[3] q; cx q[n], q[1];", "the same qubit twice in one gate"),
    ("int n = 1; qubit[3] q; def f(qubit a, qubit b) { } f(q[n], q[1]);", "the same qubit twice in one call"),
    ("int n = 1; qubit[4] q; cx q[0:n], q[2:2];", "registers of different sizes in one gate"),
    ("int n = 7; array[int[8], 4] a; a[n] = 1;", "index out of bounds"),
    ("def f(int a) -> int { if (a > 1) { return 1; } } int n = f(1);", "the subroutine `f` ends without a result"),
]


class QasmTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.slq2d = os.environ.get("SLQ2D")
        if not cls.slq2d:
            cls.slq2d = str(Path(__file__).resolve().parent.parent / "build" / "slq2d")
        if not Path(cls.slq2d).is_file():
            raise unittest.SkipTest(f"no slq2d at {cls.slq2d}")
        cls.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2d-qasm-")
        cls.work = Path(cls.temporary_directory.name)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "temporary_directory"):
            cls.temporary_directory.cleanup()

    def run_slq2d(self, *arguments, **environment):
        ran = subprocess.run([self.slq2d, *map(str, arguments)], cwd=self.work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             timeout=900, check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache"), **environment})
        return ran.returncode, ran.stdout, ran.stderr

    def file(self, name, text):
        path = self.work / name
        path.write_text(text)
        return path

    def output(self, *arguments, **environment):
        status, text, error = self.run_slq2d(*arguments, **environment)
        self.assertEqual((status, error), (0, ""), f"{arguments}: {text[-300:]}")
        return text

    def test_programs_that_check_themselves(self):
        # (Each of them as it is, where what can be is a table, and as D code alone.)
        programs = sorted(PROGRAMS.glob("*.qasm"))
        self.assertGreaterEqual(len(programs), 5)
        for program in programs:
            for how in ({}, {"SLQ2D_QASM_TABLE": "0"}):
                with self.subTest(program=program.name, **how):
                    text = self.output(program, "--print-format=json-stream", **how)
                    value = json.loads(text.strip().split("\n")[-1])["entries"][0]["basis_state"]
                    ok = value[0] if isinstance(value[0], list) else value
                    self.assertGreaterEqual(len(ok), 20)
                    self.assertEqual([k for k, holds in enumerate(ok) if not holds], [])

    def test_random_programs(self):
        os.environ["SLQ2D_CACHE"] = str(self.work / "cache")
        try:
            for how, seeds in (({}, [*range(400), 23709]), ({"SLQ_CHECK": "1"}, range(400, 500)), ({"SLQ2D_QASM_TABLE": "0"}, range(500, 530)),
                               ({"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}, range(600, 700)), ({"SLQ_FULL_ROWS": "0"}, range(700, 800)),
                               ({"SLQ_QASM_LATE": "1"}, range(800, 1100)), ({"SLQ_QASM_FUSE": "0", "SLQ_FULL_ROWS": "2"}, range(1100, 1200)),
                               ({"SLQ_QASM_MOVES": "1", "SLQ_FULL_ROWS": "1", "SLQ_HOLES": "64", "SLQ_CHECK": "1"}, range(1200, 1300))):
                os.environ.update(how)
                try:
                    for seed in seeds:
                        with self.subTest(seed=seed, **how):
                            self.assertIsNone(random_qasm.check(self.slq2d, seed, str(self.work)))
                finally:
                    for name in how:
                        del os.environ[name]
        finally:
            del os.environ["SLQ2D_CACHE"]

    def test_a_measurement_that_leaves_one_basis_state(self):
        # The last `swap` changes a qubit under a condition on that same qubit, as another one is a copy of it, and after the measurement
        # it is known what each qubit is. (Once, one amplitude was wrong, and for the other outcome the program did not end.)
        gates = "rx(1.43) q[0]; cx q[0], q[1]; cx q[1], q[2]; swap q[0], q[1]; c = measure q[0]; cy q[2], q[0]; reset q[1]; y q[2]; negctrl @ swap q[3], q[0], q[2];"
        program = self.file("one.qasm", f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[4] q;\nbit c;\n{gates}\n')
        printed = {self.output(program, f"--seed={seed}") for seed in range(16)}
        self.assertEqual(printed, {f" √1.0000000∠1.5707963 · |([{1 - c},0,0,0],{c})⟩\n" for c in range(2)})

    def test_a_bit_that_is_set_after_a_measurement(self):
        # (The gates of the `ccx` are written as one, so the table is not in the order of the program.)
        ccx = "h q[2]; cx q[1], q[2]; tdg q[2]; cx q[0], q[2]; t q[2]; cx q[1], q[2]; tdg q[2]; cx q[0], q[2]; t q[1]; t q[2]; h q[2]; cx q[0], q[1]; t q[0]; tdg q[1]; cx q[0], q[1];"
        program = self.file("set.qasm", f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[3] q;\nbit[2] c;\nx q[0]; x q[1];\n{ccx}\nc[0] = measure q[2];\nc[0] = 0;\nc[1] = measure q[2];\n')
        self.assertEqual(self.output(program), " √1.0000000 · |([1,1,1],[0,1])⟩\n")

    def test_how_often_outcomes_come(self):
        os.environ.update({"SLQ2D_CACHE": str(self.work / "cache"), "SLQ_QASM_LATE": "1"})
        try:
            for options, seeds in (((), range(60)), (("--bits",), range(60, 120))):
                for seed in seeds:
                    with self.subTest(seed=seed, options=options):
                        self.assertIsNone(random_qasm.check(self.slq2d, seed, str(self.work), options, 1000))
        finally:
            del os.environ["SLQ2D_CACHE"], os.environ["SLQ_QASM_LATE"]

    def test_circuits_with_more_qubits_than_a_state_can_have(self):
        # Three layers on a chain, all measured: the state of the qubits together would have 2^200 rows.
        n = 200
        chain = f'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[{n}];\ncreg c[{n}];\nh q;\n'
        for angle in (0.3, 0.7):
            chain += "".join(f"cx q[{i}],q[{i + 1}];\nrz({angle}) q[{i + 1}];\ncx q[{i}],q[{i + 1}];\n" for i in range(n - 1)) + "rx(0.9) q;\n"
        lines = self.output(self.file("chain.qasm", chain + "measure q -> c;\n"), "--repeat=30").split("\n")[:-1]
        self.assertEqual(len(set(lines)), 30)
        # (Qubits that are measured from the last one on, and one by one.)
        self.output(self.file("chain2.qasm", chain + "".join(f"measure q[{i}] -> c[{i}];\n" for i in reversed(range(n)))), "--repeat=30")
        # A swap test: what is measured is one qubit, and the final state of the others is not to be written down.
        m = 60
        swaps = "".join(f"cswap q[0],q[{i}],q[{i + m}];\n" for i in range(1, m + 1))
        for other, ones in (("ry(0.8) q[{}];\n", (0, 0)), ("ry(0.8) q[{}]; z q[{}];\n", (30, 170))):
            text = f'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[{2 * m + 1}];\ncreg c[1];\nh q[0];\n'
            text += "".join(f"ry(0.8) q[{i}];\n" + other.format(i + m, i + m) for i in range(1, m + 1)) + swaps + "h q[0];\nmeasure q[0] -> c[0];\n"
            lines = self.output(self.file("swaps.qasm", text), "--bits", "--repeat=200", "--seed=3").split("\n")[:-1]
            self.assertEqual(set(lines) - {"[0]", "[1]"}, set())
            self.assertGreaterEqual(lines.count("[1]"), ones[0])
            self.assertLessEqual(lines.count("[1]"), ones[1])

    def test_ands_into_fresh_qubits(self):
        os.environ["SLQ2D_CACHE"] = str(self.work / "cache")
        try:
            for how, numbers, large in (({}, range(40), False), ({"SLQ_QASM_BASES": "1", "SLQ_CHECK": "1"}, range(40, 80), False), ({"SLQ_QASM_BASES": "1", "SLQ_QASM_FUSE": "0"}, range(80, 120), False),
                                        ({}, range(10), True), ({"SLQ_QASM_FUSE": "0"}, range(10, 20), True)):
                os.environ.update(how)
                try:
                    for number in numbers:
                        with self.subTest(number=number, large=large, **how):
                            self.assertIsNone(random_ands.check(self.slq2d, number, self.work, large))
                finally:
                    for name in how:
                        del os.environ[name]
        finally:
            del os.environ["SLQ2D_CACHE"]

    def test_long_loops(self):
        # (An error of rounding in what waited for a qubit was twice as large after each round: after 60 the amplitudes were 1e13.)
        gates = [("x", None, 0, []), ("x", None, 1, []), ("x", None, 2, [0, 1]), ("h", None, 0, []), ("p", -2.7, 2, []), ("x", None, 2, [0, 1])]
        program = self.file("growing.qasm", random_loops.qasm(3, 60, gates))
        self.assertEqual(self.output(program, "--run"), " √0.2390067∠0.6814090 · |[0,0,0]⟩\n+√0.2612404∠1.1230016 · |[0,0,1]⟩\n"
                                                        "+√0.2498764∠0.9705718 · |[1,0,0]⟩\n-√0.2498764∠0.8338389 · |[1,0,1]⟩\n")
        os.environ["SLQ2D_CACHE"] = str(self.work / "cache")
        try:
            for number in (*range(6), 41, 117, 137, 208, 318, 351, 364, 372):
                with self.subTest(number=number):
                    self.assertIsNone(random_loops.check(self.slq2d, number, self.work, only_qasm=number > 2))
        finally:
            del os.environ["SLQ2D_CACHE"]

    def test_qubits_that_stay_in_another_basis(self):
        # Thirty values move where two qubits are 1, and back. The `h` at the end of each move and at the start of the way back leave each other out:
        # in between, the state would have 2^30 rows.
        n = 30
        moves = [random_ands.move([(0, False), (1, True)], 2 + k, 2 + n + k) for k in range(n)]
        gates = random_ands.without_pairs([gate for way in (moves, [random_ands.back(move) for move in reversed(moves)]) for move in way for gate in move])
        text = f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{2 + 2 * n}] q;\nh q[0]; h q[1];\n' + "".join(f"x q[{2 + k}];\n" for k in range(0, n, 2)) + "\n".join(gates) + "\n"
        status, out, said = self.run_slq2d(self.file("moves.qasm", text), SLQ_PROFILE="1")
        values = ",".join(str(1 - k % 2) for k in range(n)) + ",0" * n
        self.assertEqual((status, out), (0, "\n".join((" +"[k > 0] + f"√0.2500000 · |[{a},{b},{values}]⟩") for k, (a, b) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1)))) + "\n"))
        self.assertLessEqual(int(re.search(r"largest state (\d+) rows", said)[1]), 1 << 14)

    def test_ands_of_many_qubits(self):
        # "Ands" of up to five qubits, and moves that such ones decide, in Cliffords and Ts: only the five that begin in a superposition make rows.
        n = 5
        for ways in (1, 2):
            things = [random_ands.relative([(q, q % 2 == 1) for q in range(k)], [], n, False) for k in (3, 4, 5)]
            things += [random_ands.move([(q, q % 3 == 0) for q in range(k)], n + 1, n + 2) for k in (1, 2, 3)]
            # (And each taken back, at once or at the end: then the `h` between two of them that follow one another are left out.)
            order = [gate for thing in things for gate in (thing + random_ands.back(thing) if ways == 1 else thing)]
            if ways == 2:
                order += [gate for thing in reversed(things) for gate in random_ands.back(thing)]
            gates = random_ands.without_pairs(order)
            text = f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{n + 3}] q;\nx q[{n + 1}];\n' + "".join(f"h q[{q}];\n" for q in range(n)) + "\n".join(gates) + "\n"
            with self.subTest(ways=ways):
                status, out, said = self.run_slq2d(self.file("ands.qasm", text), SLQ_PROFILE="1", SLQ_QASM_BASES="0")
                self.assertEqual((status, out.count("⟩"), out.count("√0.0312500 · |[") + out.count("-"), out.count(",0,1,0]")), (0, 1 << n, 1 << n, 1 << n))
                self.assertLessEqual(int(re.search(r"largest state (\d+) rows", said)[1]), 1 << n)

    def test_qubits_that_are_measured_one_after_the_other(self):
        # Made up programs (see random_outcomes.py) that measure the qubits of a full state, with gates in between, some of them many times.
        with mock.patch.dict(os.environ, {"SLQ2D_CACHE": str(self.work / "cache")}):
            for seed in range(1, 41):
                with self.subTest(seed=seed):
                    self.assertIsNone(random_outcomes.check(self.slq2d, seed, str(self.work)))
            for seed in range(100, 104):
                with self.subTest(seed=seed, runs=2000):
                    self.assertIsNone(random_outcomes.check(self.slq2d, seed, str(self.work), (), 2000))

    def test_ands_with_the_same_conditions(self):
        # An "and" after the other on one qubit, each used and taken back, while others ask for the same qubits in between: the `h` between two of them are left out.
        n = 5
        gates, plain = [], []
        for k in range(8):
            controls = [(k % n, k % 2 == 1), ((k + 1) % n, k % 3 == 0)]
            thing = random_ands.relative(controls, [], n, False)
            used = [f"cx q[{n}], q[{n + 1 + k}];", f"ccx q[{k % n}], q[{(k + 1) % n}], q[{n + 1 + (k + 3) % 8}];",
                    f"negctrl @ ctrl @ x q[{(k + 1) % n}], q[{(k + 2) % n}], q[{n + 1 + (k + 5) % 8}];"]
            gates += [*thing, *used, *random_ands.back(thing)]
            plain += [random_ands.x(controls, n), *used, random_ands.x(controls, n)]
        begin = f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{n + 9}] q;\n' + "".join(f"h q[{q}];\n" for q in range(n))
        right = self.run_slq2d(self.file("plain.qasm", begin + "\n".join(plain) + "\n"))[:2]
        status, out, said = self.run_slq2d(self.file("ands.qasm", begin + "\n".join(random_ands.without_pairs(gates)) + "\n"), SLQ_PROFILE="1", SLQ_QASM_BASES="0")
        self.assertEqual((status, out), right)
        self.assertLessEqual(int(re.search(r"largest state (\d+) rows", said)[1]), 1 << n)

    def test_gates_that_are_put_together(self):
        # Circuits of few kinds of gates leave the same state as one gate after the other (see random_groups.py).
        for number in range(100):
            with self.subTest(number=number):
                self.assertIsNone(random_groups.check(self.slq2d, number, self.work))

    def test_gates_that_change_places(self):
        # Many rotations on some qubits and then other gates on others: in a pass over the state, the latter can come first. (Amplitudes were lost there.)
        lines = [f"ry({1 + k / 10:.1f}) q[{k}];" for k in range(17)] + [f"cx q[{k}],q[{k + 1}];" for k in range(16)]
        lines += [f"ry(2.15) q[{10 + k}]; cx q[{10 + k}],q[{10 + (k + 1) % 7}];" for _ in range(8) for k in range(7)]
        lines += [f"h q[{k}]; t q[{k}]; cx q[{k}],q[{(k + 1) % 4}];" for _ in range(8) for k in range(4)]
        source = self.file("places.qasm", 'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[17];\n' + "\n".join(lines) + "\n")
        found, right = (states(self.output("--print-format=json-stream", source, SLQ_FULL_ROWS=rows))[0] for rows in ("16", "0"))
        self.assertEqual(len(found), len(right))
        self.assertLess(apart(found, right), 1e-9)

    def test_random_circuits_of_parts(self):
        # Many gates on a few qubits each, in states that are full (see random_parts.py; 17, 53 and 61 are ones that lost amplitudes).
        for number in [1, 2, 3, 4, 17, 53, 61]:
            with self.subTest(number=number):
                self.assertIsNone(random_parts.check(self.slq2d, number, self.work))

    def test_measurements_that_take_something_back(self):
        # The sum of two registers with a carry that is taken back bit by bit: the outcomes are coins, and the state is never larger than it is without them.
        n = 6
        a, b, c = (lambda k: f"q[{k}]"), (lambda k: f"q[{n + k}]"), (lambda k: f"q[{2 * n + k}]")
        lines = [f"h {a(k)}; h {b(k)};" for k in range(n)]
        for k in range(n - 1):
            if k:
                lines.append(f"cx {c(k - 1)}, {a(k)}; cx {c(k - 1)}, {b(k)};")
            lines.append(f"ccx {a(k)}, {b(k)}, {c(k)};")
            if k:
                lines.append(f"cx {c(k - 1)}, {c(k)};")
        lines.append(f"cx {c(n - 2)}, {b(n - 1)};")
        for k in reversed(range(n - 1)):
            if k:
                lines.append(f"cx {c(k - 1)}, {c(k)};")
            lines.append(f"h {c(k)}; m[{k}] = measure {c(k)}; if (m[{k}]) {{ x {c(k)}; cz {a(k)}, {b(k)}; }}")
            if k:
                lines.append(f"cx {c(k - 1)}, {a(k)};")
        lines += [f"cx {a(k)}, {b(k)};" for k in range(n)] + [f"h {b(k)};" for k in range(n)]
        text = f'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[{3 * n - 1}] q;\nbit[{n - 1}] m;\n' + "\n".join(lines) + "\n"
        status, out, said = self.run_slq2d(self.file("sum.qasm", text), SLQ_PROFILE="1", SLQ_QASM_SHOW="1")
        self.assertEqual(status, 0)
        # (The sum is in all numbers, whatever the other register is.)
        self.assertEqual(out.count("⟩"), 1 << n)
        self.assertNotIn("-√", out)
        self.assertEqual((said.count("\ntoss "), said.count("\nmeasure "), said.count("\ntest ")), (n - 1, 0, 0))
        self.assertLessEqual(int(re.search(r"largest state (\d+) rows", said)[1]), 1 << 2 * n)

    def test_programs_that_go_on_by_what_they_find(self):
        os.environ["SLQ2D_CACHE"] = str(self.work / "cache")
        try:
            for how, numbers, runs in (({}, range(60), 1), ({}, range(60, 80), 300), ({"SLQ_QASM_BASES": "1", "SLQ_CHECK": "1"}, range(80, 100), 1), ({"SLQ_QASM_FUSE": "0"}, range(100, 110), 1)):
                os.environ.update(how)
                try:
                    for number in numbers:
                        with self.subTest(number=number, runs=runs, **how):
                            self.assertIsNone(random_coins.check(self.slq2d, number, self.work, runs))
                finally:
                    for name in how:
                        del os.environ[name]
        finally:
            del os.environ["SLQ2D_CACHE"]

    def test_what_is_wrong_with_a_program(self):
        for k, (text, message) in enumerate(WRONG):
            with self.subTest(text=text):
                status, out, error = self.run_slq2d(self.file(f"wrong{k}.qasm", text))
                self.assertEqual((status, out), (1, ""))
                first, line, marks = error.split("\n")[:3]
                self.assertIn(": error: " + message, first)
                self.assertRegex(first, r"^\S*wrong\d+\.qasm:1:\d+: ")
                self.assertEqual(line, text)
                self.assertEqual(int(first.split(":")[2]), len(marks) - len(marks.lstrip()))

    def test_what_goes_wrong_when_a_program_runs(self):
        for k, (text, message) in enumerate(FAILS):
            with self.subTest(text=text):
                text = 'include "stdgates.inc"; ' + text
                status, out, error = self.run_slq2d(self.file(f"fails{k}.qasm", text))
                self.assertEqual((status, out), (1, ""))
                first, line = error.split("\n")[:2]
                self.assertIn(": error: " + message, first)
                self.assertEqual(line, text)

    def test_registers_are_printed_in_the_order_of_the_program(self):
        bell = self.file("bell.qasm", 'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[2];\ncreg c[3];\nqreg r[1];\nh q[0];\ncx q[0],q[1];\nx r[0];\n')
        self.assertEqual(self.output(bell), " √0.5000000 · |([0,0],[0,0,0],[1])⟩\n+√0.5000000 · |([1,1],[0,0,0],[1])⟩\n")
        one = self.file("one.qasm", 'include "stdgates.inc";\nqubit[2] q;\nh q[1];\ns q[1];\n')
        self.assertEqual(self.output(one), " √0.5000000∠0.0000000 · |[0,0]⟩\n+√0.5000000∠1.5707963 · |[0,1]⟩\n")
        self.assertEqual(self.output(one, "--style=compact", "--coords=cartesian"), "(0.707107+0i)·|[0,0]⟩+(0+0.707107i)·|[0,1]⟩\n")
        other = self.file("other.qasm", "int n = 3;\noutput float x;\nbit b = 1;\nx = n / 2.0;\n")
        self.assertEqual(self.output(other), "1.5\n")
        several = self.file("several.qasm", "int n = -3;\nfloat x = 0.5;\nangle[8] a = pi;\nbit[2] b = \"01\";\nbool t = true;\narray[int[8], 2, 2] m = {{1, 2}, {3, 4}};\n")
        self.assertEqual(self.output(several), "(-3,0.5,3.141592653589793,[1,0],1,[[1,2],[3,4]])\n")

    def test_options(self):
        coin = self.file("coin.qasm", 'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[1];\ncreg c[1];\nh q[0];\nmeasure q -> c;\n')
        lines = self.output(coin, "--repeat=200", "--seed=5").split("\n")[:-1]
        self.assertEqual(len(lines), 200)
        self.assertEqual({line[-10:] for line in lines}, {"|([0],[0])⟩"[-10:], "|([1],[1])⟩"[-10:]})
        self.assertEqual(self.output(coin, "--repeat=200", "--seed=5").split("\n")[:-1], lines)
        program = self.work / "coin"
        self.output(coin, f"--exe={program}")
        ran = subprocess.run([program, "--repeat=200", "--seed=5"], capture_output=True, text=True, check=True)
        self.assertEqual(ran.stdout.split("\n")[:-1], lines)
        turn = self.file("turn.qasm", 'include "stdgates.inc";\ninput angle θ;\ninput int n;\nqubit[3] q;\nfor int i in [0:n - 1] rx(θ) q[i];\nbit[3] c = measure q;\n')
        self.assertEqual(self.output(turn, "--run=θ=2*(pi/2), n=2")[-20:], "|([1,1,0],[1,1,0])⟩\n"[-20:])
        self.assertEqual(self.output(turn, "--run=θ=pi,n=2", "--bits"), "[1,1,0]\n")
        self.assertEqual(self.run_slq2d(self.file("one.slq", "def main()=>1;\n"), "--bits"), (1, "", "slq2d: `--bits` is for programs of OpenQASM\n"))
        self.assertIn("the input `n` has no value", self.run_slq2d(turn, "--run=θ=1")[2])
        self.assertIn("the program has no input `m`", self.run_slq2d(turn, "--run=θ=1,n=2,m=3")[2])

    def test_included_files(self):
        folder = self.work / "parts"
        folder.mkdir()
        (folder / "gates.inc").write_text('gate twice(a) q { rx(a) q; rx(a) q; }\ninclude "more.inc";\n')
        (folder / "more.inc").write_text("const int size = 2;\n")
        main = self.file("main.qasm", 'OPENQASM 3.0;\ninclude "stdgates.inc";\ninclude "parts/gates.inc";\nqubit[size] q;\ntwice(pi / 2) q;\nbit[2] c = measure q;\n')
        self.assertIn("|([1,1],[1,1])⟩", self.output(main))
        (folder / "more.inc").write_text("const int size = two;\n")
        self.assertIn("parts/more.inc:1:17: error: `two` is not defined", self.run_slq2d(main)[2])
        (folder / "more.inc").write_text('include "gates.inc";\n')
        self.assertIn("includes itself", self.run_slq2d(main)[2])

    def test_large_registers(self):
        # A state of two rows on 300 qubits, and bits in several words.
        n = 300
        text = f'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[{n}];\ncreg c[{n}];\nh q[7];\n' + "".join(f"cx q[{(7 + i) % n}],q[{(8 + i) % n}];\n" for i in range(n - 1))
        self.assertEqual(self.output(self.file("ghz.qasm", text)).count("1," * (n - 1) + "1"), 1)
        lines = self.output(self.file("ghzm.qasm", text + "x q[100];\nmeasure q -> c;\nx q[100];\nif(c==1) x q[0];\n"), "--repeat=20").split("\n")[:-1]
        for line in lines:
            q, c = json.loads("[" + line[line.index("(") + 1:line.index(")")] + "]")
            self.assertEqual(len(set(q)), 1)
            self.assertEqual([k for k in range(n) if c[k] != q[k]], [100])
        self.assertEqual(len(set(lines)), 2)


if __name__ == "__main__":
    unittest.main()
