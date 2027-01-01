"""Differential tests of slq2d against the Silq interpreter on small probes."""
from __future__ import annotations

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

PROBES = Path(__file__).resolve().parent / "probes"

# file -> (entries compared by value, entries that must fault out of bounds)
CASES = {
    "scalars.slq": (["e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8"], []),
    "bits.slq": (["f1", "f2", "f3", "f4", "f5", "f6"], []),
    "tables.slq": (["g1", "g2", "g3", "g4"], ["g5", "g6"]),
    "arrays.slq": (["h1", "h4", "h5", "h6", "h7", "h9"], ["h2", "h3", "h8"]),
    "wide.slq": (["u1", "u2"], []),
    "format.slq": (list("abcdefghijkl"), []),
}


def functions_of(generated: str) -> str:
    """The functions of the program in the generated D code, which come after what every program has."""
    return generated[re.search(r"^(pragma\(inline,true\) )?@slqOwnFrame [^(]* slq_\w+\(", generated, re.M).start():]


class ProbeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tools = differential.find_tools()
        cls.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2c-tests-")
        cls.work = Path(cls.temporary_directory.name)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "temporary_directory"):
            cls.temporary_directory.cleanup()

    def test_values_match_the_interpreter(self):
        for name, (entries, _) in CASES.items():
            differential.compare_values(self, self.tools, self.work, PROBES, name, entries, Path(name).stem)

    def test_out_of_bounds_faults_on_both_sides(self):
        for name, (_, faulting) in CASES.items():
            for entry in faulting:
                with self.subTest(source=name, entry=entry):
                    differential.compare_fault(
                        self, self.tools, self.work, PROBES, name, entry, f"{Path(name).stem}-{entry}"
                    )

    def test_run_expression_prints_like_the_interpreter(self):
        # `--run=EXPR` with the output compared as an exact string.
        cases = [("format.slq", e) for e in ("measure(e())", "(a(),b(),c())", "f()", "(l(),j())")]
        # Tuples mixing classical and quantum components, and ℕ with ℤ.
        cases += [("mixed.slq", f"{name}()") for name in "abcdefg"]
        # Array literals, concatenation, loops, global constants, tuple equality...
        cases += [("constructs.slq", f"{name}()") for name in
                  ("lit", "cat", "app", "idx", "glob", "wh", "rp", "flip", "cn", "nsub", "eq", "pass",
                   "dw", "dwonce", "dwreset", "dwqubit", "dwboth")]
        # Unbounded integers, rationals, reals, modular integers and their conversions.
        cases += [("numbers.slq", f"{name}()") for name in
                  ("big", "rational", "real_", "modular", "convert", "kinds", "widen", "digits")]
        cases += [("numbers.slq", "spread(4000)")]
        # Gates, measurements and calls in the middle of expressions (with a certain outcome).
        cases += [("effects.slq", f"{name}()") for name in
                  ("bit", "one", "lazy", "residues", "checked", "dowhile", *(f"nested{k}" for k in range(1, 12)))]
        for number, (source, expression) in enumerate(cases):
            with self.subTest(source=source, expression=expression):
                reference = differential.interpret_expression(self.tools, PROBES, [source], expression)
                self.assertNotIn("error", reference)
                ran = differential.run_binary(
                    differential.build_expression(self.tools, self.work, PROBES, [source], expression, f"run-{number}")
                )
                self.assertEqual(ran.returncode, 0, ran.stderr)
                self.assertEqual(ran.stdout, reference)

    def test_unbounded_integers_do_not_wrap(self):
        # ℕ and ℤ are unbounded: a value beyond 64 bits is computed exactly.
        self.assertEqual(differential.interpret(self.tools, PROBES, "wide.slq", "u1").strip(), "100000000000000000000")
        ran = differential.run_binary(differential.build(self.tools, self.work, PROBES, "wide.slq", ["u1"], "wide-u1"))
        self.assertEqual((ran.returncode, ran.stdout.strip()), (0, "100000000000000000000"), ran.stderr)

    def test_blocks_that_no_basis_state_takes(self):
        # The simulator runs a block under a quantum condition that no basis
        # state takes on a ghost state, where what is classical fails as
        # anywhere, in a function that is called too, also after a failure
        # of the ghost's own quantum values; and so the code after a `return`
        # that every basis state has taken. What goes on runs as it did.
        message = "result of sub is negative"
        failing = [(f"fa{k}()", message) for k in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16)]
        failing += [("fa12()", "division by zero"), ("fa13()", "division by zero"), ("fa14()", "index out of bounds")]
        failing += [(f"fa{k}()", "index out of bounds") for k in (17, 18, 19, 20, 21, 22)]
        failing += [("fb1()", message), ("fb2()", message), ("fc1()", message), ("fc2()", message), ("fc3()", "index out of bounds"), ("fc4()", message)]
        failing += [("fd1()", "`7` is not a canonical representative modulo `7`"), ("fd2()", "bad forget"), ("fe1()", "assertion failure")]
        failing += [("fe2()", "assertion failure"), ("fe3()", "assertion failure"), ("fe4()", message), ("fe5()", "index out of bounds")]
        failing += [("fe6()", message), ("fe7()", "division by zero"), ("fe8()", "division by zero"), ("fe9()", "index out of bounds")]
        failing += [("fg1()", "division by zero"), ("fg2()", "index out of bounds"), ("fg3()", "index out of bounds"), ("fg4()", message)]
        failing += [(f"fg{k}()", "division by zero") for k in (5, 6, 7)]
        failing += [("ge1()", "index out of bounds"), ("ge2()", "index out of bounds"), ("ge3()", message), ("ge4()", "index out of bounds"), ("ge5()", message)]
        failing += [(f"fh{k}()", "index out of bounds") for k in range(1, 11)]
        differential.compare_failures(self, self.tools, PROBES, "ghosts.slq", failing)
        calls = ["ok1()", "ok2()", "ok3(4)", "ok4()", "ok6()", "ok8()", "ok9()", "ok10()", "ok11()", "ok12()", "ok13()", "ok14()", "ok15()", "ok16()", "ok17()", "ok18()", "ok19()", "ok20()", "ok21()", "ok22()", "ok23()",
                 "ok24()", "ok25()", "ok26()", "ok27()", "ok28()", "ok29()", "ok30()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ghosts.slq"], calls, "ghosts")
        # What the block that the state takes defines and changes is not touched by the ghost of the other, and what
        # follows a block that returned starts from the other.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ghosts.slq"], [f"dv{k}()" for k in range(1, 17)], "ghosts-defined")
        # What a `lifted` function gives for classical values counts in a ghost, whatever its types are; and what the
        # types call quantum cannot fail there.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ghosts.slq"], [f"cv{k}()" for k in range(1, 10)], "ghosts-values")
        # Functions that are called again with the same classical arguments, which run without ghosts then.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ghosts.slq"], [f"ag{k}()" for k in range(1, 6)], "ghosts-again")
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ghosts.slq"], ["ah1()", "ah4()"], "ghosts-replaced")
        self.superposed("ghosts.slq", ["ah2()", "ah3()", "ah5()"], "ghosts-bits")

    def test_places_that_cannot_fail_make_no_ghosts(self):
        # A vector of a known length, an index that the counters of the loops around, the arguments of the calls and the
        # constants of the program keep in range, also of a table or of a vector whose length is computed: a block with
        # nothing but these needs no ghost. (The last function of the file does, for an `n` that could be 0.)
        import subprocess
        source = (PROBES / "nofail.slq").read_text(encoding="utf-8")
        calls = re.findall(r"(?m)^def (n\d+)\(\)", source)
        self.assertGreater(len(calls), 10)
        def emitted(*names):
            ran = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={names[0]}()", *(f"--and-run={name}()" for name in names[1:]), "nofail.slq"],
                                 cwd=PROBES, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
            self.assertEqual((ran.returncode, ran.stderr), (0, ""))
            return ran.stdout.count(") {{\n") - ran.stdout.count("static if (slqK")
        for name in calls[:-1]:
            with self.subTest(name=name):
                self.assertEqual(emitted(name), 0)
        self.assertGreater(emitted(calls[-1]), 0)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["nofail.slq"], [f"{name}()" for name in calls], "nofail")

    def test_what_is_known_of_numbers_and_lengths(self):
        # From the conditions around, from all calls, and of what functions hand on to themselves: what is known to be in range
        # makes no ghost, and what is not still fails.
        import subprocess
        fail = {1: "result of sub is negative", 3: "result of sub is negative", 20: "result of sub is negative", 34: "result of sub is negative",
                **{k: "index out of bounds" for k in (6, 9, 12, 19, 23, 26, 37, 39)}}
        differential.compare_failures(self, self.tools, PROBES, "whatisknown.slq", [(f"f{k}()", message) for k, message in fail.items()])
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["whatisknown.slq"],
                                         [f"f{k}()" for k in range(1, 40) if k not in fail and k != 24], "whatisknown")
        self.superposed("whatisknown.slq", ["f24()"], "whatisknownstates")
        for k in (20, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39):
            with self.subTest(ghosts=k):
                ran = subprocess.run([self.tools.slq2d, "--emit-d", f"--run=f{k}()", "whatisknown.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, timeout=600, check=False)
                self.assertEqual("static if ((slqW && slqG" in ran.stdout, k in fail, ran.stderr)

    def test_dead_branches_can_be_skipped(self):
        # `--skip-dead-branches`: no ghosts. What fails in the simulator only in a block that no basis state takes, or
        # after a `return` that all have taken, goes on; what does not fail there gives the same.
        import subprocess
        def run(*arguments):
            return subprocess.run([self.tools.slq2d, "--dflags=-O0", *arguments, "ghosts.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=600, check=False)
        fails, goes = run("--run=fe6()"), run("--skip-dead-branches", "--run=fe6()", "--and-run=fe7()")
        self.assertIn("result of sub is negative", fails.stderr)
        self.assertEqual((goes.returncode, goes.stdout, goes.stderr), (0, "6\n[7,7]\n", ""))
        calls = ["--run=dv1()"] + [f"--and-run=dv{k}()" for k in range(2, 17)]
        with_ghosts, without = run(*calls), run("--skip-dead-branches", *calls)
        self.assertEqual((without.returncode, without.stdout, without.stderr), (0, with_ghosts.stdout, ""))
        self.assertNotIn("static if (slqG", run("--skip-dead-branches", "--emit-d", *calls).stdout)

    def test_random_blocks_that_no_basis_state_takes(self):
        # Programs without gates that tests/random_ghosts.py makes up: both blocks of a quantum condition define and
        # change the same variables, and can fail on what is classical.
        import random_ghosts
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 5):
            with self.subTest(batch=number):
                self.assertEqual(random_ghosts.compare(silq, slq2d, number)[0], [])

    def test_fields_of_words(self):
        # LLVM made wrong code of these on processors with AVX-512: some of the
        # numbers were -1.
        calls = ["fields(12)", "g1()", "part(2,4)", "part(12,4)", "g2(2,7)", "g2(3,3)", "g2(0,16)", "g3()", "g4()", "g5()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["fields.slq"], calls, "fields")
        differential.compare_failures(self, self.tools, PROBES, "fields.slq", [
            ("part(2,5)", "length mismatch for conversion to vector"), ("part(13,4)", "slice upper bound exceeds array length"), ("g2(5,4)", "slice lower bound exceeds slice upper bound")])

    def test_shor_factors(self):
        # The order finding of Silq's own test: a residue in superposition,
        # multiplied under a quantum condition, with rational and real phases.
        # It is taken from the pinned checkout, else from the one of the interpreter.
        import subprocess
        from pathlib import Path
        roots = [differential.REPO / "silq", Path(self.tools.silq).resolve().parent]
        sources = [root / "test" / "shor_semiprime_kitaev.slq" for root in roots]
        source = next((path for path in sources if path.is_file()), None)
        if source is None:
            self.skipTest("no Silq checkout with test/shor_semiprime_kitaev.slq")
        ran = subprocess.run([self.tools.slq2d, "--run", "--repeat=30", source.name], cwd=source.parent, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(ran.returncode, 0, ran.stderr)
        lines = ran.stdout.split()
        self.assertEqual(len(lines), 30)
        self.assertEqual(set(lines) - {"3", "7"}, set())

    def test_order_finding_benchmark(self):
        # bench/order.slq estimates s/r for the order r of the base with 39
        # bits: every estimate of this run is far closer to a multiple of 1/r
        # than the 2^-29 allowed here, and the seed makes the run a fixed one.
        # The same seed must give the same outcomes however the rows are split
        # over threads: the state has 43 blocks of rows at its largest, and
        # the threshold of one row hands every loop to the pool.
        import os
        import subprocess
        from fractions import Fraction
        modulus, base, order = 355207, 28, 177008  # 28 has order 2^4·13·23·37 modulo 593·599
        self.assertEqual(pow(base, order, modulus), 1)
        self.assertTrue(all(pow(base, order // p, modulus) != 1 for p in (2, 13, 23, 37)))
        bench = differential.REPO / "bench" / "order.slq"
        binary = self.work / "order"
        built = subprocess.run([self.tools.slq2d, f"--exe={binary}", f"--run-on=({modulus},{base})", str(bench)],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        def run(threads, **settings):
            ran = subprocess.run([str(binary), "--seed=3", "--repeat=12", f"--threads={threads}"],
                                 env={**os.environ, **settings}, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, timeout=600, check=False)
            self.assertEqual(ran.returncode, 0, ran.stderr)
            return ran.stdout.split()
        results = run(1)
        self.assertEqual(len(results), 12)
        for text in results:
            multiple = Fraction(text) * order
            self.assertLess(abs(multiple - round(multiple)), Fraction(order, 2**29), text)
        self.assertGreater(len(set(results)), 6)
        for threads in (2, 5):
            for sort in ("bucket", "fused"):
                with self.subTest(threads=threads, sort=sort):
                    self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort), results)
        # Rows written past the cache, from a state of 1 MiB on.
        for sort in ("bucket", "fused"):
            with self.subTest(stream=1, sort=sort):
                self.assertEqual(run(2, SLQ_STREAM="1", SLQ_SORT=sort), results)
        # Left to itself, the runtime times pieces alone and side by side and may
        # change how it works halfway; and threads may be tied to CPUs.
        for threads in (2, 5):
            with self.subTest(threads=threads, settings="none", pinned=True):
                for pin in ("1", "2", "3", "4"):
                    self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="1", SLQ_PIN=pin), results)
                self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="2000"), results)
        # A cache so small that the sort deals into fewer buckets than the
        # number of rows asks for: the probabilities are still summed over the
        # same ranges of keys, so nothing may change.
        for sort in ("bucket", "fused"):
            with self.subTest(sort=sort, buckets="fewer"):
                self.assertEqual(run(3, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort, SLQ_STREAM="1", SLQ_CHUNK="4096"), results)
        # The build that bench/order.py times: no bounds checks, no assertions,
        # the instructions of this processor. It must do what the checked one does.
        checked, binary = binary, self.work / "order-yolo"
        built = subprocess.run([self.tools.slq2d, "--yolo", f"--exe={binary}", f"--run-on=({modulus},{base})", str(bench)],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for sort in ("bucket", "fused"):
            with self.subTest(build="yolo", sort=sort):
                self.assertEqual(run(1, SLQ_SORT=sort), results)
                self.assertEqual(run(3, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort, SLQ_STREAM="1"), results)

    def test_rows_that_all_meet_their_partners(self):
        # Order finding twice over one register, with an order of 2^16: after
        # the first estimate the 65,536 rows are an eigenstate, and in every
        # round of the second each row meets its partner, the gate is applied
        # in the sort and no pass follows. The interpreter takes most of a
        # minute for this; that the two estimates agree is checked here, and
        # the same program with orders of 16 and 256 against the interpreter
        # (s41 to s46).
        import os
        import subprocess
        binary = self.work / "twice"
        built = subprocess.run([self.tools.slq2d, f"--exe={binary}", "--run=twice(65537,3)", str(PROBES / "quantum.slq")],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for threads in ("1", "2", "5"):
            for settings in ({}, {"SLQ_SORT": "fused"}, {"SLQ_STREAM": "1", "SLQ_CHUNK": "4096"}):
                with self.subTest(threads=threads, **settings):
                    ran = subprocess.run([str(binary)], env={**os.environ, "SLQ_THREADS": threads, "SLQ_PARALLEL_ROWS": "1",
                                                             "SLQ_PROFILE": "1", **settings},
                                         text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
                    self.assertEqual((ran.returncode, ran.stdout), (0, "1\n"), ran.stderr)
                    self.assertRegex(ran.stderr, r"measured gates were applied in the sort of the second run: \d\d with no pass after it")
        # A modulus of 27 bits with an order of 4,096: few rows with long
        # keys, so that a bucket leaves 24 bits to sort by, which is three
        # passes over its rows and not two.
        modulus, base = 134176769, 51394918
        self.assertEqual(pow(base, 4096, modulus), 1)
        self.assertNotEqual(pow(base, 2048, modulus), 1)
        binary = self.work / "twice-long"
        built = subprocess.run([self.tools.slq2d, f"--exe={binary}", f"--run=twice({modulus},{base})", str(PROBES / "quantum.slq")],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for threads in ("1", "3"):
            for settings in ({}, {"SLQ_SORT": "fused"}):
                with self.subTest(threads=threads, keys="long", **settings):
                    ran = subprocess.run([str(binary)], env={**os.environ, "SLQ_THREADS": threads, "SLQ_PARALLEL_ROWS": "1",
                                                             "SLQ_BUCKET_ROWS": "2", "SLQ_PROFILE": "1", **settings},
                                         text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
                    self.assertEqual((ran.returncode, ran.stdout), (0, "1\n"), ran.stderr)
                    self.assertRegex(ran.stderr, r"measured gates were applied in the sort of the second run: \d\d with no pass after it")

    def test_complex_numbers_match_the_interpreter(self):
        calls = [f"k{number}()" for number in range(1, 7)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["complex.slq"], calls, "complex")

    def test_function_values_match_the_interpreter(self):
        calls = ["f1()", "f2()", "f3()", "f4()", "f5()", "pick(1)", "pick(0)", "f7()", "f8()", "f9()",
                 "g1()", "g2()", "g3()", "g4()", "g5()", "g6()", "g7()", "q1()", "q2()", "q3()", "q5()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["functions.slq"], calls, "functions")

    def test_reversed_calls_match_the_interpreter(self):
        # Functions run backwards (`f(x) := y`, `reverse(f)`, the end of a
        # `with` block), what is forgotten as a value, types that are given to a
        # function and mention values of the caller, classical vectors that get
        # a quantum component, and tuples printed by lengths that are computed.
        calls = ["r1()", "r2()", "r3()", "r5()", "r6()", "r7()", "r8()"] + [f"u{number}()" for number in range(1, 6)] + ["v1()", "v2()", "e5(0:!𝔹)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["reverse.slq"], calls, "reverse")
        # (Integers of a width that is computed, which a function that works on
        # a superposition cannot hold yet: in a program without gates.)
        calls = ["r4()", "r9()", "r10()", "r11()"] + [f"t{number}()" for number in range(1, 5)] + ["p1()", "lengths()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["reverse.slq"], calls, "reverse-classical")

    def test_functions_turned_around_in_loops(self):
        # The simulator has a function turned around when the program gets
        # there, and that can give a variable that the function holds another
        # name: `w'`, which it does not find in the next round of the loop.
        # Here the variable stays what it is.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["reverse.slq"], ["k1(1,false)", "k2(1,false)", "k2(0,false)"], "rounds")
        ran = differential.run_binary(differential.build_expressions(
            self.tools, self.work, PROBES, ["reverse.slq"], ["k1(1,true)", "k2(1,true)", "k2(0,true)"], "more-rounds"))
        self.assertEqual((ran.returncode, ran.stdout), (0, (
            " √1.0000000 · |1⟩\n"
            " √0.5000000 · |[0,0]⟩\n+√0.5000000 · |[1,1]⟩\n"
            " √0.5000000 · |[0,0]⟩\n+√0.5000000 · |[1,1]⟩\n")))

    def test_what_cannot_be_undone_fails_like_the_interpreter(self):
        # A value that is not what it is forgotten as: the same output before
        # the error and the same first line of the error, when the program gets
        # there and not before. (The exit status is 0 on both sides: the
        # simulator does not report what became of an expression that it was
        # given to run.) A function with early returns, which the frontend
        # reverses since Silq's master e049194d, runs backwards.
        import subprocess
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["reverse.slq"], ["e6()", "e7(1:!𝔹)", "e7(0:!𝔹)"], "early")
        expected_errors = {
            "e1()": "bad forget", "e2()": "bad forget", "e3()": "inconsistent array lengths for forget",
        }
        for call, message in expected_errors.items():
            with self.subTest(call=call):
                runs = [subprocess.run([tool, f"--run={call}", "reverse.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, timeout=300, check=False) for tool in (self.tools.silq, self.tools.slq2d)]
                reference, ours = runs
                self.assertIn(message, ours.stderr)
                self.assertEqual((ours.returncode, ours.stdout), (reference.returncode, reference.stdout))
                self.assertEqual(ours.stderr.splitlines()[0], reference.stderr.splitlines()[0])

    def test_gqsp(self):
        # Silq's own tests of generalized quantum signal processing: complex
        # polynomials through FFTs, functions that take and return functions,
        # and a qubit at the end. They print complex numbers in full, so every
        # operation has to round as the interpreter's does.
        import subprocess
        tests = Path(self.tools.silq).resolve().parent / "test"
        for name in ("gqsp.slq", "gqsp_fast.slq"):
            if not (tests / name).exists():
                self.skipTest("no Silq test directory beside the interpreter")
            with self.subTest(program=name):
                expected = subprocess.run([self.tools.silq, "--run", name], cwd=tests, text=True, stdout=subprocess.PIPE,
                                          stderr=subprocess.PIPE, timeout=600, check=False)
                self.assertEqual(expected.returncode, 0, expected.stderr)
                ran = subprocess.run([self.tools.slq2d, "--run", name], cwd=tests, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, timeout=600, check=False)
                self.assertEqual((ran.returncode, ran.stdout), (0, expected.stdout), ran.stderr)

    def test_superpositions_match_the_interpreter(self):
        calls = [f"s{number}()" for number in range(1, 49)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["quantum.slq"], calls, "quantum")

    def test_blocks_of_quantum_conditions_match_the_interpreter(self):
        # Blocks that do more than change variables in place run on the basis
        # states of their condition alone, as a state of their own: a variable
        # ends in one block while the other applies gates, the result of a call
        # replaces a variable where the condition holds, loops, conditions that
        # hold nowhere around what would fail there, variables that the blocks
        # make in different orders, values with gates in them.
        # (a4 gives back a tuple with an integer from a function that applies
        # gates, which is not supported yet.)
        calls = [f"a{number}()" for number in range(1, 14) if number != 4]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["apart.slq"], calls, "apart")
        # A classical assertion fails although no basis state gets there.
        import subprocess
        runs = [subprocess.run([tool, "--run=f1()", "apart.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=300, check=False) for tool in (self.tools.silq, self.tools.slq2d)]
        reference, ours = runs
        self.assertIn("assertion failure", ours.stderr)
        self.assertEqual((ours.returncode, ours.stdout), (reference.returncode, reference.stdout))
        self.assertEqual(ours.stderr.splitlines()[:3], reference.stderr.splitlines()[:3])

    def test_integers_of_computed_width_in_superposition(self):
        # `int[n]` and `uint[n]` for an `n` that only the running program
        # knows, in functions that apply gates: a column each, read with their
        # sign. (Wider than 62 bits: see `test_large_integers_in_a_superposition`.)
        # (`t1`–`t3`, `t7` and `t8` lost the bits that no gate was applied to.)
        calls = ["w9()", "w2(4)", "w1(1:uint[3],6:uint[3])", "w7(5)", "w8(64)", "w8(70)", "w8(1)"] + [f"t{i}(5)" for i in range(1, 6)] \
            + ["t6()", "t7()", "t8()", "t9(8)", "t10()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["widths.slq"], calls, "widths")

    def test_quantum_arrays_and_tuples_match_the_interpreter(self):
        # Variables of more than one column in functions that apply gates,
        # and what is classical about them (see the probe file).
        calls = ["t1(3)"] + [f"t{i}()" for i in range(2, 19)] + ["t19(4)"] + [f"t{i}()" for i in range(20, 28)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["trees.slq"], calls, "trees")

    def test_values_share_no_storage(self):
        # Where Silq duplicates a value the copies share nothing: slq2d
        # copied an array, but not a tuple with an array inside, nor what a
        # function captured; and each row of a statement in a function with
        # gates used up the same classical array (see the probe file).
        calls = [f"a{i}()" for i in range(1, 25)] + [f"k{i}()" for i in range(1, 7)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["storage.slq"], calls, "storage")

    def test_union_types_are_opened(self):
        # The witness of a union is known where the frontend makes a value
        # one of the union and opens it in one definition, or it is what the
        # lengths of the value say.
        calls = ["u1()", "u2()", "u3()", "u4()", "u5(2)", "u6()", "u7()", "u8()", "u9(2)", "u10()", "u11()", "u12(2)", "u13(3)", "u14(3,8)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["unions.slq"], calls, "unions")

    def superposed(self, source, calls, tag):
        # As it is; with the checks of the runtime, and gates that wait in small states, too, and rows narrowed
        # wherever columns have gone; as after many operations, when nothing is done to the last digit any more; and with every
        # loop on several threads and every sort through buckets.
        for settings in ({}, {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "2", "SLQ_NARROW_WORDS": "0", "SLQ_REUSE": "1"}, {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "0"},
                         {"SLQ_CHECK": "1", "SLQ_EXACT": "0"},
                         {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "4", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}):
            with self.subTest(settings=settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, [source], calls, tag, settings)

    def test_what_changed_programs_found(self):
        # Small functions, each of which was wrong once in a program that `random_changes.py` made of another probe, and
        # more like it. The second line of a file says how many of its functions fail: these fail in the same way.
        files = sorted((PROBES / "changed").glob("*.slq"))
        self.assertGreater(len(files), 45)
        for path in files:
            name, text = f"changed/{path.name}", path.read_text(encoding="utf-8")
            calls = [f"{f}()" for f in re.findall(r"(?m)^def (f\d+)\(\)", text)]
            failing = []
            for call in calls:
                said = re.search(r"(?m)error: (.*)$", differential.interpret_expression(self.tools, PROBES, [name], call))
                if said:
                    failing.append((call, said[1]))
            with self.subTest(file=path.name):
                self.assertEqual(len(failing), int(re.search(r"(?m)^// \((\d+) of these fail\.\)$", text)[1]))
                differential.compare_failures(self, self.tools, PROBES, name, failing)
                fails = {call for call, _ in failing}
                works = [call for call in calls if call not in fails]
                if works:
                    differential.compare_expressions(self, self.tools, self.work, PROBES, [name], works, f"changed-{path.stem}")
                    if "H(" in text:
                        self.superposed(name, works, f"changed-{path.stem}")

    def test_results_that_stay_classical(self):
        # What a function that measures gives has a quantum type, but is printed as a value if it is made of what was
        # given and classical: the simulator's values are quantum only where something made them so.
        source = (PROBES / "staysclassical.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-ehkl]\d+)\(\)", source)]
        self.assertGreater(len(calls), 120)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["staysclassical.slq"], calls, "staysclassical")
        calls = [f"{name}{k}()" for name in "wvut" for k in range(1, 10)] + [f"r{k}()" for k in range(1, 5)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["undone.slq"], calls, "undone")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-d]\d)\(\)", (PROBES / "lengthsapart.slq").read_text(encoding="utf-8"))]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["lengthsapart.slq"], calls, "lengthsapart")
        # (Where that depends on which way a run takes, it is printed as a state.)
        value = differential.interpret_expression(self.tools, PROBES, ["staysclassical.slq"], "u1()")
        self.assertEqual(value, "(1,0)\n")
        ran = subprocess.run([self.tools.slq2d, "--run=u1()", "staysclassical.slq"], cwd=PROBES, text=True, capture_output=True, timeout=300)
        self.assertEqual((ran.returncode, ran.stdout), (0, " √1.0000000 · |(1,0)⟩\n"))

    def test_gates_on_components(self):
        # The gate acts on the component where it is, and rows meet without having been dealt out for it.
        fails = [10, 11, 12]
        self.superposed("gates.slq", [f"b{k}()" for k in range(1, 28) if k not in (25, *fails)], "gates")
        differential.compare_failures(self, self.tools, PROBES, "gates.slq", [(f"b{k}()", "index out of bounds") for k in fails])

    def test_phases_where_a_register_is_a_value(self):
        # `if x=v { phase(φ); }` and `if x≠v { … }`: row by row in a small state, a gate under conditions that can wait
        # in a large one; a function that only compares its argument with a number is seen through.
        self.superposed("pointphase.slq", [f"p{k}()" for k in range(1, 10)], "pointphase")

    def test_reflections_as_one(self):
        # Grover's diffusion and the like, H on the bits of a register, a phase where it is one value, and H again,
        # is one reflection in a large state where gates wait, with the phase of an oracle just before it in it;
        # also where a bit counts less than the register in the rows (`r6`), where there are more rounds than gates
        # can wait (`r11` to `r13`), in a state of which only the amplitudes go from pass to pass (`r13` to `r15`),
        # and one after the other, where one makes the sums of the next (`r15`: of reflections that are not alike),
        # and many groups, each with the rows of an oracle's phase (`r16`); where rounds that are alike are more
        # than can wait at once, the last of them wait on as what they add up to, and what follows has them done
        # first (`r17` to `r20`).
        # (`r9`, which is not large, is gates.)
        self.superposed("reflect.slq", [f"r{k}()" for k in range(1, 21)], "reflect")
        # (On a few bits, too, where that is done as gates otherwise.)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["reflect.slq"], [f"r{k}()" for k in range(1, 21)], "reflect",
                                         {"SLQ_REFLECT_BITS": "2", "SLQ_FULL_ROWS": "2", "SLQ_CHECK": "1"})

    def test_full_states_whose_bits_look_like_a_sign(self):
        # `f1` and `f5` were wrong where gates wait: the rows of the state differed in bits 2 and up, as if those
        # were the sign of a number, and the first row had a 1 in bit 2, so that the conditions on that bit were
        # said of the other rows. (The random circuits of 17 qubits found it, batch 873.)
        # `f6` and `f7`, conditions on all bits of a number that has fewer values than its width, were wrong as well.
        # So were `f8` to `f10`: that a number is 0, -1 or 1 in the rows was taken for 0 or -1.
        self.superposed("fullbits.slq", [f"f{k}()" for k in range(1, 11)], "fullbits")

    def test_parts_of_a_full_state(self):
        # A block that runs on a part of the state by itself: that has other rows, and has to be looked at anew.
        self.superposed("split.slq", [f"s{k}()" for k in range(1, 11)], "split")

    def test_functions_on_the_whole_state(self):
        # One variable as two arguments, a qubit that goes on after it was measured, functions that hold what they looked at,
        # calls on the left that give something classical, residues, types that print or fail.
        from unittest import mock
        calls = [f"{of}{k}()" for of, last in (("a", 6), ("m", 11), ("h", 7), ("u", 1), ("b", 5), ("r", 4), ("t", 5)) for k in range(1, last + 1)]
        differs = "cannot convert quantum value to classical value when reversing a function call: the value differs between basis states"
        fails = [(f"c{k}()", differs) for k in range(1, 6)] + [("c6()", "bad forget"), ("f1()", "assertion failure"), ("f2()", "assertion failure")]
        # (And with every function on the whole state, also one that no gate is in.)
        for states in ({}, {"SLQ2D_STATES": "1"}):
            with mock.patch.dict(os.environ, states):
                self.superposed("whole.slq", calls, "whole" + "".join(states.values()))
                differential.compare_failures(self, self.tools, PROBES, "whole.slq", fails)

    def test_widths_and_lengths_that_are_known(self):
        # A function has an instance for the widths that it is called with, or one for all of them.
        from unittest import mock
        calls = [f"k{k}()" for k in range(1, 22) if k not in (7, 8, 14)]
        self.superposed("known.slq", calls, "known")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            self.superposed("known.slq", calls, "unknown")
            self.superposed("gates.slq", [f"b{k}()" for k in range(1, 28) if k not in (10, 11, 12, 25)], "gatesunknown")

    def test_widths_that_a_function_computes_from_numbers_that_are_known(self):
        # From a definition of its own, and from the ceiling or the floor of the logarithm of a number that is known
        # (`m := ceil(log2(n)) coerce !ℕ; x := 0:uint[2·m]`): the integers are words. Also residues that a condition on
        # a bit multiplies by one that is the same in every row.
        from unittest import mock
        calls = ["c1()", "c2(1)", "c2(2)", "c2(9)", "c2(255)", "c3(1)", "c3(8)", "c3(1000)", "c4(15,7)", "c4(35,3)", "c5()",
                 "c6(5)", "c6(16)", "c7(3)", "c7(100)", "c8()", "c9(15,7)", "c9(2^70+1,3)"]
        self.superposed("computed.slq", calls, "computed")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            differential.compare_expressions(self, self.tools, self.work, PROBES, ["computed.slq"], calls, "computedunknown")

    def test_what_functions_give_for_numbers_that_are_known(self):
        # Computed when the program is translated, and, for the same numbers, when it runs.
        from unittest import mock
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["calcs.slq"], ["m1()", "m2()"], "calcs")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            differential.compare_expressions(self, self.tools, self.work, PROBES, ["calcs.slq"], ["m1()", "m2()"], "calcsatruntime")

    def test_widths_that_are_computed_on_the_way(self):
        # By way of quotients and real numbers, from one variable to the next, from the parameters in brackets, in functions that
        # run backwards, and in functions that these are handed on to: the code has only words for such integers.
        from unittest import mock
        known = [f"a1({n})" for n in (9, 10)] + ["a2(17)", "a3(4)", "a3(5)", "a3(8)", "a4(4)", "a4(1)", "a5(5)", "a6(4)", "a6(5)", "a7(10)", "a8(4)", "b1(9)", "b2(16)", "b2(20)",
                 "b3(6)", "b4(5)", "b5(6)", "b6(5)", "b6(6)", "b7(3)", "b8(4)", *(f"h{k}(4)" for k in range(1, 5)), "h5(2)", "h6(1)", *(f"r{k}()" for k in range(1, 9)), "r9(2)"]
        others = ["b9(5)", "h7(4)", "h8(3)", "h9(2)", "h10(3)"]
        self.superposed("computedwidths.slq", known + others, "computedwidths")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            self.superposed("computedwidths.slq", known + others, "computedwidthsunknown")
        for call in known + ["h9(2)"]:
            with self.subTest(call=call):
                emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={call}", "computedwidths.slq"], cwd=PROBES, text=True, capture_output=True, check=True).stdout
                wide = re.search(r"slqWide|slqWrapZ|slqZToBits|\[\] rv_|QU |QS ", emitted[emitted.index("slq__x60_main() {"):])
                self.assertEqual(wide is not None, call == "h9(2)")

    def test_powers_of_a_residue_per_row(self):
        # `a^t` for a classical residue and a quantum exponent: digits of 4 bits in a state of 16 rows, of 8 in
        # one of 1,024 rows or more; a signed exponent, which can be below 0, as any other power.
        self.superposed("powers.slq", [f"p{k}()" for k in range(1, 7)], "powers")

    def test_registers_of_fresh_qubits_as_numbers(self):
        # `[H(0) for i in 0..n] as uint[n]` is a word whose bits go through H (`r1` to `r7`, `r11`, `r12`, `r14`,
        # `r15`); the others are made as the comprehension and the conversion make them.
        calls = ["r1()", "r2(3)", "r2(5)"] + [f"r{k}()" for k in range(3, 16)]
        self.superposed("registers.slq", calls, "registers")

    def test_rows_narrowed_where_columns_have_gone(self):
        # A register of qubits that becomes a number leaves rows of which most words hold nothing: they are
        # copied into narrower ones, with SLQ_NARROW_WORDS=0 in states of any size and as far as they go.
        # `n5` makes and drops columns round by round, `n6` under a quantum condition, `n7` dumps the state after.
        calls = [f"n{k}()" for k in range(1, 10) if k != 7]
        for settings in ({}, {"SLQ_NARROW_WORDS": "0", "SLQ_CHECK": "1"}, {"SLQ_NARROW_WORDS": "0", "SLQ_CHECK": "1", "SLQ_FULL_ROWS": "0"}):
            with self.subTest(settings=settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["narrow.slq"], calls, "narrow", settings)
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["narrow.slq"], ["n7()"], "narrowdump", {"SLQ_NARROW_WORDS": "0", "SLQ_CHECK": "1"})

    def test_classical_values_of_rounds_computed_before_the_rows(self):
        # What is classical in a statement of such a loop and is not a few operations on words (`y += 2^i`, `y ·=
        # c^(2^i)` for a residue) is computed for each round into a table before the rows go through them: it fails
        # as in the simulator, where it would.
        calls = [f"r{k}()" for k in (*range(1, 9), 12, 13, 14, 16)]
        self.superposed("perround.slq", calls, "perround")
        differential.compare_failures(self, self.tools, PROBES, "perround.slq", [("r9()", "assertion failure"), ("r10()", "division by zero"), ("r15()", "`5` is not a unit modulo `15`"), ("r17()", "division by zero")])

    def test_loops_whose_rounds_are_statements_per_row(self):
        # They go over a stretch of rows, all rounds of the loop, and then over the next one.
        fails = {"r8b": "index out of bounds", "r14": "division by zero"}
        calls = [f"r{k}()" for k in (1, 2, 3, 4, 5, 6, 7, *range(9, 14), 15, *range(16, 27), *range(28, 41))]
        self.superposed("rounds.slq", calls, "rounds")
        differential.compare_failures(self, self.tools, PROBES, "rounds.slq", [(f"{k}()", said) for k, said in fails.items()])

    def test_statements_per_row_one_after_the_other(self):
        # They go over a stretch of rows, all of them, and then over the next one, as the rounds of a loop do.
        from unittest import mock
        calls = [f"t{k}()" for k in range(1, 18) if k != 10]
        self.superposed("together.slq", calls, "together")
        with mock.patch.dict(os.environ, {"SLQ2D_STATES": "1"}):
            self.superposed("together.slq", calls, "togetherstates")

    def test_variables_that_no_row_holds(self):
        # Made, used and taken back by statements that go over the rows together: they are in no column, and what they are
        # taken back with is not computed again where it is known to be what they were made as.
        self.superposed("passing.slq", [f"p{k}()" for k in range(1, 17)], "passing")
        differential.compare_failures(self, self.tools, PROBES, "passing.slq", [(f"e{k}()", "bad forget") for k in (1, 2, 3)])

    def test_what_with_does_and_takes_back(self):
        # Its variables are in no column, and those that it changes for its block are not written, if they are what they were
        # after it; else they are.
        self.superposed("passing.slq", [f"w{k}()" for k in range(1, 8)], "with")
        differential.compare_failures(self, self.tools, PROBES, "passing.slq", [("e6()", "bad forget"), ("e7()", "bad forget")])

    def test_blocks_under_a_quantum_condition_that_go_over_the_rows_with_the_rest(self):
        # Statements per row, phases and variables of the block's own: the state is not taken apart for them.
        self.superposed("passing.slq", [f"q{k}()" for k in range(1, 5)], "blocks")
        differential.compare_failures(self, self.tools, PROBES, "passing.slq", [("e4()", "division by zero"), ("e5()", "bad forget")])

    def test_what_is_classical_under_a_quantum_condition(self):
        # It is computed once, whether or not a basis state takes the block: it fails there, and prints once.
        calls = [f"q{k}()" for k in (3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19)]
        self.superposed("underquantum.slq", calls, "underquantum")
        differential.compare_failures(self, self.tools, PROBES, "underquantum.slq", [("q1()", "division by zero"), ("q2()", "division by zero"), ("q5()", "division by zero"),
                                      ("q12()", "index out of bounds")])

    def test_functions_are_compared_as_values(self):
        # What forgets a function compares it by what it holds, value after value, and says what each of the two holds where that
        # shows; functions that hold nothing are the same unless they are different gates. Also in arrays, and where either is
        # one of several.
        good = [f"t{k}()" for k in (1, 2, 6, 7, 8, 11, 12, 13, 14, 15)] + ["t16(0)", "t16(1)", "t17(0)", "t17(1)"]
        good += [f"f{k}()" for k in (1, 3, 9, 12, 13, 15, 19, 20)] + ["i1()", "i2()", "i3()", "i4()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["samefunctions.slq"], good, "samefunctions")
        holds = "bad forget: the function captures {}, but the value captures {}".format
        differential.compare_failures(self, self.tools, PROBES, "samefunctions.slq", [
            ("t3()", holds("`k`", "nothing")), ("t4()", holds("nothing", "`k`")), ("t5()", holds("`k`", "`k,m`")), ("t9()", holds("`k`", "`m`")), ("t10()", "bad forget"),
            ("f2()", holds("`q,r`", "`r,q`")), ("f4()", holds("`q,n`", "`q`")), ("f5()", holds("`q,n`", "`q,m`")), ("f6()", holds("`q,n`", "`q,m`")), ("f7()", holds("`n`", "`m`")),
            ("i5()", holds("`q,n`", "`q,m`")), ("i6()", holds("`q,xs`", "`q,ys`")), ("i7()", holds("`q,xs`", "`q,ys`")), ("i8()", holds("`q,n`", "`q,m`")),
            ("f8()", holds("`q,xs`", "`q,ys`")), ("f10()", holds("`q,ys`", "`q,xs`")),
            ("f11()", holds("`h,q`", "`k,q`")), ("f14()", "bad forget"), ("f16()", holds("`q`", "`r`")), ("f17()", holds("`q`", "`r`")),
            ("f18()", holds("`q`", "`r`")), ("f21()", "bad forget"), ("f22()", holds("`h`", "nothing")), ("f23()", holds("`g`", "`q`"))])

    def test_functions_are_ordered_by_what_they_hold(self):
        for k in range(1, 4):
            with self.subTest(k=k):
                self.assertEqual(*[subprocess.run([tool, f"--run=h{k}()", "samefunctions.slq"], cwd=PROBES, text=True, capture_output=True,
                                                  timeout=300, check=True).stdout for tool in (self.tools.slq2d, self.tools.silq)])

    def test_arithmetic_fails_where_it_is_needed(self):
        differential.compare_failures(self, self.tools, PROBES, "putoff.slq", [
            *((f"d{k}()", "division by zero") for k in range(1, 37)), *((f"s{k}()", "result of sub is negative") for k in range(1, 5)),
            ("s5()", "division by zero"), ("c1(0)", "division by zero")])

    def test_arithmetic_on_what_is_classical_though_its_type_is_quantum(self):
        # It is done at once, so that it fails where it is written: what a parameter was given says so, and not its type.
        byte, bits = "3:!int[8]", "3:!uint[8]"
        two = "[3:!int[8],4:!int[8]]"
        differential.compare_failures(self, self.tools, PROBES, "atonce.slq", [
            *((f"a{k}({byte})", "division by zero") for k in (1, 2, 3, 4, 5)), *((f"a{k}({two})", "division by zero") for k in (6, 7, 8)),
            ("a9((3:!int[8],0:!𝔹))", "division by zero"),
            *((f"b1({x})", "division by zero") for x in (f"{byte},0:!int[8]", "3:int[8],0:!int[8]", f"{byte},0:int[8]")),
            (f"b2({byte},0)", "division by zero"), *((f"b{k}({byte})", "division by zero") for k in range(3, 10)),
            *((f"c{k}({byte})", "division by zero") for k in (2, 3, 4, 9)), *((f"c{k}({bits})", "result of sub is negative") for k in (5, 6, 7, 8)),
            *((f"d{k}({byte})", "division by zero") for k in (1, 2, 3, 6, 7)), ("d4(1:!𝔹)", "division by zero"),
            *((f"d5({x},0:!int[8])", "division by zero") for x in (byte, "3:int[8]")), (f"t0({two})", "division by zero"),
            *((f"m{k}()", "division by zero") for k in range(1, 31) if k != 22)])

    def test_what_follows_a_return_in_order(self):
        # What follows a condition with a `return` in one of its blocks comes after both, in what is printed and in what fails,
        # and the block that returns has what was there before the condition.
        self.superposed("returnorder.slq", [f"m{k}()" for k in range(1, 15)] + [f"h{k}()" for k in range(1, 10)], "returnorder")
        differential.compare_failures(self, self.tools, PROBES, "returnorder.slq", [(f"n{k}()", "result of sub is negative") for k in range(1, 7)])

    def test_random_functions_that_return_under_quantum_conditions(self):
        import random_returns
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in (1, 2, 3):
            with self.subTest(batch=number):
                self.assertEqual(random_returns.compare(silq, slq2d, number)[0], [])

    def test_first_of_several_failures(self):
        index, sub, zero = "index out of bounds", "result of sub is negative", "division by zero"
        def states(name, *said):
            return [(call, told) for call, told in zip((f"r({name},0)", f"r({name},1)", f"u({name})", f"v({name})"), said) if told]
        differential.compare_failures(self, self.tools, PROBES, "firstfailure.slq", [
            *((f"m{k}()", index) for k in range(1, 9)),
            *states("f1", zero, zero, zero, zero), *states("f2", index, index, index, index), *states("f3", None, index, sub, None),
            *states("f4", sub, sub, sub, sub), *states("f5", sub, sub, sub, sub), *states("f6", None, index, index, index),
            *states("f7", None, index, sub, None)])

    def test_first_failure_is_one_of_an_earlier_round(self):
        index, sub, zero = "index out of bounds", "result of sub is negative", "division by zero"
        differential.compare_failures(self, self.tools, PROBES, "earlierround.slq", [
            ("w(f,0,4,0)", sub), ("w(f,2,4,1)", index), ("w(g,4,0,0)", sub), ("w(rec,1,2,2)", index), ("w(rec,1,0,1)", zero),
            *((f"u({name},{a},{b})", said) for name, a, b, said in (
                ("h", 0, 4, index), ("h", 0, 2, zero), ("down", 0, 4, index), ("back", 0, 4, index), ("nested", 0, 4, zero), ("nested", 1, 2, index),
                ("calls", 0, 4, index), ("calls", 0, 2, zero), ("whiles", 0, 2, zero), ("repeats", 1, 1, zero), ("list", 0, 2, zero), ("over", 0, 4, index))),
            ("stated(0,4)", index), ("stated(0,2)", zero)])

    def test_dumps_of_what_is_classical(self):
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["heldindumps.slq"],
                                   [f"h{k}()" for k in range(1, 18)] + [f"k{k}()" for k in range(1, 10)] + [f"l{k}()" for k in range(1, 11)]
                                   + [f"m{k}()" for k in range(1, 5)], "heldindumps")

    def test_random_programs_that_print_their_states(self):
        import random_changes
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run([sys.executable, str(PROBES.parent / "probe_programs.py"), folder], check=True, stdout=subprocess.PIPE)
            self.assertEqual(random_changes.campaign(silq, slq2d, folder, range(1, 26), dumps=True)[1], [])

    def test_dumps_where_no_basis_state_gets(self):
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["deepdumps.slq"], [f"d{k}()" for k in range(1, 17)], "deepdumps")

    def test_functions_that_give_functions_run_backwards(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["takenapart.slq"], [f"t{k}()" for k in (1, 2, 3, 4, 5, 7, 9, 10)], "takenapart")
        differential.compare_failures(self, self.tools, PROBES, "takenapart.slq", [
            (call, "the function is not a result of the reversed function") for call in ("t6()", "t8()", "e1()", "e2()", "e3()")])

    def test_closures_keep_their_arrays(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["keptarrays.slq"], [f"a{k}()" for k in range(1, 11)] + ["b1()", "b2()", "b3()"], "keptarrays")

    def test_numbers_in_what_a_function_gives(self):
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-e]\d)\(\)", (PROBES / "returnedkinds.slq").read_text(encoding="utf-8"))]
        self.assertGreater(len(calls), 35)
        for small in ({}, {"SLQ2D_LONG_TUPLE": "2"}):
            with self.subTest(small=small), mock.patch.dict(os.environ, small):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["returnedkinds.slq"], calls, "returnedkinds" + "small" * len(small))

    def test_components_that_were_made_with_another_type(self):
        text = (PROBES / "componentkinds.slq").read_text(encoding="utf-8")
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["componentkinds.slq"], [f"{name}()" for name in re.findall(r"(?m)^def ([a-c]\d)\(\)", text)], "componentkinds")

    def test_types_say_the_witnesses_of_components(self):
        text = (PROBES / "componentunions.slq").read_text(encoding="utf-8")
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["componentunions.slq"], [f"{name}()" for name in re.findall(r"(?m)^def ([a-e]\d)\(\)", text)], "componentunions")

    def test_bits_that_an_integer_does_not_have(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["integerbits.slq"], [f"a{k}()" for k in range(1, 47)], "integerbits")
        differential.compare_failures(self, self.tools, PROBES, "integerbits.slq", [(f"b{k}()", "index out of bounds") for k in range(1, 13)])

    def test_values_of_lifted_functions_in_superpositions(self):
        good = [1, 2, 3, 5, 7, 9, 10, 12, 14, 17, 19]
        self.superposed("byvalue.slq", [f"g{k}()" for k in good], "byvalue")
        differential.compare_failures(self, self.tools, PROBES, "byvalue.slq", [
            (f"g{k}()", "division by zero") for k in (4, 6, 8, 15, 16, 18)] + [("g11()", "index out of bounds"), ("g13()", "assertion failure")])

    def test_random_functions_that_change_what_they_captured(self):
        import random_captures
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in (1, 2):
            with self.subTest(batch=number):
                self.assertEqual(random_captures.compare(silq, slq2d, number)[0], [])

    def test_functions_that_change_what_they_captured(self):
        # A function that calls itself after it has changed a variable that it captured hands the changed one on: a number, an
        # array, a register, a function; the variable starts with a type that has all of these values.
        calls = [f"r{k}()" for k in range(1, 20)]
        self.superposed("handedon.slq", calls, "handedon")
        self.assertEqual(*[differential.renumbered(subprocess.run([tool, "--run=r20()", "handedon.slq"], cwd=PROBES, text=True, capture_output=True,
                                                                  timeout=300, check=True).stdout) for tool in (self.tools.slq2d, self.tools.silq)])

    def test_a_qubit_whose_two_runs_are_one(self):
        # A fresh qubit after a gate: X on it under conditions, as an oracle has it for an ancilla in |−⟩, and
        # gates on it change factors, not rows, in a large state; a small one is computed row by row.
        self.superposed("ghost.slq", [f"g{k}()" for k in range(1, 10)], "ghost")

    def test_unions_whose_witnesses_are_in_two_places(self):
        # `⋃[n:!ℕ,m:!ℕ]. !𝔹^n×!int[m+2]`: `n` is how long the vector is, `m` is kept beside the value.
        calls = [f"u{k}()" for k in range(1, 10)] + [f"v{k}()" for k in (1, 2, 3, 4, 6, 7, 8, 9)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["witnesses.slq"], calls, "witnesses")

    def test_witnesses_for_the_types_that_a_program_has(self):
        # The same number is given for a parameter each time, and slq2d has it in the types; the frontend looks at what is written.
        calls = ["w1(1,2,3,4,5)", "w2(1,2,3,4,5)", "w10(1,2,3,4,5)", "w11(2,3)", "w12(2,3)"] + [f"w{k}(2,3,4)" for k in range(3, 10)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["aswritten.slq"], calls, "aswritten")
        import random_unions
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number, small in ((40069, None), (40102, None), (40121, None), (40138, None), (40270, None), (51000, "2"), (51001, "2")):
            with self.subTest(batch=number), mock.patch.dict(os.environ, {"SLQ2D_LONG_TUPLE": small, "SLQ2D_WORD_BITS": "1"} if small else {}):
                self.assertEqual(random_unions.compare(silq, slq2d, number)[0], [])

    def test_values_in_patterns(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["patterns.slq"], ["p6()", "p7()", "p8()", "l1()", "n4(2)", "n5(1)", "v10()", "v11()"], "patterns")
        differential.compare_failures(self, self.tools, PROBES, "patterns.slq", [(f"p{k}()", "bad forget") for k in range(1, 6)] + [
            ("n1()", "bad forget"), ("n2()", "bad forget"), ("n3(2)", "bad forget"), ("n4(3)", "inconsistent array lengths for forget"), ("n5(2)", "bad forget"),
            ("r1()", "argument of `ℤstar` cannot be `0`"), ("r2()", "cannot convert to ℤmod[0]"),
            ("r3()", "`2` is not a canonical representative modulo `0`"), ("r4()", "argument of `ℤstar` cannot be `0`"),
            ("r5()", "`0` is not a canonical representative modulo `0`")] + [
            (f"v{k}()", "bad forget" if k in (3, 5, 8) else "inconsistent array lengths for forget") for k in (*range(1, 10), 12)])

    def test_lengths_of_vectors_inside_of_what_is_converted(self):
        # Both ways: also in the mode in which long tuples and vectors of bits are arrays.
        good, negative = ["c2()", "c9()", "d6()", "e1()", "e2()", "e4()", "e9()", "f2()", "f4()"], ["d1()", "d4()", "f5()"]
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-f]\d)\(\)", (PROBES / "lengthsinside.slq").read_text(encoding="utf-8"))]
        failures = [(call, "length mismatch for conversion to vector") for call in calls if call not in good + negative]
        self.assertGreater(len(failures), 30)
        for small in ({}, {"SLQ2D_LONG_TUPLE": "2", "SLQ2D_WORD_BITS": "1"}):
            with self.subTest(**small), mock.patch.dict(os.environ, small):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["lengthsinside.slq"], good, f"lengthsinside{len(small)}")
                differential.compare_failures(self, self.tools, PROBES, "lengthsinside.slq", failures + [
                    (call, "negative value not representable as a natural number") for call in negative])

    def test_constants_that_are_tables(self):
        # Those with components that have components are tables of the program as well, and so are those of fractions and exact real numbers.
        text = (PROBES / "constanttables.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-e]\d)\(\)", text) if name not in ("c3", "c4")]
        for small in ({}, {"SLQ2D_LONG_TUPLE": "2", "SLQ2D_WORD_BITS": "1"}):
            with self.subTest(**small), mock.patch.dict(os.environ, small):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["constanttables.slq"], calls, f"constanttables{len(small)}")
                differential.compare_failures(self, self.tools, PROBES, "constanttables.slq", [(f"{name}()", "index out of bounds") for name in ("c3", "c4")])
        emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={calls[0]}", *(f"--and-run={call}" for call in calls[1:]), "constanttables.slq"],
                                 cwd=PROBES, text=True, capture_output=True, check=True).stdout
        tables = set(re.findall(r"immutable ulong\[\d+\] g_([A-Z]\w)\w*_bits = ", emitted))
        # (What is computed each time: numbers of more than 62 bits, floats, residues, and vectors of a few numbers.)
        self.assertEqual(set(re.findall(r"(?m)^([A-Z]\w):=", text)) - tables, {"NB", "WB", "WD", "WF", "WM", "MM", "WP"})

    def test_blocks_that_are_values_over_classical_components(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["lets.slq"], [f"l{k}()" for k in range(1, 15)], "lets")

    def test_conditions_that_a_qubit_is_0(self):
        # The rows where it is 0 are a state of their own for the block, and are joined with the others again.
        self.superposed("zero.slq", [f"a{k}()" for k in (1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13)], "zero")

    def test_what_does_not_run_for_a_width_that_is_known(self):
        from unittest import mock
        calls = [f"e{k}()" for k in range(1, 15)]
        self.superposed("deadcode.slq", calls, "deadcode")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            self.superposed("deadcode.slq", calls, "deadcodeunknown")

    def test_one_value_for_several_parameters(self):
        # A tuple, an array or a word, quantum or classical: each parameter gets its component as its own type has it.
        self.superposed("handedtuple.slq", [f"t{k}()" for k in range(1, 22)], "handedtuple")

    def test_components_that_are_taken_out(self):
        # Slices with computed bounds, components of one of several components that are laid out in different ways.
        self.superposed("partial.slq", [f"p{k}()" for k in range(1, 37)], "partial")

    def test_what_makes_a_classical_variable_quantum(self):
        # An update, a component at a quantum index, or a loop, before its first round; also where a statement reads it
        # at a quantum index before one writes it (q23, q24).
        self.superposed("turning.slq", [f"q{k}()" for k in range(1, 26)], "turning")

    def test_what_is_only_evaluated_if_it_is_needed(self):
        # `x[i] &&= f()` does not call `f` if `x[i]` is false, which shows if `f` prints something or measures.
        self.superposed("needed.slq", [f"n{k}()" for k in range(1, 25)], "needed")

    def test_widths_that_a_function_computes(self):
        self.superposed("sizes.slq", [f"s{k}()" for k in range(1, 16)], "sizes")

    def test_functions_with_components_of_a_variable_turned_around(self):
        self.superposed("turnedparts.slq", [f"r{k}()" for k in range(1, 9)], "turnedparts")

    def test_functions_that_print_in_every_place(self):
        # They are called once, in the order of the program, whatever the statement around the call does to the rows.
        self.superposed("says.slq", [f"w{k}()" for k in range(1, 18)] + [f"v{k}()" for k in range(1, 14) if k not in (6, 7)], "says")
        differential.compare_failures(self, self.tools, PROBES, "says.slq", [(f"v{k}()", "assertion failure") for k in (6, 7)])

    def test_functions_that_are_one_of_several_as_components(self):
        self.superposed("manyfuns.slq", [f"f{k}()" for k in range(1, 12)], "manyfuns")

    def test_traces(self):
        # `--trace`: before each statement, the state and the variables, and the statement; and `@[trace]`, which shows calls.
        differential.compare_traces(self, self.tools, PROBES, "traces.slq", [f"t{k}()" for k in range(1, 9)])
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["traces.slq"], ["u1()", "u2()", "u3()"], "traces")

    def test_what_follows_a_return_that_all_have_taken(self):
        # The simulator goes on with a state that nothing may be left of: what is classical there still runs.
        self.superposed("behind.slq", [f"h{k}()" for k in range(1, 9)], "behind")
        differential.compare_failures(self, self.tools, PROBES, "behind.slq", [(f"h{k}()", "assertion failure") for k in (9, 10, 11)])

    def test_large_integers_in_a_superposition(self):
        # A number of more than 62 bits is kept beside the state, and a row has the number of its place.
        self.superposed("bigints.slq", [f"g{k}()" for k in range(1, 28)], "bigints")

    def test_comprehensions_over_what_is_classical_in_a_quantum_variable(self):
        self.superposed("elements.slq", [f"e{k}()" for k in range(1, 12)], "elements")

    def test_loops_with_a_step(self):
        # One that is written out makes a plain loop, as when a loop is run backwards.
        self.superposed("steps.slq", [f"s{k}()" for k in range(1, 17)], "steps")
    def test_real_numbers_that_are_exact(self):
        # `1^(1/2)` is the number 1 and not 1.0, and an annotation `x:!ℝ` leaves a number of this type what it is.
        self.superposed("exactreals.slq", [f"x{k}()" for k in range(1, 20)], "exactreals")

    def test_widths_that_are_calculated(self):
        # `uint[log₂(n)]` for a known `n` is a word of that width, and otherwise an integer whose width is asked for.
        from unittest import mock
        calls = [f"c{k}()" for k in range(1, 17)]
        self.superposed("calculated.slq", calls, "calculated")
        with mock.patch.dict(os.environ, {"SLQ2D_WIDTHS": "0"}):
            self.superposed("calculated.slq", calls, "calculatedunknown")

    def test_what_is_used_up_goes_on_where_it_is(self):
        # `(x,y)` as a result or a variable is the columns of `x` and `y`: whatever had them must not have them any more.
        calls = [f"m{k}()" for k in range(1, 25) if k not in (7, 20, 22)]
        self.superposed("moves.slq", calls, "moves")

    def test_unions_that_bind_one_of_several_types(self):
        # Which type a value has is known when the program runs: in loops,
        # arrays and recursion, printed, and with qubits in a function with
        # gates. And unions inside others whose witness they mention.
        calls = [f"e{i}()" for i in (1, 2, 3, 4, 5, 6, 8, 9, 10)] + [f"q{i}()" for i in range(1, 8)] + [f"d{i}()" for i in range(1, 8)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["bound.slq"], calls, "bound")

    def test_union_values_with_their_witnesses(self):
        # What the lengths of a value do not say is kept beside it: the
        # width of an integer, `n` and `m` of `n+m` components; and the type
        # that a union binds is followed through the program, like the
        # function that a variable holds (see the probe file).
        calls = [f"c{i}()" for i in range(1, 8)] + ["c8(true)", "c8(false)"] + [f"c{i}()" for i in range(9, 21)] + [f"t{i}()" for i in range(1, 5)] \
            + [f"u{i}()" for i in range(1, 9)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["carried.slq"], calls, "carried")

    def test_types_that_a_value_picks(self):
        # `[!ℕ,𝔹][i]`: for a constant that the function is given, and for a
        # value that only the running program knows, as the payload of a sum
        # type, in arrays and in superposition.
        calls = [f"p{i}()" for i in range(1, 6)] + ["p6(7)", "p7(7)", "p8(8)", "p9(0)", "p9(1)", "p9(2)", "p10(true)", "p10(false)",
                 "p11()", "p12()", "p13()", "p14(true)", "p14(false)", "p15()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["picked.slq"], calls, "picked")

    def test_operands_parameters_and_merges_that_are_opened(self):
        # A value of a union type, or an array, opened where it is used;
        # the witnesses of a parameter and of the blocks of a condition; a
        # loop variable beside a top-level variable of its name.
        calls = ["o1()", "o2()", "o3(true)", "o3(false)", "o4()", "o5()", "o6()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["opened.slq"], calls, "opened")

    def test_variables_that_hold_types(self):
        calls = ["v1()", "v2()", "v3(true)", "v3(false)", "v4(true)", "v4(false)", "v5()", "v6()", "v7(0)", "v7(2)", "v8(3)",
                 "v9()", "v10()", "v11()", "v12()", "v13()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["typevars.slq"], calls, "typevars")

    def test_types_as_values(self):
        # A type that is given back, kept in a tuple or printed is the text
        # that the simulator prints for it, with the numbers of the variables
        # in it (and written as the frontend writes it for those numbers:
        # `𝔹^1 → !𝔹`, but `(𝔹^3) → !𝔹`). A type that a call makes is computed
        # once, where the variable is defined, for what computing it does.
        calls = ["w4()", "w6()", "w8()", "w9()", "w10(5)", "w12()"]
        # (`u…`: numbers in the text that several values give together, and numbers for which
        # the frontend writes the type another way, also where a difference of values gives them.)
        calls += ["u1(0,0)", "u1(1,0)", "u1(2,3)", "u2(1)", "u2(2)", "u2(7)", "u3(1)", "u3(2)", "u3(3)", "u4(1,2)", "u5(5,2)", "u5(3,3)",
                  "u5(3,2)", "u6(1,0)", "u6(3,4)", "u7(0,0,1)", "u7(2,3,4)", "u8(1)", "u9(0)", "u9(5)", "u10(5,2)", "u10(1,0)"]
        # (`x…`: out of a list of types or picked by a condition; `x1`, `x3` and `x5` printed the expression instead of the type.)
        calls += ["x1()", "x2(0)", "x2(1)", "x3(0)", "x3(2)", "x4(3)", "x5(1)", "x6(0)", "x6(1)", "x7(1,2)", "x7(0,3)", "x8()", "x9(0,1)", "x9(1,0)", "x10()",
                  "x11(2,3,4,5)", "x11(1,1,1,1)", "x11(0,2,1,0)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["typevalues.slq"], calls, "typevalues")
        import subprocess
        # (`w13`: two variables that hold types change places; the vector is then converted to the longer type, which fails.)
        for call, message in [("w10(0)", None), ("w13(2)", "error: length mismatch for conversion to vector")]:
            with self.subTest(call=call):
                reference, ours = [subprocess.run([tool, f"--run={call}", "typevalues.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                                  stderr=subprocess.PIPE, timeout=300, check=False) for tool in (self.tools.silq, self.tools.slq2d)]
                self.assertIn("error", reference.stderr)
                self.assertEqual((ours.returncode, ours.stdout), (reference.returncode, reference.stdout))
                if message is None:
                    self.assertEqual(ours.stderr.splitlines()[:3], reference.stderr.splitlines()[:3])
                else:
                    self.assertIn(message, reference.stderr.splitlines()[0])
                    self.assertIn(message, ours.stderr.splitlines()[0])

    def test_words_and_residues_read_as_one_another(self):
        # `x pun ℤmod[N]` and back: the simulator's rules for the width and for
        # what a residue is written as.
        calls = ["z1()", "z2()", "z6()", "z8(3)", "z9(5)", "z9(6)", "z12()", "z13()", "z14()", "z17()", "z18()", "z21(3)", "z22()",
                 "z23()", "z25()", "z26()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["punning.slq"], calls, "punning")
        # (The simulator names the statement that needs the value, not the `pun`.)
        differential.compare_failures(self, self.tools, PROBES, "punning.slq", [
            ("z5()", "`6` is not a canonical representative modulo `5`")], places=False)
        differential.compare_failures(self, self.tools, PROBES, "punning.slq", [
            ("z8(4)", "incompatible number of bits for `pun`: `4` vs `3`"),
            ("z24()", "incompatible number of bits for `pun`: `70` vs `71`")])

    def test_fixed_point_primitives(self):
        # `sinQ`, `asinQ`, `cosQ`, `acosQ` and `invQ` of the library: the same
        # doubles as in the simulator, step by step.
        calls = ["a1()", "a2()", "a3()", "a4()", "a5(0.3)", "a5(0)", "a5(2)", "a5(1/3)", "a6()", "a7()", "a8()", "a9()", "a10(3,4)",
                 "a12()", "a13()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["fixedpoint.slq"], calls, "fixedpoint")
        differential.compare_failures(self, self.tools, PROBES, "fixedpoint.slq", [("a11()", "`invQ` argument negative")])

    def test_swaps_of_components(self):
        # Components that change places where the indices are computed, can be
        # the same, or name components that are laid out differently (the
        # variable then gets another type).
        calls = ["s1(0,1)", "s1(1,0)", "s1(0,0)", "s1(1,1)", "s2(0,1)", "s2(1,0)", "s2(2,3)", "s2(3,3)", "s2(0,0)", "s2(3,0)", "s3()",
                 "s4()", "s5()", "s6()", "s7(0)", "s7(1)", "s7(2)", "s8(0)", "s8(2)", "s9()", "s10(0,2)", "s10(1,1)", "s11()",
                 "s12(0,1)", "s12(2,2)", "s13()", "s14()", "s15()", "s16()", "s17()", "s18(3)",
                 "s19()", "s20(1)", "s20(2)", "s20(4)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["swaps.slq"], calls, "swaps")
        self.superposed("swaps.slq", ["s21()", "s22()", *(f"s{k}({i},{j})" for k in (23, 24, 25, 26) for i, j in ((0, 1), (1, 2), (2, 2))), "s27(0)", "s27(1)", "s27(2)"], "swapped")
        differential.compare_failures(self, self.tools, PROBES, "swaps.slq", [(f"s{k}({i},{j})", "index out of bounds") for k in (23, 24, 25, 26)
                                                                              for i, j in ((0, 3), (4, 1))])

    def test_conversions_between_lengths(self):
        # A conversion between lengths that are not the same fails when it runs.
        # (`m12(5)` gave 7: a vector of three bits as an integer of five.)
        calls = ["m9(3)", "m10(3)", "m11(3)", "m12(3)", "m17()", "m18()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["lengths.slq"], calls, "lengths")
        differential.compare_failures(self, self.tools, PROBES, "lengths.slq", [
            ("m1()", "length mismatch for conversion to fixed-size integer"),
            ("m3()", "length mismatch for conversion to vector"),
            ("m12(5)", "length mismatch for conversion to fixed-size integer"),
            ("m13()", "length mismatch for conversion to tuple"),
            ("m14()", "length mismatch for conversion to vector")])

    def test_comparisons_of_aggregates(self):
        # Tuples, vectors and arrays of different lengths or layouts: in order
        # by the components that both have, then by length; equal only if as
        # long as one another. (`f1` and `f3` were wrong: vectors of bits of
        # different lengths with the same low bits were equal. `e2` and `e7`
        # failed where an array was compared with a tuple of another length.)
        calls = ["c1()", "c2(1,2)", "c2(2,1)", "c2(1,1)", "c3()", "c4()", "c5()", "c6()", "e1()", "e2()", "e3()", "e4(2)", "e4(3)",
                 "e5()", "e6()", "e7()", "f1()", "f2()", "f3()", "g1()", "g2()", "g3()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["compare.slq"], calls, "compare")

    def test_conditional_quantum_aggregates(self):
        calls = [f"q{i}({b})" for i in range(1, 6) for b in (0, 1)] + ["t1()", "t2()", "t3()", "t4()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["condvalues.slq"], calls, "condvalues")

    def test_blocks_in_the_right_operand_of_and_and_or(self):
        # In a function with gates they ran also where the left operand
        # decides: what they print was printed, and what they fail on failed.
        calls = [f"{f}({call})" for f in ("e1", "e3", "e4") for call in ("true,7", "false,0")] + ["e2(false,0)", "e2(true,0)", "e5(true,7)", "e5(false,1)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["condvalues.slq"], calls, "blocks")

    def test_lent_arrays_as_parts_of_values(self):
        # The program that was made of these was not one in D: what is lent is constant there.
        calls = [f"l{k}()" for k in range(1, 21)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["lent.slq"], calls, "lent")

    def test_arrays_filled_with_what_is_lent(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["filled.slq"], [f"f{k}()" for k in range(1, 13)], "filled")

    def test_what_stays_exact_in_a_vector(self):
        # `v[0]=3` in a `!ℝ^2` is `3`, until something converts the vector, and then `3.0`.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["kinds.slq"], [f"k{k}()" for k in range(1, 52)], "kinds")
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["members.slq"], [f"m{k}()" for k in range(1, 44)], "members")
        calls = [f"a{k}()" for k in range(1, 10)] + [f"b{k}()" for k in range(1, 8)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["startsempty.slq"], calls, "startsempty")

    def test_powers_modulo_a_number(self):
        # `a^b%n` is computed without the power: with the same results, of any signs, and failures. (The last of them is a number of
        # 3.6·10^18 bits, which the simulator does not get to.)
        text = (PROBES / "powmod.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-d]\d)\(\)", text)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["powmod.slq"], [call for call in calls if call != "d2()"], "powmod")
        differential.compare_failures(self, self.tools, PROBES, "powmod.slq", [(f"z{k}()", "division by zero") for k in range(1, 7)])
        ran = subprocess.run([self.tools.slq2d, "--run=d2()", str(PROBES / "powmod.slq")], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120, check=False)
        self.assertEqual((ran.returncode, ran.stdout), (0, f"{pow(3, 2**61, 1000003)}\n"), ran.stderr)

    def test_numbers_that_get_too_large(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["overflow.slq"], ["v31()", "v38()"], "overflow")
        positive = [(f"v{k}()", "positive floating point overflow") for k in (1, 5, 7, 20, 21, 26, 30, 33, 40, 41, 44)]
        others = [("v13()", "negative floating point overflow"), ("v43()", "negative floating point overflow"), ("v29()", "division by zero")]
        differential.compare_failures(self, self.tools, PROBES, "overflow.slq", positive + others + [(f"v{k}()", "invalid argument") for k in (14, 25, 27, 42)])

    def test_conversions_and_operators_between_seldom_types(self):
        # What cannot be converted, and what has no order, is refused when it runs. (An order or a complement of
        # numbers that have none, as `!ℂ < !int[8]` and `~(1/2)`, does not type since Silq 73022cbe: see test_cli.py.)
        negative = "negative value not representable as a natural number"
        fails = {28: "cannot convert `2+1i` to `!ℝ`",
                 4: "cannot convert `0.333333+0.666667i` to `!ℤ`", 5: "cannot convert `0.333333-1e-20i` to `!ℚ`",
                 6: "cannot convert `-0-1i` to `!ℝ`", 14: "cannot convert `1e+20+1e-05i` to `!ℤ`", 9: "length mismatch for conversion to vector",
                 **{k: negative for k in (15, 16, 17, 19, 20, 21, 22, 23, 24, 27)}}
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["converted.slq"],
                                         [f"c{k}()" for k in range(1, 37) if k not in fails and k not in (29, 30, 32, 33, 34)], "converted")
        differential.compare_failures(self, self.tools, PROBES, "converted.slq", [(f"c{k}()", message) for k, message in fails.items()])

    def test_bits_of_negative_integers(self):
        # Against Python: the simulator prints `-0` where `&` or `⊕` give -2^(32k).
        import random
        import subprocess
        rng = random.Random(1)
        values = [sign * (2 ** power + rest) for sign in (1, -1) for power in (0, 1, 31, 32, 33, 63, 64, 96) for rest in (-1, 0, 1)]
        pairs = [(-2, -4294967295), (-1, 2 ** 64 - 1), (-2 ** 32, -1)] + [(rng.choice(values), rng.choice(values)) for _ in range(200)]
        operators = {"&": lambda a, b: a & b, "|": lambda a, b: a | b, "⊕": lambda a, b: a ^ b}
        body = " ".join(f"r~=[a{op}b];" for op in operators)
        source = f"def main(){{ r:=[]:!ℤ[]; for (a,b) in [{','.join(f'({a},{b})' for a, b in pairs)}]:(!ℤ×!ℤ)[] {{ {body} }} return r; }}\n"
        (self.work / "negativebits.slq").write_text(source, encoding="utf-8")
        ran = subprocess.run([self.tools.slq2d, "negativebits.slq"], cwd=self.work, text=True, capture_output=True, check=True)
        self.assertEqual(ran.stdout.strip(), "[" + ",".join(str(f(a, b)) for a, b in pairs for f in operators.values()) + "]")

    def test_tuples_of_components_of_the_same_type(self):
        # `([1,2],[3,4])` is printed as an array of arrays if the lengths in the
        # types come out the same, however these are written.
        calls = [f"s{k}()" for k in range(1, 39)] + [f"s{k}({a})" for k in range(39, 43) for a in ("3,8", "3,3")] + ["s43()", "s44()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["sametypes.slq"], calls, "sametypes")

    def test_values_that_are_handed_over(self):
        # A function that is given what nobody uses any more changes it in
        # place. Whatever is still used has to be as it was.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["handed.slq"], [f"o{k}()" for k in range(1, 34)], "handed")
        calls = [f"c{k}()" for k in range(1, 21)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["handedparts.slq"], calls, "handedparts")
        source = (PROBES / "handedparts.slq").read_text(encoding="utf-8")
        (self.work / "handedclassical.slq").write_text(source.replace("N:=int[32];", "N:=!ℕ;").replace("!N", "N"), encoding="utf-8")
        differential.compare_expressions(self, self.tools, self.work, self.work, ["handedclassical.slq"], calls, "handedclassical")

    def test_residues_as_indices(self):
        # The D compiler refused the programs that slq2d made of these.
        self.superposed("residueindex.slq", [f"r{k}()" for k in range(1, 16)], "residueindex")

    def test_an_index_into_an_array_without_components(self):
        # It fails also where no basis state gets to it, as how many there are is classical, whatever the index is; so does
        # what else a length is wrong for, under conditions inside one another and in a function that is called there.
        none, others = "array index out of bounds", {"b4": "index out of bounds", "b14": "slice upper bound exceeds array length",
                                                     "b15": "length mismatch for conversion to vector",
                                                     **{name: "index out of bounds" for name in ("b17", "c1", "c2", "c3")}}
        failing = [f"a{k}" for k in (1, 2, 4, 10, 13, 14, 15, 17, 18, 20, 21, 22, 23)] + [f"b{k}" for k in (*range(1, 16), 17, 19, 22, 24)] + ["c1", "c2", "c3", "c4"]
        differential.compare_failures(self, self.tools, PROBES, "emptyarrays.slq", [(f"{name}()", others.get(name, none)) for name in failing])
        self.superposed("emptyarrays.slq", ["a9()", "a11()", "a16()", "b18()", "b20()", "b23()"], "emptyarrays")

    def test_parts_of_split_patterns_with_annotations(self):
        # Each converts the part. (A number that is negative does not become a natural one.)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["splitannotations.slq"], [f"a{k}()" for k in (2, 3, 10, 13, 14, 15, 29, 30, 38)], "splitannotations")
        self.superposed("splitannotations.slq", [f"a{k}()" for k in (16, 17, 19, 21, 22, 23, 25, 26, 35)], "splitannotationstates")
        message = "negative value not representable as a natural number"
        differential.compare_failures(self, self.tools, PROBES, "splitannotations.slq", [(f"a{k}()", message) for k in (1, 4, 5, 7, 11, 12, 18, 20, 27, 31, 37, 39)])

    def test_parts_whose_lengths_the_running_program_knows(self):
        for small in ({}, {"SLQ2D_LONG_TUPLE": "2"}):
            with mock.patch.dict(os.environ, small):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["splitlengths.slq"], [
                    "a1()", "a2()", "a3(0)", "a3(1)", "a3(2)", "a4(0)", "a4(1)", "a4(3)", "a5(0)", "a6(0)", "a6(1)", "a6(2)", "a7(1)", "r4(0)", "r5(0)", "r6(3)"], "splitlengths" + "small" * len(small))
                self.superposed("splitlengths.slq", ["b1(0)", "b1(1)", "b1(2)", "b2(0)", "b2(1)", "r9()"], "splitlengthstates" + "small" * len(small))
                differential.compare_failures(self, self.tools, PROBES, "splitlengths.slq", [
                    (call, "result of sub is negative") for call in ("a3(3)", "a4(4)", "a5(1)", "a7(4)", "b1(3)", "b2(2)", "f1()", "f2(0)", "f2(1)")] + [
                    ("f3(1)", "cannot convert `!𝔹 × !ℚ` to `⊥`"), ("f4(0)", "cannot convert `!𝔹 × !ℕ × !ℕ` to `⊥`"), ("f3(3)", "need at least 3 elements to split, only got 2"), ("f4(4)", "need at least 4 elements to split, only got 3")] + [
                    (call, "length mismatch for conversion to vector") for call in ("r1()", "r2()", "r3()", "r4(3)", "r5(2)", "r6(0)", "r6(1)")] + [
                    (call, "cannot convert quantum value to classical value when reversing a function call: the value differs between basis states") for call in ("r7()", "r8()")])

    def test_statements_that_move_the_rows_of_a_full_state(self):
        # `x += y` and the like make other rows of the same state: amplitudes change places. Where they do not, as some rows
        # are none that the state had, and in states that are not full, rows are written and put in order.
        self.superposed("shifts.slq", [f"m{k}()" for k in range(1, 31)], "shifts")
        # (Small states that are spread out over places of which not all have a row: to the last digit but for ties and signs of 0.)
        for settings in ({"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "1", "SLQ_HOLES": "64"},
                         {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "1", "SLQ_HOLES": "64", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
            with self.subTest(settings=settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["shifts.slq"],
                                                 [f"m{k}()" for k in range(1, 31) if k not in (21, 29)], "shifts", settings)
        import os
        import subprocess
        source = self.work / "cycle.slq"
        source.write_text("""def main(){
	x:=0:uint[12]; c:=0:𝔹;
	for k in [0..12){ x[k]:=H(x[k]); }
	for i in [0..40){ if c{ x+=1; }else{ x-=i; } c:=rotY(0.9,c); x⊕=1000; x[i%12]:=rotX(0.2,x[i%12]); }
	(a,b):=measure(x,c);
	return a<4096 && b<2;
}""", encoding="utf-8")
        binary = self.work / "cycle"
        built = subprocess.run([self.tools.slq2d, f"--exe={binary}", str(source)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for settings in ({"SLQ_THREADS": "1"}, {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}, {"SLQ_THREADS": "1", "SLQ_CHECK": "1"}):
            with self.subTest(**settings):
                ran = subprocess.run([str(binary)], env={**os.environ, "SLQ_PROFILE": "1", **settings}, text=True, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, timeout=300, check=False)
                self.assertEqual((ran.returncode, ran.stdout), (0, "1\n"), ran.stderr)
                self.assertRegex(ran.stderr, r"the rows of a full state changed places 80 times, \d\d times with gates that waited")

    def test_which_of_several_failures_comes_first(self):
        # Rows that fail in different places, in one block of a condition and in the other, in a function, and where a component
        # or a register is changed: the first one in the program, whichever row comes first.
        others = {"b6": "index out of bounds", "b9": "bad forget", "b10": "bad forget"}
        makes = [f"a{k}" for k in (1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19)] + ["b3", "b6", "b9", "b10", "b12", "b14"]
        calls = [(f"{name}()", others.get(name, "result of sub is negative")) for name in makes + ["b1", "b2", "b5", "b7", "b13", "b15"]]
        differential.compare_failures(self, self.tools, PROBES, "whichfirst.slq", calls)
        with mock.patch.dict(os.environ, {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
            differential.compare_failures(self, self.tools, PROBES, "whichfirst.slq", calls[:len(makes)])

    def test_what_is_the_same_for_all_basis_states(self):
        # A classical value out of quantum ones, as a function gives it, or the length of an array: one basis state has it, but
        # each of them can fail on the way, and one that does not get to a block has no say in it.
        source = (PROBES / "everyrow.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-eg]\d+)\(\)", source)]
        works = [f"{name}()" for name in ("c10", "e1", "e4", "e5", "e6", "e7", "e9", "e10", "e11", "e13", "e14", "g3", "g4")]
        def message(name):
            letter, k = name[0], int(name[1:-2])
            if letter == "a" or letter == "b" and k in (1, 2, 7) or letter == "g" and k >= 7:
                return "assertion failure"
            return "index out of bounds" if letter == "g" or name in ("b3()", "b4()", "c1()", "d1()") else "result of sub is negative"
        fails = [(name, message(name)) for name in calls if name not in works]
        self.assertGreater(len(fails), 50)
        differential.compare_failures(self, self.tools, PROBES, "everyrow.slq", fails)
        with mock.patch.dict(os.environ, {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
            differential.compare_failures(self, self.tools, PROBES, "everyrow.slq", fails[::4])
        self.superposed("everyrow.slq", works, "everyrowstates")

    def test_random_functions_whose_conditions_say_what_cannot_fail(self):
        # Functions that tests/random_known.py makes up, on small numbers and short arrays, and on a qubit and a small quantum
        # number that they fail for some values of.
        import random_known
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 4):
            with self.subTest(batch=number):
                self.assertEqual(random_known.compare(silq, slq2d, number)[0], [])

    def test_random_functions_on_exact_and_other_numbers(self):
        # Functions that tests/random_exact.py makes up, on arrays of arrays, vectors and tuples of real numbers: which of
        # these are printed as exact ones.
        import random_exact
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 9):
            with self.subTest(batch=number):
                self.assertEqual(random_exact.compare(silq, slq2d, number)[0], [])

    def test_which_part_of_an_expression_fails_first(self):
        # Arithmetic on quantum values waits, in the simulator, until its result is needed: what is computed at once fails
        # first, also where it stands behind it.
        ranges = {"index out of bounds": (1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 25), "division by zero": (3,)}
        said = {k: message for message, those in ranges.items() for k in those}
        differential.compare_failures(self, self.tools, PROBES, "whichfirst.slq", [
            (f"d{k}()", said.get(k, "result of sub is negative")) for k in range(1, 26)])
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["whichfirst.slq"], ["e1()", "e2()", "e3()"], "whichfirst")

    def test_indices_of_tuples_that_the_frontend_finds_out(self):
        calls = [f"a{k}()" for k in (1, 2, 3, 4, 5, 6, 16)] + [f"b{k}()" for k in (1, 3, 6, 15, 16)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["tupleplaces.slq"], calls, "tupleplaces")
        self.superposed("tupleplaces.slq", ["b8()", "b18()"], "tupleplacesstates")

    def test_variables_at_the_top_that_there_are_none_of(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["topnames.slq"], ["s4()", "s5()", "s7()", "s9()"], "topnames")
        differential.compare_failures(self, self.tools, PROBES, "topnames.slq",
                                      [(f"s{k}()", f"variable `{'b' if k in (3, 13) else 'a'}` not found") for k in (1, 2, 3, 10, 11, 12, 13)])

    def test_main_with_results_of_different_types(self):
        # What is returned becomes a value of the type of `main`, `𝔹^2` for a `(!𝔹,𝔹)` and a `(𝔹,!𝔹)`, which is printed in brackets.
        for number, body in enumerate(("x:=1:𝔹; y:=0:!𝔹; return (y,x);", "x:=1:𝔹; y:=0:!𝔹; if y { return (x,y); } return (y,x);",
                                       "x:=1:𝔹; y:=0:!𝔹; for i in 0..2 { if y { return (x,y); } } return (y,x);",
                                       "x:=1:uint[3]; y:=0:!uint[3]; if y=1 { return ((x,y),2); } return ((y,x),1);",
                                       "x:=1:uint[3]; y:=0:!uint[3]; f:=(a:𝔹){ return (a,1); }; return ((y,x),f(0:𝔹));")):
            source = self.work / f"results{number}.slq"
            source.write_text(f"def main(){{ {body} }}\n", encoding="utf-8")
            with self.subTest(body=body):
                said, ours = [subprocess.run([tool, "--run", source.name], cwd=self.work, capture_output=True, text=True, timeout=300, check=False)
                              for tool in (self.tools.silq, self.tools.slq2d)]
                self.assertEqual((ours.returncode, ours.stdout, ours.stderr), (0, said.stdout, ""), said.stderr)

    def test_long_tuples(self):
        # A tuple with many components that are all numbers is an array, whatever their types are. (One of ten thousand would be
        # a struct that the D compiler does not get through.)
        calls = [*(f"a{k}()" for k in (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30)),
                 *(f"b{k}()" for k in (1, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30)),
                 *(f"c{k}()" for k in (1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13)), *(f"e{k}()" for k in range(1, 15) if k != 7), "g1()", "w1()", "w2()", "w3()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["longtuples.slq"], calls, "longtuples")
        mismatch = "length mismatch for conversion to tuple"
        differential.compare_failures(self, self.tools, PROBES, "longtuples.slq", [("g2()", mismatch), ("g3()", mismatch), ("g4()", mismatch),
                                                                                    ("g5()", "negative value not representable as a natural number")])
        self.superposed("longtuples.slq", [f"{name}()" for name in ('a12', 'b2', 'b4', 'b7', 'b8', 'b12', 'b25', 'c6', 'c10', 'c14', 'c15')], "longtuplestates")
        source = self.work / "tenthousand.slq"
        source.write_text("def main(){ x:=vector(10000,0); x[3]=5; x[9999]=x[3]-7; s:=0:!ℤ; for i in 0..10000 { s+=x[i]; } return (s,x[3..5]); }\n", encoding="utf-8")
        ran = subprocess.run([self.tools.slq2d, "--run", str(source)], capture_output=True, text=True, timeout=120, check=False)
        self.assertEqual((ran.returncode, ran.stdout), (0, "(3,(5,0))\n"), ran.stderr)
        # (Nearly every tuple of integers as an array.)
        with mock.patch.dict(os.environ, {"SLQ2D_LONG_TUPLE": "2"}):
            differential.compare_expressions(self, self.tools, self.work, PROBES, ["splitannotations.slq"],
                                             [f"a{k}()" for k in (2, 3, 10, 13, 14, 15, 29, 30, 38)], "longtuplesshort")
            differential.compare_failures(self, self.tools, PROBES, "splitannotations.slq",
                                          [(f"a{k}()", "negative value not representable as a natural number") for k in (1, 7, 12, 20, 31)])
            self.superposed("longtuples.slq", ["b2()", "b12()", "c6()", "c10()", "c14()"], "longtuplesshortstates")

    def test_what_an_array_was(self):
        # A type that mentions a component of an array means what that was (`b3` had the length 5 after `t[0]=5`), elements
        # of a literal are computed one after the other, and also for its length, and a variable that is held in another
        # way with each component that becomes quantum in one statement has all of them (`c1`).
        calls = [f"{of}{k}()" for of, those in (("a", (1, 3, 4)), ("b", range(1, 9)), ("c", (1, 2)), ("d", (3,))) for k in those]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["longarrays.slq"], calls, "longarrays")
        differential.compare_failures(self, self.tools, PROBES, "longarrays.slq", [(f"d{k}()", "assertion failure") for k in (1, 2, 4)])
        self.superposed("longarrays.slq", ["b1()", "b3()", "b6()", "c1()", "c2()"], "longarraystates")

    def test_slices_that_change_places(self):
        # A slice of an array is a view of it in D: `(x[0..20],x[20..40]):=(x[20..40],x[0..20])` wrote one half over the
        # other. Also with short vectors and small numbers that are laid out as long ones are.
        import random_slices
        self.superposed("longarrays.slq", [f"e{k}()" for k in range(1, 12)], "longslices")
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number, small in ((1, "2"), (2, "2"), (3, "2"), (4, "17")):
            with self.subTest(batch=number), mock.patch.dict(os.environ, {"SLQ2D_LONG_TUPLE": small, "SLQ2D_WORD_BITS": "1" if small == "2" else "64"}):
                self.assertEqual(random_slices.compare(silq, slq2d, number)[0], [])

    def test_numbers_that_go_on_as_the_vector_of_their_bits(self):
        self.superposed("asbits.slq", [f"a{k}()" for k in range(1, 13)], "asbits")


    def test_lengths_in_types_that_are_stated(self):
        # What computes them says so: they are computed as often as in the simulator.
        calls = [f"s{k}()" for k in range(1, 16)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["stated.slq"], calls, "stated")
        differential.compare_failures(self, self.tools, PROBES, "stated.slq", [(f"s{k}()", said) for k, said in
                                      ((16, "result of sub is negative"), (17, "division by zero"), (18, "result of sub is negative"))])

    def test_calls_in_types_are_made_once(self):
        # The simulator keeps what a call in a type gives: what the function prints, or dumps, is there once for each argument.
        calls = [f"a{k}()" for k in range(1, 11)] + [f"b{k}()" for k in range(1, 18)] + [f"d{k}()" for k in range(1, 17) if k != 11] + [f"m{k}()" for k in range(1, 7)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["callsintypes.slq"], calls, "callsintypes")
        differential.compare_failures(self, self.tools, PROBES, "callsintypes.slq", [("d11()", "assertion failure")])

    def test_ranges_with_bounds_that_are_no_integers(self):
        calls = [f"u{k}()" for k in range(1, 20) if k not in (11, 16)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["unevenranges.slq"], calls, "unevenranges")
        differential.compare_failures(self, self.tools, PROBES, "unevenranges.slq", [("u11()", "division by zero"), ("u20()", "bad forget")])

    def test_functions_that_take_a_tuple_backwards(self):
        fails = (2, 4, 8, 10, 13)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["wholetuple.slq"], [f"p{k}()" for k in range(1, 14) if k not in fails], "wholetuple")
        differential.compare_failures(self, self.tools, PROBES, "wholetuple.slq", [(f"p{k}()", "bad forget") for k in fails])

    def test_blocks_whose_type_does_not_mention_their_variables(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["letsizes.slq"], [f"l{k}()" for k in range(1, 17)], "letsizes")

    def test_results_with_the_length_that_the_type_says(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["returnedlengths.slq"], ["k7()", "k8(7)", "k10()", "k11()", "k12()"], "returnedlengths")
        differential.compare_failures(self, self.tools, PROBES, "returnedlengths.slq", [
            *((call, "length mismatch for conversion to vector") for call in ("k3()", "k4()", "k5()", "k6()", "k8(3)")), ("k13()", "slice lower bound exceeds slice upper bound")])

    def test_values_that_a_union_has_no_member_for(self):
        said = {"u1()": "`(!𝔹^3) × (!𝔹^0)` in `⋃[n:!ℕ]. !𝔹[] × !𝔹^(n + 1)`", "u5()": "`(!𝔹^1) × !ℕ` in `⋃[n:!ℕ]. !𝔹^(n + 2) × !ℕ`",
                "u7()": "`(!𝔹^2) × (!𝔹^4)` in `⋃[n:!ℕ]. !𝔹^(n + 3) × !𝔹[]`", "v3()": "`!𝔹^1` in `⋃[n:!ℕ]. !𝔹^(n + 2)`", "v7()": "`!𝔹^2` in `⋃[n:!ℕ]. !𝔹^(n + 3)`"}
        differential.compare_failures(self, self.tools, PROBES, "saidtypes.slq", [(call, f"cannot determine the value of `n` for a value of type {of}") for call, of in said.items()])
        # (A function that is given a slice gets its type first, which can fail as the slice does: the slice says so.)
        slices = [(f"s{k}()", "slice lower bound exceeds slice upper bound") for k in (1, 3, 4, 5, 7, 8, 9, 10, 12)]
        differential.compare_failures(self, self.tools, PROBES, "saidtypes.slq", slices)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["saidtypes.slq"], ["s2()", "s11()"], "saidtypes")

    def test_components_that_are_arrays(self):
        # An array that is put into another one is part of two values for the row where that is done, and of none of the next.
        for settings in ({}, {"SLQ_CHECK": "1", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
            with self.subTest(settings=settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["nested.slq"], [f"n{k}()" for k in range(1, 7)], "nested", settings)

    def test_an_array_that_is_read_and_used_up_in_one_expression(self):
        # In some of these the simulator's function sees what it was lent
        # change: for those, what comes out is written down here.
        import subprocess
        known = {1: "(1,[9,2])", 2: "(1,[9,2])", 5: "[1,2]", 10: "1", 17: "0", 19: "0", 24: "[4,2]"}
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["aliased.slq"], [f"a{k}()" for k in range(1, 27) if k not in known], "aliased")
        for k, expected in known.items():
            with self.subTest(call=f"a{k}()"):
                ran = subprocess.run([self.tools.slq2d, f"--run=a{k}()", "aliased.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                self.assertEqual(ran.stdout.strip(), expected)

    def test_what_is_not_used_any_more_is_not_copied(self):
        import subprocess
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["copies.slq"], ["rounds(20)", "play(3)", "kept(5)"], "copies")
        for call, copies in (("rounds(20)", False), ("play(3)", False), ("kept(5)", True)):
            with self.subTest(call=call):
                emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={call}", "copies.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                program = functions_of(emitted.stdout)
                self.assertNotEqual(program, "")
                self.assertEqual("slqDup(" in program, copies)

    def test_one_of_two_blocks_runs(self):
        # In a function without a superposition: so each can have a variable for good that the other one reads as well, also where the
        # condition is on a quantum value. What is classical in it is as it was for the block that is not taken.
        import subprocess
        qubits = [f"{of}({q}:𝔹)" for of in [*(f"c{k}" for k in range(1, 10)), *(f"s{k}" for k in range(1, 5))] for q in (0, 1)]
        calls = ["chosen(7)", "jobs(9)", "jobs(40)", *qubits, *(f"h({k})" for k in (1, 2, 3, 4, 5, 6, 9))]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["onlyone.slq"], calls, "onlyone")
        differential.compare_failures(self, self.tools, PROBES, "onlyone.slq", [(f"e1({q}:𝔹)", "index out of bounds") for q in (0, 1)])
        for call in ("chosen(7)", "jobs(9)"):
            with self.subTest(call=call):
                emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={call}", "onlyone.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                program = functions_of(emitted.stdout)
                self.assertIn("_own1(", program)
                self.assertNotRegex(program, r"slqDupQ?(!\w+)?\(v_") # (no variable is copied)

    def test_what_is_only_read_is_not_copied(self):
        # The copy of a component of what a function was lent is one only if something can change one of the two.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["readonly.slq"], [f"r{k}()" for k in range(1, 21)], "readonly")

    def test_what_a_function_only_looks_at_is_not_copied(self):
        import subprocess
        calls = [f"l{k}(20)" for k in range(1, 8)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["looks.slq"], calls, "looks")
        for call in calls:
            with self.subTest(call=call):
                emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={call}", "looks.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                program = functions_of(emitted.stdout)
                self.assertNotEqual(program, "")
                self.assertNotIn("slqDup(", program)

    def test_arrays_that_are_lent_held_and_copied_in_part(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["lending.slq"], [f"g{k}()" for k in range(1, 49)], "lending")

    def test_integers_that_are_known_to_be_small(self):
        # They are computed as words, which has to give what integers of any size give.
        import subprocess
        fails = [("n8()", "result of sub is negative"), ("n30()", "division by zero"), ("n34()", "assertion failure"),
                 ("n35()", "result of sub is negative"), ("n49()", "division by zero")]
        calls = [f"n{k}()" for k in range(1, 64) if f"n{k}()" not in dict(fails)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["small.slq"], calls, "small")
        differential.compare_failures(self, self.tools, PROBES, "small.slq", fails)
        emitted = subprocess.run([self.tools.slq2d, "--emit-d", "--run=n1()", "small.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
        program = functions_of(emitted.stdout)
        for unbounded in ("slqMul(Z", "slqAdd(Z", "slqRounds("):
            self.assertNotIn(unbounded, program)

    def test_loops_over_ranges_of_every_kind(self):
        # Open and closed at either end, with steps up and down, of numbers that a word holds and of others.
        calls = [f"r{k}()" for k in range(1, 22) if k != 20]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["ranges.slq"], calls, "ranges")
        differential.compare_failures(self, self.tools, PROBES, "ranges.slq", [("r20()", "result of sub is negative")])

    def test_operands_come_one_after_the_other(self):
        # Also where a later one is translated to statements, which come before the expression.
        calls = [f"o{k}()" for k in range(1, 25) if k not in (4, 5)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["operands.slq"], calls, "operands")
        differential.compare_failures(self, self.tools, PROBES, "operands.slq", [("o4()", "result of sub is negative"), ("o5()", "result of sub is negative")])

    def test_literals_and_tables_of_large_numbers(self):
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["literals.slq"], [f"b{k}()" for k in range(1, 9)], "literals")
        # Long tables are written as bits, and need not be the same numbers as those of short ones.
        calls = [f"t{k}()" for k in range(1, 9)] + ["t9(5)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["longtables.slq"], calls, "longtables")

    def test_quantum_abort(self):
        # `__qabort(τ)`: for where no basis state gets; one that gets there fails.
        calls = ["a2()", "a3(0)", "a4()", "a6()", "a7()", "a9()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["qabort.slq"], calls, "qabort")
        differential.compare_failures(self, self.tools, PROBES, "qabort.slq", [("a1()", "bad forget"), ("a3(1)", "bad forget"), ("a5()", "bad forget"), ("a8()", "bad forget")])

    def test_witnesses_of_a_merge_where_one_way_has_no_block(self):
        # A block that gives a vector another length makes its length a
        # constant of the scope around, which every way to the end of the
        # condition has to set. (`w3(0,2)` and `w4(0,2)` gave 0: the way
        # without statements did not set it.)
        calls = ["w1(0,2)", "w1(1,2)", "w2(0,2)", "w2(1,2)", "w3(0,2)", "w3(1,2)", "w4(0,2)", "w4(1,2)", "w5(0,2)", "w5(1,2)",
                 "w6(0,2)", "w6(1,2)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["mergewitness.slq"], calls, "mergewitness")

    def test_functions_that_hold_components_of_variables(self):
        # A function that reads components of a variable while another
        # component of it is taken out holds those components, not the
        # variable; turned around, it holds the variable again, put together
        # from them. A function that holds the whole variable holds zeros
        # where a component is taken out, which shows when it is printed.
        # (`k13`–`k17`: what it holds is printed by the type that the value was made with,
        # which an assignment to a component does not change.)
        calls = ["k1()", "k2()", "k3()", "k4(0)", "k4(2)", "k5()", "k6()", "k7()", "k8(1)", "k8(0)", "k9()", "k10()", "k11()", "k12()",
                 "k13()", "k14()", "k15()", "k16(0)", "k16(1)", "k17()", "l1()", "l2()", "l3()", "l4()", "l5()", "l6()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["captured.slq"], calls, "captured")

    def test_dumps_of_the_state(self):
        # The state, the variables of the function and those of the functions
        # that wait for it, up to the numbers of the references.
        calls = ["p1()", "p2()", "p3(1)", "p5()", "a1()", "a2()", "a3()", "a4()", "a5(2)", "a6()", "a7()", "a8()",
                 "s1()", "s2()", "s3(3)", "s4()", "s5()", "s6()", "s7()",
                 "t1(1)", "t1(0)", "t2()", "t3()", "t4()", "t5()", "t6()", "t7()", "t8()", *(f"u{k}()" for k in range(1, 11)), *(f"v{k}()" for k in range(1, 8))]
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["dumps.slq"], calls, "dumps")

    def test_printing_happens_once_wherever_the_statement_runs(self):
        # All of these but `e7` and `e11` were wrong: `print` in a function
        # that is called on a superposition, or in a block of a quantum
        # condition, ran once per basis state.
        calls = [f"r{i}()" for i in range(1, 12)] + [f"e{i}()" for i in range(1, 10)] + ["e10(1)", "e10(0)", "e11()"]
        calls += ["o1(0)", "o1(1)", "o2(0)", "o2(1)", "o3(0,0)", "o3(0,1)", "o3(1,0)", "o3(1,1)", "o4(0)", "o4(1)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["prints.slq"], calls, "prints")
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["printsagain.slq"], [f"a{k}()" for k in range(1, 7)], "printsagain")
        differential.compare_failures(self, self.tools, PROBES, "prints.slq",
                                      [("x1()", "terminated by exit call"), ("x2()", "terminated by exit call")])

    def test_errors_of_an_optimized_program(self):
        # (Without that, what a small program does is built without optimization.)
        with mock.patch.dict(os.environ, {"SLQ2D_QUICK": "0"}):
            differential.compare_failures(self, self.tools, PROBES, "optimized.slq", [
                ("o1()", "index out of bounds"), ("o2()", "index out of bounds"), ("o3()", "result of sub is negative")])

    def test_errors_are_told_with_their_places_and_calls(self):
        # To the last character of what the simulator writes, the notes on
        # the calls included, also where a call was put in place of itself.
        index, zero, large = "index out of bounds", "division by zero", "positive floating point overflow"
        calls = [("e1()", index), ("e2(0)", zero), ("e3(5)", "result of sub is negative"), ("e4(9)", index),
                 ("e5(-1)", "negative value not representable as a natural number"), ("e6(3)", index), ("e7(5)", index), ("e8(0)", zero),
                 ("e9(1)", "assertion failure"), ("e10(2)", "slice upper bound exceeds array length"), ("e11(4)", index),
                 ("e12()", "inconsistent array lengths for forget"), ("e13()", "terminated by exit call"),
                 ("r1()", zero), ("r2()", "assertion failure"), ("r3()", zero), ("r4()", zero), ("r5()", index), ("r6()", zero), ("r7(4)", zero), ("r8()", zero),
                 ("g1()", "result of sub is negative"), ("g2()", index), ("g3()", "length mismatch for pattern matching against array"), ("g4()", zero),
                 ("u1()", "invalid argument"), ("u2()", large.replace("positive", "negative")), ("u3(1e200:!ℝ)", large), ("u4(1e300:!ℝ)", large),
                 ("u5(1e308:!ℝ,1e308:!ℝ)", large), ("u6(1.7e308:!ℝ)", large), ("u7()", large), ("u8(1e10:!ℝ)", large), ("u9(0)", "cannot convert to ℤmod[0]"),
                 ("w1(0)", "terminated by exit call"), ("w2(0)", "terminated by exit call"),
                 ("o1()", index), ("o2()", index), ("o3()", index), ("o4()", index), ("o5()", index), ("o9()", index),
                 *[(f"{call}()", "`7` is not a canonical representative modulo `7`") for call in ("p1", "p2", "p3")],
                 ("p4()", "incompatible number of bits for `pun`: `3` vs `4`"),
                 *[(f"{call}(3)", "inconsistent moduli in conversion: `!ℤmod[3]` vs `!ℤmod[4]`") for call in ("p5", "p6", "p8")],
                 ("p7(3)", "inconsistent moduli in conversion: `!ℤstar[3]` vs `!ℤstar[4]`"),
                 ("l1(1,2)", "result of sub is negative"), ("l2(1,2)", "result of sub is negative"), ("l3()", "inconsistent array lengths for forget"),
                 ("q1(3)", "result of sub is negative"), ("q1(0)", "result of sub is negative")]
        differential.compare_failures(self, self.tools, PROBES, "errors.slq", calls)
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["errors.slq"], ["n1()", "n2()", "n3()", "o6()", "o7()", "o8()", "p9(3)"], "noerrors")

    def test_functions_that_call_themselves_go_deep(self):
        # Both were a crash without a word: the program had the stack of a process.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["errors.slq"], ["s1()", "s2()"], "deep")

    def test_order_and_brackets_of_printed_states(self):
        # `o2` was in the wrong order, `b2` and `b5` had the wrong brackets, complex numbers were refused.
        calls = ["o1()", "o2()", "o3()", "o4()", "o5()", "o6(2)", "o7()", "o8()", "b1()", "b2()", "b3()", "b4()", "b5()", "b6()",
                 "i1()", "i2()", "i3()", "i4()", "i5()", "i6()"] + [f"f{i}()" for i in range(1, 10)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["orders.slq"], calls, "orders")

    def test_brackets_follow_the_static_type_inside_unions(self):
        # Since Silq's master e049194d the simulator writes the member of a union by the static type too, with the
        # lengths that the value has where the type mentions what the union binds: `vw7` is `(1,[1,1])` there and
        # was `(1,(1,1))`. (A variable in `dump()` is still written by the type that its value has.) `vw27` to `vw30`:
        # a union whose binder is a vector, from which a length or a width is computed (loopEntryWitness1 was refused).
        calls = [f"vw{i}()" for i in range(1, 19)] + ["vw19(0)", "vw19(1)", "vw19(2)"] + [f"vw{i}()" for i in range(20, 33)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["views.slq"], calls, "views")

    def test_forget_as_a_projection(self):
        import subprocess

        def ran(tool: str, call: str, *options: str):
            return subprocess.run([tool, "--project-forget", *options, f"--run={call}", "project.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=300, check=False)

        for call in [f"{name}()" for name in re.findall(r"(?m)^def ([a-f]\d)\(\)", (PROBES / "project.slq").read_text(encoding="utf-8"))]:
            for options in ((), ("--print-format=json-stream",)):
                with self.subTest(call=call, options=options):
                    reference, ours = [ran(tool, call, *options) for tool in (self.tools.silq, self.tools.slq2d)]
                    # (Where nothing is left the program goes on, as in a block that no basis state takes, and can fail.)
                    self.assertIn("assertion failure" if call in ("e1()", "e3()") else "error_probability" if options else "Pr[error]", reference.stdout + reference.stderr)
                    self.assertEqual((ours.returncode, ours.stdout, ours.stderr), (reference.returncode, reference.stdout, reference.stderr))

    def test_functions_inside_what_generic_functions_return(self):
        # The functions inside a tuple or an array that a generic function
        # returns (also one that calls itself and puts its results together
        # with `~`), and what each part of a pattern with `~` holds.
        # `q1`, `q2`: the functions hold qubits (teleporters in a chain).
        calls = ["g1()", "g2()", "g3()", "g4(2)", "g5(3)", "h1()", "h2()", "h3()", "h4()",
                 "p1()", "p2()", "p3()", "p4()", "q1(1)", "q1(0)", "q2(1)", "q2(0)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["returnedparts.slq"], calls, "returnedparts")

    def test_parameter_types_that_mention_parameters(self):
        # `t1` was wrong: a width that a parameter names was read from a
        # variable of the caller with the same name.
        calls = ["t1()", "t2()", "t3()", "t4()", "t5()", "t6()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["params.slq"], calls, "params")

    def test_arguments_that_are_the_components_of_a_quantum_value(self):
        calls = [f"c{i}()" for i in range(1, 11)] + [f"d{i}()" for i in range(1, 8)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["packed.slq"], calls, "packed")

    def test_division_and_subtraction_of_words(self):
        # `div`, `%` and `sub` in machine words: a `uint[64]` beyond 2^63 was
        # read with a sign, and `sub=` took the low bits of a number that did
        # not fit the variable. A number that is written out divides in
        # words as well, by a shift if it is a power of two.
        calls = [f"d{i}()" for i in range(1, 13)] + ["s1()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["words.slq"], calls, "words")
        for entry in ("f1", "f2", "f3"):
            with self.subTest(entry=entry):
                differential.compare_fault(self, self.tools, self.work, PROBES, "words.slq", entry, "words-" + entry,
                                           "result of sub is negative")
        import subprocess
        emitted = subprocess.run([self.tools.slq2d, "--emit-d", "--main-function=d11", "words.slq"], cwd=PROBES, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
        self.assertEqual(emitted.returncode, 0, emitted.stderr)
        body = emitted.stdout[emitted.stdout.index(" slq_d11()"):]
        self.assertIn(">>16)", body)
        self.assertIn("&65535L)", body)
        self.assertNotIn("slqFdiv(Z(", body)

    def test_variables_that_go_on_as_something_else(self):
        # A quantum variable that is assigned a classical value; tuples and
        # vectors whose components get other types; arrays that grow; slices
        # that are replaced; operators that assign; tuples in order;
        # top-level values (see the probe file). Three of these were wrong
        # before they were probes: c1, c2 and c7.
        calls = [f"c{i}()" for i in range(1, 6)] + ["c6(0)", "c6(1)", "c6(2)"] + [f"c{i}()" for i in range(7, 14)] + \
                ["c14(1)", "c15()", "c16(3)", "c16(2)", "c17()", "c19()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["updates.slq"], calls, "updates")
        differential.compare_fault(self, self.tools, self.work, PROBES, "updates.slq", "c18", "updates-fault",
                                   "slice upper bound exceeds array length")

    def test_returns_under_quantum_conditions(self):
        # What follows such a condition is translated inside each block that
        # does not return: under classical conditions and loops in a block,
        # with arrays and nothing as results, under conditions in
        # conditions; and an assertion in what follows fails also where no
        # basis state gets there (see the probe file).
        calls = [f"e{i}()" for i in (1, 2, 3, 4, 5, 6, 8)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["returns.slq"], calls, "returns")
        differential.compare_fault(self, self.tools, self.work, PROBES, "returns.slq", "e7", "returns-fault", "assertion failure")
        # Inside a loop: the basis states that have returned wait for the others.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["waiting.slq"], [f"w{i}()" for i in range(1, 21)], "waiting", {"SLQ_CHECK": "1"})

    def test_functions_that_hold_quantum_variables(self):
        # In a function that works on a superposition a function that holds
        # quantum variables is a variable of more than one column: made,
        # called, called backwards, handed on, given back, forgotten as
        # another, measured, and printed as a state (see the probe file).
        # Comprehensions whose elements apply gates are calls of such
        # functions, one per component.
        calls = [f"h{i}()" for i in range(1, 15)] + ["v1(3)", "v1(0)", "v2()", "v3()", "v4()", "v5()", "v6()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["closures.slq"], calls, "closures")

    def test_functions_inside_tuples_and_arrays(self):
        # Each place of a tuple or an array holds one function, which the
        # variable, the parameter or the result knows; a function that was
        # called for the only time is printed without what the call used up.
        calls = [f"p{i}()" for i in range(1, 7)] + ["p7(3)"] + [f"p{i}()" for i in range(8, 15)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["places.slq"], calls, "places")

    def test_what_computing_a_function_does(self):
        # A function that holds nothing is known without computing it, and
        # so is a value of the type 𝟙; what computing them prints, and that
        # it can fail, was left out where they were only called or handed on.
        calls = [f"n{i}()" for i in range(1, 6)] + ["n6(true)", "n6(false)"] + [f"n{i}()" for i in range(7, 12)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["unused.slq"], calls, "unused")
        differential.compare_failures(self, self.tools, PROBES, "unused.slq", [("n12()", "assertion failure"), ("n13()", "assertion failure")])

    def test_functions_of_the_prelude_as_values(self):
        calls = [f"m{i}()" for i in range(1, 8)] + ["m8(2)", "m8(0)", "m9(2)", "m10(2)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["preludevalues.slq"], calls, "preludevalues")

    def test_functions_that_change_places(self):
        # `(a[0],a[1]):=(a[1],a[0])` of an array of functions gave the array
        # one of them twice: every component that the statement writes moved
        # the variable again.
        calls = ["x1()", "x2()", "x3()", "x4()", "x5(4)", "x6(true)", "x6(false)", "x7(3)", "x8()", "x9(4)", "x10(5)", "x11()", "x12()",
                 "y1()", "y2()", "y3()", "y4(3)", "y5()", "y6(true)", "y6(false)", "y7()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["moved.slq"], calls, "moved")

    def test_blocks_start_with_the_variables_as_they_were(self):
        # In an `else` block, `t[1]=-1` made the other component of `t` 0
        # where the block before had given `t[0]` a value of another type.
        both = ["0", "1"]
        pairs = [f"{b},{c}" for b in both for c in both]
        calls = [f"a1({b})" for b in both] + [f"a2({b})" for b in both] + [f"a3({p})" for p in pairs] + [f"a4({p})" for p in pairs] \
            + ["a5(0)", "a5(3)"] + [f"{f}({b})" for f in ("f1", "f2", "f4", "f5", "f6") for b in both] + [f"f3({p})" for p in pairs] \
            + ["f7()", "g1()", "g2()", "g3()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["turns.slq"], calls, "turns")

    def test_classical_updates_beside_quantum_ones(self):
        calls = ["b1()", "b2()", "b3(3)", "b4(3)", "b5(3)", "b6(3)", "b7(5)", "b8()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["beside.slq"], calls, "beside")
        index = "index out of bounds"
        differential.compare_failures(self, self.tools, PROBES, "beside.slq", [("b7(1)", "assertion failure"), ("b9()", index), ("b10()", index), ("b11()", index)])

    def test_values_that_are_one_of_several_functions(self):
        # A function that a condition picks, that one of two returns gives,
        # that a variable holds after a block or a loop changed it, that is a
        # component of an array or a tuple beside other functions. Loops that
        # give a variable another function than it had were translated wrongly
        # before these were probes (r4 and r8 to r13, d3, k1, k2), and so were
        # conditions inside conditions (m1, m2).
        calls = ["r1(true)", "r1(false)", "r2(true)", "r2(false)", "r3(true)", "r3(false)", "r4(0)", "r4(2)", "r5(true)", "r6(false)",
                 "r7(true)", "r7(false)", "r8(0)", "r8(1)", "r8(2)", "r8(3)", "r9(0)", "r9(2)", "r10(0)", "r10(3)", "r11(0)", "r11(2)",
                 "r12(0)", "r12(1)", "r12(2)", "r12(3)", "r13(0)", "r13(3)", "w1(3)", "w1(0)", "w2(3)", "w3(3)", "w3(0)", "w4(true)",
                 "w4(false)", "d1(3)", "d1(0)", "d2(1)", "d2(4)", "d3(1)", "d3(3)", "d4(1)", "d4(3)",
                 "b1(true)", "b1(false)", "b2(true)", "b2(false)", "b3(1)", "b3(0)", "b4(2)", "b4(0)", "b5(0)", "b5(3)", "b6(3)", "b7(1)",
                 "b8(true)", "b8(false)", "b9(true)", "b9(false)", "b10(1)", "b11(true)", "b11(false)", "b12(1)", "b13(1)",
                 "c1(1)", "c2(1)", "c2(0)", "c3(1)", "c3(0)", "c4(true)", "c4(false)", "c5(2)", "c5(0)", "c7(1)", "c7(0)",
                 "m1(false,true)", "m1(true,true)", "m1(false,false)", "m2(true,true)", "m2(false,true)",
                 "k1(0)", "k1(1)", "k1(3)", "k2(0)", "k2(2)", "k3(0)", "k3(1)", "k3(3)", "k4(0)", "k4(3)", "k5(0)", "k5(4)"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["several.slq"], calls, "several")
        # In a function that works on a superposition: gates, functions
        # without gates and functions with gates, picked by what is classical.
        calls = ["g1(0)", "g1(1)", "g2(0)", "g2(1)", "g2(2)", "g2(3)", "g3(2)", "g4(1)", "g4(3)", "g5(true)", "g5(false)", "g7(2)", "g7(4)",
                 # (run backwards: each function that the value can be, run backwards)
                 "rv1(true)", "rv1(false)", "rv2(true)", "rv2(false)", "rv3(2)", "rv3(3)", "rv4(true)", "rv4(false)"] \
            + [f"{f}({c},{i})" for f in ("h1", "h2") for c in ("true", "false") for i in (0, 1)] \
            + [f"{f}({i})" for f in ("h3", "h4", "h5", "h7") for i in (0, 1)] + ["h6()"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["pickgates.slq"], calls, "pickgates")
        # A transform that loops put together from functions, each round
        # around what the round before made.
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["composed.slq"], ["run(1)", "run(5)"], "composed")

    def test_the_type_without_values(self):
        # ⊥: expressions that fail or do not end. Where the program does not
        # get to them, they only have to be translated; where it does, the
        # error is the simulator's, with its place.
        calls = ["n1(false)", "n2(false,(1,0))", "n3(false,H(0:𝔹))", "n4(false)", "n5(false)", "n6()", "n7([])", "n8(false)",
                 "n9(false)", "n10(true)", "n11(false)", "n12(true)", "n13(true)", "n14(false)", "n15(true)", "n16(true)", "c1([]:!ℕ^0)", "c4([])"]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["never.slq"], calls, "never")
        import subprocess
        for call in ["n1(true)", "n2(true,(1,0))", "n3(true,H(0:𝔹))", "n4(true)", "n5(true)", "n8(true)", "n9(true)", "n10(false)", "n11(true)", "n12(false)",
                     "n13(false)", "n14(true)", "n15(false)", "n16(false)", "n17()", "n18()", "n19(0)",
                     "c1([1,2])", "c2(3:uint[4])", "c3(3:uint[4])", "c4([2])", "c5()", "c6()", "c7()", "c8()", "c9()"]:
            with self.subTest(call=call):
                reference, ours = [subprocess.run([tool, f"--run={call}", "never.slq"], cwd=PROBES, text=True, stdout=subprocess.PIPE,
                                                  stderr=subprocess.PIPE, timeout=300, check=False) for tool in (self.tools.silq, self.tools.slq2d)]
                self.assertIn("error", reference.stderr)
                self.assertEqual((ours.returncode, ours.stdout), (reference.returncode, reference.stdout))
                self.assertEqual(ours.stderr.splitlines()[:3], reference.stderr.splitlines()[:3])

    def test_classical_variables_that_become_quantum(self):
        # `x` counts from `x⊕=y` on: a gate on `y` after it must not add up what differs in `x`.
        calls = [f"b{k}()" for k in range(1, 30)]
        for settings in ({}, {"SLQ_CHECK": "1", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
            with self.subTest(settings=settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["becomes.slq"], calls, "becomes", settings)

    def test_what_random_changes_found(self):
        pattern, reversed_, zero, index = ("length mismatch for pattern matching against array", "length mismatch in reversed function call", "division by zero",
                                           "index out of bounds")
        self.superposed("changes.slq", ["r3()", "r6()", "m8()", "m10()", "m11()", *(f"t{k}()" for k in range(1, 26)), *(f"k{k}()" for k in range(1, 6)),
                                        *(f"l{k}()" for k in range(1, 29))], "changes")
        differential.compare_failures(self, self.tools, PROBES, "changes.slq", [
            *((f"w{k}()", "slice upper bound exceeds array length" if k == 10 else index) for k in range(1, 14)),
            *((f"p{k}()", pattern) for k in range(1, 17)),
            *((f"r{k}()", reversed_) for k in (1, 2, 5)), ("r4()", "bad forget"), ("q1()", "bad forget"),
            *((f"m{k}()", zero) for k in (1, 2, 3, 4, 5, 6, 7, 9, 12, 13)),
            *((f"i{k}()", index) for k in range(1, 29)),
            *((f"c{k}()", "length mismatch for conversion to tuple") for k in range(1, 6)),
            *((f"v{k}()", f"cannot convert `{was}` to `⊥`") for k, was in enumerate(("𝔹^1", "𝔹^1", "𝔹^4", "uint[2]", "uint[2]", "𝔹^2"), 1)),
            ("b1()", "result of sub is negative"), ("b2()", "length mismatch for conversion to vector")])

    def test_sizes_of_types(self):
        # Sizes are computed where the interpreter computes them: `[i for i in 4..n]` with n=3 fails where it is returned, given to a
        # generic function or the value of a conditional, and not where it is only assigned. And a value that is handed over as a
        # whole has the length that `coerce` says.
        negative = [*range(1, 5), 7, 8, 9, *range(14, 17), *range(18, 26), 29, 30, 34, 38, 40, 41, 42, 45, 47, 51, 52, 54, 56, 57]
        other = [5, 7, 9, 10, 13, 15, 16, 17, 20, 21, 22, *range(35, 41)]
        self.superposed("typesizes.slq", [*(f"s{k}()" for k in range(1, 58) if k not in negative), *(f"l{k}()" for k in range(1, 41) if k not in other),
                                      *(f"u{k}()" for k in range(1, 7)), *(f"n{k}()" for k in range(5, 9))], "typesizes")
        differential.compare_failures(self, self.tools, PROBES, "typesizes.slq", [
            *((f"s{k}()", "result of sub is negative") for k in negative), *((f"l{k}()", "length mismatch for conversion to vector") for k in other),
            *((f"n{k}()", "index out of bounds") for k in range(1, 5))])

    def test_random_components_match_the_interpreter(self):
        import random_components
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in (1, 2, 3):
            with self.subTest(batch=number):
                self.assertEqual(random_components.compare(silq, slq2d, number)[0], [])

    def test_what_the_other_block_starts_with(self):
        # Numbers and arrays that the first block of a quantum condition changes are what they were for the second one.
        self.superposed("otherblock.slq", ["b1(H(0:𝔹),3)", "b2(H(0:𝔹),0:𝔹,3)", "b3(H(0:𝔹),2)", "b4(H(0:𝔹),2)", "b5(H(0:𝔹),H(0:𝔹),1)", "b6(H(0:𝔹),H(0:𝔹))",
                                          "b7(H(0:𝔹),bits(),2)", "b8(H(0:𝔹),2)", "c1(H(0:𝔹),H(0:𝔹),bits(),2)", *(f"c{k}(H(0:𝔹),H(0:𝔹),3)" for k in (2, 3, 4)),
                                          "d1()", *(f"d{k}([2,7]:!ℕ[])" for k in (2, 3, 4)), "d5([[1,2],[0]]:!ℕ[][])"], "otherblock")

    def test_what_the_rounds_inside_of_a_condition_compute(self):
        # Powers, places and numbers in the rounds of a loop inside of a quantum condition; numbers that a block changes as others.
        self.superposed("ownrounds.slq", ["d1()", "d2(3)", *(f"d{k}()" for k in range(3, 10)), *(f"e{k}()" for k in range(1, 7))], "ownrounds")

    def test_components_that_get_other_types_in_a_condition(self):
        # `t:=(0,3); if b { t[0]=3; t[1]=0; … }`: the variable is laid out in another way for the rows of the block.
        self.superposed("othertypes.slq", [*(f"g{k}()" for k in range(1, 29)), *(f"g{k}(2)" for k in range(29, 52)), *(f"g{k}(1)" for k in range(29, 38)),
                                          *(f"k{k}()" for k in range(1, 7)), "k7(2)", "k8(2)", "k9(2)", "k9(1)"], "othertypes")

    def test_what_each_basis_state_changes_in_a_block(self):
        # `if c { if n=2 { w~=[3]; } … }`: the array of the function is what it was for the next row, and for the next block.
        self.superposed("growing.slq", [f"a{k}()" for k in range(1, 43)], "growing")

    def test_random_blocks_that_change_numbers(self):
        # Programs that tests/random_blocks.py makes up.
        import random_blocks
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 13):
            with self.subTest(program=number):
                wrong, refused = random_blocks.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_loops_inside_of_conditions(self):
        # Their rounds go over the rows one after the other: the powers and the numbers of each round are computed before.
        self.superposed("loopsinside.slq", [*(f"a{k}(3)" for k in range(1, 7)), "a7(0)", "a8(2)", "a8(0)"], "loopsinside")

    def test_what_nothing_has_after_a_condition(self):
        h = "H(0:𝔹)"
        self.superposed("nolonger.slq", [f"n1({h},{h},{h})", f"n2({h},{h})", f"n3({h},{h})", f"n4({h},{h},{h})", f"n5({h},{h})", f"n6({h},{h},{h})", f"n7({h},{h},{h})", f"n8({h},{h},{h})",
                                         f"n9({h},{h},{h},1)", f"n9({h},{h},{h},2)"], "nolonger")

    def test_conditions_that_their_blocks_use_up(self):
        one, two = "H(0:𝔹)", "H(0:𝔹),rotY(1,0:𝔹)"
        self.superposed("usedup.slq", [f"u1({one})", f"u2({one})", *(f"u{k}({two})" for k in range(3, 13))], "usedup")

    def test_random_conditions_that_their_blocks_use_up(self):
        import random_consumed
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 9):
            with self.subTest(program=number):
                wrong, refused = random_consumed.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_functions_that_hold_what_they_replace(self):
        calls = [f"h{k}({n})" for k in range(1, 6) for n in (0, 1, 3)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["holding.slq"], calls, "holding")

    def test_types_that_ask_something(self):
        # `y:if x then !ℕ else !ℕ^2`, for an `x` that the function is called with as a constant, and for one that is found while it runs.
        bits = ["true", "false", "measure(1:𝔹)", "measure(0:𝔹)"]
        calls = [f"a{k}({x})" for k in (1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 26, 27, 28) for x in bits]
        calls += [f"a3({x},3)" for x in bits] + [f"a{k}({x},{y})" for k in (5, 21, 22) for x in bits for y in bits]
        calls += [f"a{k}({n})" for k in (16, 17, 24, 25) for n in (0, 1, 2, 4, "2·(measure(1:𝔹) as !ℕ)", "3·(measure(0:𝔹) as !ℕ)", "(measure(1:𝔹) as !ℕ)")]
        calls += ["a23(true)", "a23(measure(1:𝔹))"]
        calls += [f"c{k}({x})" for k in range(1, 25) if k not in (13, 14, 19, 20) for x in bits] + [f"c{k}({x},{y})" for k in (19, 20) for x in bits for y in bits]
        calls += [f"c{k}({n})" for k in (13, 14) for n in (1, 3, 5, "3·(measure(1:𝔹) as !ℕ)", "3·(measure(0:𝔹) as !ℕ)")]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["asking.slq"], calls, "asking")
        differential.compare_failures(self, self.tools, PROBES, "asking.slq", [("a23(measure(0:𝔹))", "assertion failure")])
        self.superposed("askingqubits.slq", [*(f"b{k}({x})" for k in (1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13) for x in bits), *(f"b5({x},1:𝔹)" for x in bits)], "askingqubits")

    def test_random_types_that_ask_something(self):
        import random_asking
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 13):
            with self.subTest(program=number):
                wrong, refused = random_asking.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_random_changes_match_the_interpreter(self):
        import random_changes
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        suite = Path(silq).parent / "test"
        if not suite.is_dir():
            self.skipTest(f"no test suite beside the Silq interpreter ({suite})")
        # (The sixth has a `dump()` in a function that is called for an argument of one that runs backwards, whose other argument is in the
        # state here already, see the README.)
        self.assertEqual(random_changes.campaign(silq, slq2d, suite, [k for k in range(1, 22) if k != 6])[1], [])

    def test_random_conditions_match_the_interpreter(self):
        # Programs that tests/random_conditions.py makes up: conditions on
        # qubits, on components and on an integer around gates, calls and
        # loops, with an array of qubits that grows and a pair among the
        # variables. Each prints a whole state, which has to be the simulator's to
        # the last character; and the runtime checks itself on the way
        # (SLQ_CHECK: the rows are in the order that it takes them to be in).
        import os
        import subprocess
        import random_conditions
        for number in range(1, 13):
            with self.subTest(program=number):
                path = self.work / f"conditions{number}.slq"
                path.write_text(random_conditions.program(number), encoding="utf-8")
                reference = subprocess.run([self.tools.silq, "--run", str(path)], text=True, stdout=subprocess.PIPE,
                                           stderr=subprocess.PIPE, timeout=300, check=False)
                ours = subprocess.run([self.tools.slq2d, "--dflags=-O0", "--run", str(path)], text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, timeout=300, check=False, env={**os.environ, "SLQ_CHECK": "1"})
                self.assertEqual(reference.returncode, 0, reference.stderr)
                self.assertEqual((ours.returncode, ours.stdout, ours.stderr), (reference.returncode, reference.stdout, reference.stderr))

    def test_components_of_arrays_in_place(self):
        # Statements that read and write single components, where these are in the rows; and with arrays as values of each row.
        text = (PROBES / "inplace.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-egh]\d)\(\)", text)] + ["c7(3)", "h4(1)", "h5(0)", "h6(1)"]
        self.assertGreater(len(calls), 20)
        for ways in ({}, {"SLQ2D_COMPONENTS": "0"}):
            with self.subTest(ways=ways), mock.patch.dict(os.environ, ways):
                self.superposed("inplace.slq", calls, "inplace" + "".join(ways))
                differential.compare_failures(self, self.tools, PROBES, "inplace.slq",
                                              [(call, "index out of bounds") for call in ("c7(4)", "c7(9)", *(f"f{k}()" for k in range(1, 8)))])

    def test_arrays_of_many_components(self):
        # Arrays that are a column for each component, as those of a game's level: each statement takes what the components
        # that it has to do with take, however many there are; and what is done to all of them, once for each.
        text = (PROBES / "manycolumns.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-f]\d)\(\)", text)]
        self.assertGreater(len(calls), 20)
        self.superposed("manycolumns.slq", calls, "manycolumns")
        shown = subprocess.run([self.tools.slq2d, "--run=f1()", f"--emit-d={self.work / 'shown.d'}", str(PROBES / "manycolumns.slq")],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
                               env={**os.environ, "SLQ2D_SHOW": "1"})
        self.assertIn("slq_rules", shown.stderr)
        self.assertNotIn("slq_rules (on a superposition)", shown.stderr)
        head = "def main(){ k:=H(0:𝔹); x:=vector(N,0:!int[32]) as int[32]^N; "
        for name, body in {
                "loops": "for i in 0..N{ if k{ x[i]=1:int[32]; } } for i in 0..N{ if k{ x[i]=0:int[32]; } }",
                "swaps": "if k{ x[0]=5:int[32]; } for i in 0..N-1{ (x[i],x[i+1]):=(x[i+1],x[i]); } if k{ x[N-1]-=5; }",
                "copies": "if k{ x[3]=1:int[32]; } y:=dup(x); forget(x=y); x:=y; if k{ x[3]=0:int[32]; }",
                "appends": "y:=[]:𝔹[]; for i in 0..N{ y~=[dup(k)]; } for i in 0..N{ if k{ y[i]:=X(y[i]); } } forget(y=vector(N,0:!𝔹));"}.items():
            with self.subTest(name):
                path = self.work / f"long_{name}.slq"
                path.write_text((head + body + " forget(x=vector(N,0:!int[32])); k:=H(k); return measure(k); }").replace("N", "20000"), encoding="utf-8")
                binary = self.work / f"long_{name}"
                subprocess.run([self.tools.slq2d, "--exe=" + str(binary), str(path)], timeout=300, check=True)
                # (Each takes some hundredths of a second, and took minutes or gigabytes where a statement went over all components.)
                self.assertEqual(subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE, timeout=20, check=True).stdout, "0\n")

    def test_random_statements_on_components_of_arrays(self):
        # Programs that tests/random_arrays.py makes up.
        import random_arrays
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 21):
            with self.subTest(program=number):
                wrong, refused = random_arrays.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_vectors_of_small_numbers(self):
        # Vectors of numbers of a few bits, and of vectors of bits: as words, and with a column for each component.
        text = (PROBES / "smallnumbers.slq").read_text(encoding="utf-8")
        calls = [f"{name}()" for name in re.findall(r"(?m)^def ([a-jl]\d|m[1-6])\(\)", text)] + ["c7(1)", "j8(0)", "j8(1)"]
        self.assertGreater(len(calls), 60)
        for ways in ({}, {"SLQ2D_LANES": "0"}):
            with self.subTest(ways=ways), mock.patch.dict(os.environ, ways):
                self.superposed("smallnumbers.slq", calls, "smallnumbers" + "".join(ways))
                differential.compare_failures(self, self.tools, PROBES, "smallnumbers.slq",
                                              [(f"k{k}()", "index out of bounds") for k in range(1, 8)] + [("c7(3)", "slice upper bound exceeds array length")])
        # (Also where some of the components are classical, or the same in all rows.)
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["smallnumbers.slq"], [f"m{k}()" for k in range(7, 12)], "smalldumps")
        code = self.work / "smallnumbers.d"
        subprocess.run([self.tools.slq2d, "--run=(g6(),j2())", f"--emit-d={code}", str(PROBES / "smallnumbers.slq")], stdout=subprocess.PIPE,
                       timeout=300, check=True)
        translated = code.read_text(encoding="utf-8")
        self.assertIn("(long v_x__l4u2, ", translated)
        # (Two variables that a function gives back are the columns that hold them, though the two are a vector.)
        self.assertIn(" QT_u8_u8_E slq_added(", translated)

    def test_random_statements_on_vectors_of_small_numbers(self):
        # Programs that tests/random_vectors.py makes up.
        import random_vectors
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 21):
            with self.subTest(program=number):
                wrong, refused = random_vectors.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_what_a_function_only_looks_at_is_lent_to_it(self):
        # Without copies of variables, of components, or of tuples that are made of them for a call.
        calls = [f"t{k}()" for k in range(1, 15)]
        self.superposed("lentparts.slq", calls, "lentparts")
        differential.compare_dumps(self, self.tools, self.work, PROBES, ["lentparts.slq"], ["t15()"], "lentpartsdump")
        emitted = subprocess.run([self.tools.slq2d, "--emit-d", f"--run={calls[0]}", *(f"--and-run={call}" for call in calls[1:]), "lentparts.slq"],
                                 cwd=PROBES, text=True, capture_output=True, check=True).stdout
        self.assertNotRegex(emitted[emitted.index("slq__x60_main() {"):], r"qDupAll|qCopyCol")

    def test_qubits_that_nothing_has_asked_for(self):
        # A gate on a bit that is the same in all rows makes no rows until something asks for the bit.
        import os
        import subprocess
        calls = [*(f"t{k}()" for k in range(1, 9)), *(f"m{k}()" for k in range(1, 6)), *(f"f{k}()" for k in range(1, 9)), "g1(5)", "g1(13)", "g2(5)", "g2(13)", "g3(4)", "g4()", "h1()", "h2()", "h3()", "h4()"]
        self.superposed("aside.slq", calls, "aside")
        with mock.patch.dict(os.environ, {"SLQ_ASIDE": "0"}):
            differential.compare_expressions(self, self.tools, self.work, PROBES, ["aside.slq"], calls, "aside0", {})
        for call, rows in {"t2()": 2, "t5()": 1, "m1()": 16384, "g1(13)": 1, "g2(13)": 1}.items():
            with self.subTest(call=call):
                ran = subprocess.run([self.tools.slq2d, f"--run={call}", str(PROBES / "aside.slq")], env={**os.environ, "SLQ_PROFILE": "1"}, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
                self.assertRegex(ran.stderr, rf"largest state {rows} rows")

    def test_qubits_that_nothing_has_asked_for_measured_with_others(self):
        # Whatever they are measured with, both of their values are found.
        outcomes = {"a1()": ["[0,1]", "[1,1]"], "a2()": ["[0,1,0,0]", "[0,1,1,0]", "[1,1,0,0]", "[1,1,1,0]"], "a3()": ["[0,0]", "[0,1]", "[1,0]", "[1,1]"],
                    "a4()": ["(0,[1,0])", "(0,[1,1])", "(1,[1,0])", "(1,[1,1])"], "a5()": ["[1,0]", "[1,1]"], "a6()": ["(0,5)", "(1,5)"],
                    "a7()": ["[1,0,1]", "[1,1,1]"], "a8()": ["[0,1,1]", "[1,1,1]"]}
        for call, found in outcomes.items():
            with self.subTest(call=call):
                ran = subprocess.run([self.tools.slq2d, f"--run={call}", "--repeat=60", "--seed=1", "asidemeasured.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                self.assertEqual(sorted(set(ran.stdout.split())), found)

    def test_a_known_qubit_that_is_turned_while_gates_wait(self):
        # Each of these takes back all that it has done.
        for k in range(1, 8):
            with self.subTest(function=k):
                ran = subprocess.run([self.tools.slq2d, f"--run=t{k}()", "turnedknown.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                self.assertRegex(ran.stdout, r"^ √(1\.0000000|0\.9999999|1\.0000001) · \|\[1(,1){13}\]⟩\s*$")

    def test_a_pass_that_is_done_again_without_the_next_statement(self):
        for call in ("first(7)", "first(9)", "second(7)", "second(9)"):
            with self.subTest(call=call):
                ran = subprocess.run([self.tools.slq2d, f"--run={call}", "lastpass.slq"], cwd=PROBES, text=True, capture_output=True, check=True)
                self.assertRegex(ran.stdout, r"^ √(1\.0000000|0\.9999999|1\.0000001) · \|\(0,0\)⟩\s*$")

    def test_gates_that_wait_in_states_that_are_not_full(self):
        import os
        import subprocess
        calls = ["s1(4)", "s2(4)", *(f"u{k}()" for k in range(1, 13))]
        self.superposed("late.slq", calls, "late")
        for name, settings in {"late1": {"SLQ_LATE": "1", "SLQ_CHECK": "1"}, "late3": {"SLQ_LATE": "1", "SLQ_CHECK": "1", "SLQ_FULL_ROWS": "1"}, "late2": {"SLQ_LATE": "1", "SLQ_ASIDE": "0"}, "late0": {"SLQ_LATE": "0"}}.items():
            with mock.patch.dict(os.environ, settings):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["late.slq"], calls, name, {})
        # (What is measured is one thing or the other: each run gives one of the two states that are left in the simulator, with the sign that it has there.)
        def one(tool, seed, **settings):
            return subprocess.run([tool, "--run=u13()", f"--seed={seed}", str(PROBES / "late.slq")], env={**os.environ, **settings}, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=True).stdout
        left = {one(self.tools.silq, seed) for seed in range(1, 17)}
        self.assertEqual(len(left), 2)
        for settings in ({}, {"SLQ_LATE": "1"}, {"SLQ_LATE": "1", "SLQ_CHECK": "1", "SLQ_FULL_ROWS": "1", "SLQ_PASS_BITS": "14"}, {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "2", "SLQ_PASS_BITS": "3", "SLQ_HOLES": "64"}):
            with self.subTest(settings=settings):
                self.assertLessEqual({one(self.tools.slq2d, seed, **settings) for seed in range(1, 9)}, left)
        # (Simon's problem on n qubits never has more rows than the function has values: with every gate at once it would have 2ⁿ times as many.)
        for call in ("s1(14)", "s2(14)"):
            with self.subTest(call=call):
                ran = subprocess.run([self.tools.slq2d, f"--run={call}", str(PROBES / "late.slq")], env={**os.environ, "SLQ_PROFILE": "1"}, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
                self.assertEqual((ran.returncode, ran.stdout.strip()), (0, "0"))
                self.assertLessEqual(int(re.search(r"largest state (\d+) rows", ran.stderr)[1]), 1 << 14)

    def test_random_programs_whose_gates_wait(self):
        # Programs that tests/random_late.py makes up.
        import random_late
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in [*range(1, 9), 1179, 1227, 1250]:
            with self.subTest(program=number):
                wrong, refused = random_late.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_every_digit_of_small_states(self):
        # Programs that tests/random_digits.py makes up: in a state of fewer than 4,096 rows, every amplitude is what the simulator computes.
        import random_digits
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        self.assertEqual(random_digits.compare(silq, slq2d, list(range(1, 61))), [])

    def test_functions_of_gates(self):
        calls = [*(f"t{k}()" for k in range(1, 8)), *(f"g{k}()" for k in range(1, 6)), *(f"v{k}()" for k in range(1, 7)), *(f"e{k}(1,0)" for k in (1, 2, 3, 4, 5, 7, 8, 9)), "e6(0,1)"]
        self.superposed("gatefunctions.slq", calls, "gatefunctions")
        # (A component that there is not is the fault of the call, at the place where the simulator says that it is.)
        for call in [*(f"e{k}({i},{j})" for k in range(1, 6) for i, j in ((4, 1), (0, 3), (4, 3))), "e6(0,2)", "e6(2,3)", "e6(5,6)",
                     *(f"e{k}({i},{j})" for k in (7, 8) for i, j in ((5, 1), (0, 6), (4, 3))), *(f"e9({i},{j})" for i, j in ((3, 1), (0, 2), (3, 2), (2, 1), (2, 0)))]:
            with self.subTest(call=call):
                said = [subprocess.run([tool, f"--run={call}", str(PROBES / "gatefunctions.slq")], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                       timeout=300, check=False) for tool in (self.tools.silq, self.tools.slq2d)]
                self.assertEqual((said[0].returncode != 0, said[0].stdout, said[0].stderr), (said[1].returncode != 0, said[1].stdout, said[1].stderr))
        # (None of them is called for a component, and nothing is taken out of a variable for it.)
        emitted = subprocess.run([self.tools.slq2d, "--emit-d", "--run=t1()", "--and-run=t2()", "--and-run=t3()", "gatefunctions.slq"],
                                 cwd=PROBES, text=True, capture_output=True, check=True).stdout
        self.assertNotRegex(emitted, r"slq_(T|S|r|back|both|cphase|is|among)\(")

    def test_random_functions_of_gates(self):
        # Programs that tests/random_phases.py makes up.
        import random_phases
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 13):
            with self.subTest(program=number):
                wrong, refused = random_phases.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_what_changes_often_counts_least(self):
        # The order of the columns by which the rows are sorted, as the trace of the runtime has it.
        import os
        import subprocess
        self.superposed("stirred.slq", ["s1()", "s2()"], "stirred")
        for call, orders in {"s1()": ["0 1 2", "1 2 0"], "s2()": ["0 1 2"]}.items():
            with self.subTest(call=call):
                ran = subprocess.run([self.tools.slq2d, f"--run={call}", str(PROBES / "stirred.slq")], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                     timeout=300, check=False, env={**os.environ, "SLQ_FULL_ROWS": "0", "SLQ_CHECK": "2"})
                self.assertEqual(ran.returncode, 0, ran.stderr[-2000:])
                self.assertEqual(sorted(set(re.findall(r"the runs in order: .* key ([\d ]+), out", ran.stderr))), orders)

    def test_random_programs_that_ask_late(self):
        # Programs that tests/random_asides.py makes up.
        import random_asides
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number, large in [*((k, False) for k in range(1, 13)), (18, False), (310, False), (1, True), (2, True), (3, True)]:
            with self.subTest(program=number, large=large):
                wrong, refused = random_asides.compare(silq, slq2d, number, large)
                self.assertTrue(refused or not wrong, wrong)

    def test_random_functions_that_look_at_what_they_are_lent(self):
        # Programs that tests/random_lending.py makes up.
        import random_lending
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 17):
            with self.subTest(program=number):
                wrong, refused = random_lending.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_random_widths_that_are_computed(self):
        # Programs that tests/random_sizes.py makes up.
        import random_sizes
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 9):
            with self.subTest(program=number):
                wrong, refused = random_sizes.compare(silq, slq2d, number)
                self.assertTrue(refused or not wrong, wrong)

    def test_random_circuits_have_the_same_amplitudes(self):
        # Circuits that tests/random_circuits.py makes up: whatever waits, on one thread or several, they are those of the
        # simulator, or, in larger states, those when every gate is done at once.
        import random_circuits
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number, qubits in [(1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (90003, 6), (1, 13), (1, 16), (2, 16)]:
            with self.subTest(batch=number, qubits=qubits):
                self.assertEqual(random_circuits.compare(silq, slq2d, number, qubits), [])

    def test_random_failures_come_in_the_same_order(self):
        # Programs that tests/random_failures.py makes up, in which some basis states fail in one place and some in another.
        import random_failures
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(20, 32):
            with self.subTest(program=number):
                verdict, note = random_failures.compare(silq, slq2d, number, self.work)
                self.assertNotEqual(verdict, "different", note)

    def test_random_walks_have_the_same_amplitudes(self):
        # Walks that tests/random_walks.py makes up: statements that move the rows of a full state, or of one that is nearly full.
        import random_walks
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number, size in [(1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (1, 16), (2, 16)]:
            with self.subTest(program=number, size=size):
                self.assertEqual(random_walks.compare(silq, slq2d, number, size)[0], [])

    def test_random_temporaries_match_the_interpreter(self):
        # Programs that tests/random_temporaries.py makes up: variables made from registers in superposition and taken back.
        import random_temporaries
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 13):
            with self.subTest(program=number):
                verdict, note = random_temporaries.compare(silq, slq2d, number, self.work)
                self.assertNotEqual(verdict, "different", note)

    def test_random_reflections_have_the_same_amplitudes(self):
        # Rounds of Grover's search and the like that tests/random_reflections.py makes up: whatever waits, on one thread
        # or several, they are those when every gate is done at once, and the first of each batch is the simulator's.
        import random_reflections
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in range(1, 4):
            with self.subTest(batch=number):
                self.assertEqual(random_reflections.compare(silq, slq2d, number), [])

    def test_random_measurements_match_the_interpreter(self):
        # Programs that tests/random_measurements.py makes up: whatever was measured, the state that is left is the simulator's.
        from unittest import mock
        import random_measurements
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        with mock.patch.dict(os.environ, {"SLQ_CHECK": "1"}):
            for number in range(1, 13):
                with self.subTest(program=number):
                    wrong, both = random_measurements.compare(silq, slq2d, number)
                    self.assertEqual(wrong, [])
                    self.assertGreater(both, 0)

    def test_random_programs_match_the_interpreter(self):
        # Functions that tests/random_programs.py makes up, out of much of the
        # language: what they print, and what the ones that fail say.
        import collections
        import contextlib
        import io
        import random_programs
        said, tally = io.StringIO(), collections.Counter()
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        with contextlib.redirect_stdout(said):
            # (Up to 9999, and from each round number on: more of the language each time, see there.)
            for number in [*range(1, 5), 10001, 10006, 20002, 20010, 20018, 30016, 30020, 40131, 50005, 50006, 50016, 60000, 60004, 60009, 65000, 65001, 70000, 70001, 70002, 80000, 80001, 85000, 85001, 90000, 90001,
                           100001, 110006, 120010, 130106, 140131, 150005]:
                random_programs.compare(silq, slq2d, number, None, tally)
        self.assertEqual([tally[what] for what in ("different", "refused", "frontend trouble")], [0, 0, 0], said.getvalue())
        self.assertGreater(tally["identical"], 320)

    def test_parallel_paths_give_the_same_states(self):
        # Force every loop and every pairing onto the thread pool, with states
        # of a handful of rows, and with a million rows at the default settings.
        import os
        import subprocess
        calls = [f"s{number}()" for number in range(1, 47)]
        binary = differential.build_expressions(self.tools, self.work, PROBES, ["quantum.slq"], calls, "quantum-parallel")
        def run(**settings):
            ran = subprocess.run(
                [str(binary)], env={**os.environ, **settings}, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
            )
            self.assertEqual(ran.returncode, 0, ran.stderr)
            return ran.stdout
        plain = run(SLQ_THREADS="1")
        for threads in ("2", "5"):
            for sort in ("bucket", "fused"):
                with self.subTest(threads=threads, sort=sort):
                    self.assertEqual(run(SLQ_THREADS=threads, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort), plain)
        # States of more than two rows through the buckets of the sort, which
        # the default keeps for states beyond 4,096 rows: so the handful of
        # rows of every probe meets the gate that is applied in the sort.
        for threads in ("1", "3"):
            for settings in ({}, {"SLQ_SORT": "fused"}, {"SLQ_STREAM": "1"}):
                with self.subTest(threads=threads, buckets="always", **settings):
                    self.assertEqual(run(SLQ_THREADS=threads, SLQ_PARALLEL_ROWS="1", SLQ_BUCKET_ROWS="2", **settings), plain)
        large = differential.build(self.tools, self.work, PROBES, "large.slq", ["roundTrip", "ghz", "parity"], "large")
        for threads, sort, stream in (("1", "bucket", "0"), ("3", "bucket", "0"), ("3", "bucket", "1")):
            with self.subTest(threads=threads, sort=sort, stream=stream, rows="2^20"):
                ran = subprocess.run(
                    [str(large)], env={**os.environ, "SLQ_THREADS": threads, "SLQ_SORT": sort, "SLQ_STREAM": stream}, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False,
                )
                self.assertEqual((ran.returncode, ran.stdout), (0, "0\n0\n0\n"), ran.stderr)

    def test_threads_on_blocks_of_rows_and_with_memory_of_their_own(self):
        # Blocks of a run that a statement put out of order are sorted side by side, one by each thread; variables that are measured
        # as they are, all of their columns at once; and what a row makes, arrays and integers of many words, lies in memory that
        # its thread has for itself.
        import os
        import subprocess
        threads = {"SLQ_CHECK": "1", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"}
        calls = ["turned(3,4,3)", "exchanged(2,4,3)", "shuffled(2,3,3)", "uneven(4)", "copies()", "coins()", "coin()", "grown(3)", "signs()", "wide()", "residue()",
                 "nothing()", "rest()", "appended(5)", "around(5)", "handedOver(4)", "both(4)", "summed(5)", "many(2)", "squared(4)", "lists(4)", "nested(5)"]
        for tag, settings in (("besides", {}), ("besides-rows", {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "0"}), ("besides-threads", {**threads, "SLQ_FULL_ROWS": "0"}),
                              ("besides-full", {**threads, "SLQ_FULL_ROWS": "4", "SLQ_SORT": "fused"}), ("besides-stay", {"SLQ_THREADS": "4", "SLQ_PARALLEL_ROWS": "2", "SLQ_PIN": "2"})):
            with self.subTest(tag):
                differential.compare_expressions(self, self.tools, self.work, PROBES, ["besides.slq"], calls, tag, settings)
        # Blocks of 2^13 rows, 64 of them, and of 2^15: the same row is picked whatever the number of threads.
        binary = differential.build_expressions(self.tools, self.work, PROBES, ["besides.slq"], ["large(6,13,2)", "large(3,15,2)"], "besides-large")
        said = set()
        for number, settings in (("1", {}), ("3", {}), ("3", {"SLQ_BUCKET_ROWS": "4096"}), ("5", {"SLQ_BUCKET_ROWS": "1000", "SLQ_SORT": "fused"})):
            ran = subprocess.run([str(binary), "--seed=5"], env={**os.environ, "SLQ_FULL_ROWS": "0", "SLQ_THREADS": number, **settings}, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
            self.assertEqual(ran.returncode, 0, ran.stderr)
            said.add(ran.stdout)
        self.assertEqual(len(said), 1, said)

    def test_a_fault_inside_a_shared_loop_ends_the_program(self):
        # One row divides by zero in a statement per row. The piece that meets
        # it runs on whichever thread; the error has to reach the thread that
        # started the loop, and the program has to end as it does on one.
        import os
        import subprocess
        source = self.work / "divide.slq"
        source.write_text("def d(){ k:=0:uint[4]; k[0]:=H(k[0]); y:=5:uint[4]; z:=y div k; return (k,y,z); }\n")
        binary = self.work / "divide"
        built = subprocess.run([self.tools.slq2d, f"--exe={binary}", "--run=d()", str(source)], text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for threads in ("1", "2", "5"):
            with self.subTest(threads=threads):
                for _ in range(20):
                    ran = subprocess.run([str(binary)], env={**os.environ, "SLQ_THREADS": threads, "SLQ_PARALLEL_ROWS": "1"},
                                         text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60, check=False)
                    self.assertEqual((ran.returncode, ran.stdout), (1, ""), ran.stderr)
                    self.assertIn("division by zero", ran.stderr)

    def test_superposition_code_that_was_miscompiled_once(self):
        # Each of these was accepted and miscompiled at some point while the
        # branch mode was written, then refused, and is translated now.
        texts = {
            "early": ("def f(const x:𝔹){ y:=H(1:𝔹); for i in 0..2 { if x { return y; } y:=X(y); } return y; }\n"
                      "def early(){ x:=H(0:𝔹); y:=f(x); return (x,y); }\n"),
            "held": ("def either(c:!𝔹){ x:=0:𝔹; y:=H(0:𝔹); f:=if c then ((a:𝔹)⇒CNOT(y,a)) else ((a:𝔹)⇒X(a)); x:=f(x); return (x,y); }\n"
                     "def held()⇒either(true);\n"),
        }
        for entry, text in texts.items():
            with self.subTest(entry=entry):
                (self.work / f"{entry}.slq").write_text(text, encoding="utf-8")
                differential.compare_expressions(self, self.tools, self.work, self.work, [f"{entry}.slq"], [f"{entry}()"], entry, {"SLQ_CHECK": "1"})


if __name__ == "__main__":
    unittest.main()
