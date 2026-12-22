"""Differential tests of slq2d against the Silq interpreter on small probes."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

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
                  ("big", "rational", "real_", "modular", "convert", "kinds", "widen")]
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
            for sort in ("bucket", "quick", "fused"):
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
                self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="1", SLQ_PIN="1"), results)
                self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="1", SLQ_PIN="2"), results)
                self.assertEqual(run(threads, SLQ_PARALLEL_ROWS="2000"), results)
        # The build that bench/order.py times: no bounds checks, no assertions,
        # the instructions of this processor. It must do what the checked one does.
        checked, binary = binary, self.work / "order-fast"
        built = subprocess.run([self.tools.slq2d, "--fast", f"--exe={binary}", f"--run-on=({modulus},{base})", str(bench)],
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False)
        self.assertEqual(built.returncode, 0, built.stderr)
        for sort in ("bucket", "quick", "fused"):
            with self.subTest(build="fast", sort=sort):
                self.assertEqual(run(1, SLQ_SORT=sort), results)
                self.assertEqual(run(3, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort, SLQ_STREAM="1"), results)

    def test_superpositions_match_the_interpreter(self):
        calls = [f"s{number}()" for number in range(1, 41)]
        differential.compare_expressions(self, self.tools, self.work, PROBES, ["quantum.slq"], calls, "quantum")

    def test_parallel_paths_give_the_same_states(self):
        # Force every loop and every pairing onto the thread pool, with states
        # of a handful of rows, and with a million rows at the default settings.
        import os
        import subprocess
        calls = [f"s{number}()" for number in range(1, 41)]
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
            for sort in ("bucket", "quick", "fused"):
                with self.subTest(threads=threads, sort=sort):
                    self.assertEqual(run(SLQ_THREADS=threads, SLQ_PARALLEL_ROWS="1", SLQ_SORT=sort), plain)
        large = differential.build(self.tools, self.work, PROBES, "large.slq", ["roundTrip", "ghz", "parity"], "large")
        for threads, sort, stream in (("1", "bucket", "0"), ("3", "bucket", "0"), ("1", "quick", "0"), ("3", "quick", "0"),
                                      ("3", "bucket", "1")):
            with self.subTest(threads=threads, sort=sort, stream=stream, rows="2^20"):
                ran = subprocess.run(
                    [str(large)], env={**os.environ, "SLQ_THREADS": threads, "SLQ_SORT": sort, "SLQ_STREAM": stream}, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False,
                )
                self.assertEqual((ran.returncode, ran.stdout), (0, "0\n0\n0\n"), ran.stderr)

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

    def test_unsupported_superposition_code_is_rejected_not_miscompiled(self):
        # What the branch mode cannot translate yet must be refused: each of
        # these was accepted and miscompiled at some point while it was written.
        cases = {
            "early": ("def f(const x:𝔹){ y:=H(1:𝔹); if x { return y; } else { return X(y); } }\n"
                      "def early(){ x:=H(0:𝔹); y:=f(x); return (x,y); }\n", "return under a quantum condition"),
            "promote": ("def promote(){ x:=H(0:𝔹); if x { y:=0:!𝔹; } else { y:=1:!𝔹; } return (x,y); }\n",
                        "that a quantum condition turns quantum"),
            "retype": ("def g(x:!𝔹^2,i:!ℕ){ x[i]:=H(x[i]); return x; }\n"
                       "def retype(){ x:=vector(2,0); x:=g(x,0); return x; }\n", "component write turns quantum"),
            "array_": ("def array_(){ x:=array(2,0:𝔹); x[0]:=H(x[0]); return x; }\n", "quantum array"),
            "undo": ("def undo(){ x:=H(0:𝔹); with { w:=dup(x); } do { x:=H(x); } return x; }\n", "assignment target"),
        }
        for entry, (text, reason) in cases.items():
            with self.subTest(entry=entry):
                (self.work / f"{entry}.slq").write_text(text, encoding="utf-8")
                with self.assertRaisesRegex(AssertionError, "unsupported.*" + reason):
                    differential.build(self.tools, self.work, self.work, f"{entry}.slq", [entry], f"reject-{entry}")


if __name__ == "__main__":
    unittest.main()
