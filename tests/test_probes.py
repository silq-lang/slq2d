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
    "wide.slq": (["u2"], []),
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
                  ("lit", "cat", "app", "idx", "glob", "wh", "rp", "flip", "cn", "nsub", "eq", "pass")]
        for number, (source, expression) in enumerate(cases):
            with self.subTest(source=source, expression=expression):
                reference = differential.interpret_expression(self.tools, PROBES, [source], expression)
                self.assertNotIn("error", reference)
                ran = differential.run_binary(
                    differential.build_expression(self.tools, self.work, PROBES, [source], expression, f"run-{number}")
                )
                self.assertEqual(ran.returncode, 0, ran.stderr)
                self.assertEqual(ran.stdout, reference)

    def test_unbounded_overflow_fails_instead_of_wrapping(self):
        # ℕ and ℤ are unbounded in Silq but live in a 64-bit long here: a value
        # that does not fit must stop the program, never wrap silently.
        self.assertEqual(differential.interpret(self.tools, PROBES, "wide.slq", "u1").strip(), "100000000000000000000")
        ran = differential.run_binary(differential.build(self.tools, self.work, PROBES, "wide.slq", ["u1"], "wide-u1"))
        self.assertNotEqual(ran.returncode, 0)
        self.assertIn("overflow in unbounded integer arithmetic", ran.stderr)
        self.assertEqual(ran.stdout, "")

    def test_gates_are_rejected_not_miscompiled(self):
        # Only operations that map basis values to basis values are translated
        # (a bit flip is; see `flip` and `cn` in constructs.slq). Anything that
        # can create a superposition or a phase must be refused.
        source = self.work / "gates.slq"
        source.write_text(
            "def had(){ x:=H(0:𝔹); return measure(x); }\n"
            "def ph()mfree:𝔹{ x:=1:𝔹; phase(π); return x; }\n"
            "def rot(){ x:=rotY(1.0,0:𝔹); return measure(x); }\n",
            encoding="utf-8",
        )
        for entry in ("had", "ph", "rot"):
            with self.subTest(entry=entry):
                with self.assertRaisesRegex(AssertionError, "unsupported primitive"):
                    differential.build(self.tools, self.work, self.work, "gates.slq", [entry], f"gates-{entry}")


if __name__ == "__main__":
    unittest.main()
