"""slq2d is called like the Silq interpreter: the same options must give the
same output, the same messages and the same exit status."""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402

CLI = Path(__file__).resolve().parent / "probes" / "cli"


class CommandLineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tools = differential.find_tools()
        cls.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2d-cli-")
        cls.work = Path(cls.temporary_directory.name)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "temporary_directory"):
            cls.temporary_directory.cleanup()

    def run_tool(self, tool, *arguments):
        ran = subprocess.run([tool, *arguments], cwd=CLI, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             timeout=300, check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache")})
        return ran.returncode, ran.stdout, ran.stderr

    def test_same_options_same_behaviour(self):
        cases = [
            ("--run", "unit.slq"),                    # a result of unit type
            ("--run", "nomain.slq"),                  # nothing to run
            ("--run", "fails.slq"),                   # a failing assertion: message, place and status
            ("--run", "sum.slq"),                     # main needs arguments
            ("--run-on=(3,4)", "sum.slq"),
            ("--run=2+3",),                           # no source file at all
            ("--run=second()+main()", "other.slq"),
            ("--run", "other.slq", "unit.slq"),       # one file at a time
            ("--run", "--repeat=3", "other.slq"),
            # What became of an expression is not in the exit status, on either side.
            ("--run=1+",), ("--run=nope",), ("--run-on=3", "unit.slq"), ("--run-on-each=[1+]", "sum.slq"),
            ("--run=1", "missing.slq"),               # but a file that cannot be read is
        ]
        for arguments in cases:
            with self.subTest(arguments=arguments):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments), self.run_tool(self.tools.silq, *arguments))

    def test_a_failed_expression_is_not_in_the_exit_status(self):
        # As in the simulator, whose notes on the calls that led to an error
        # slq2d does not print yet: the first line of the error is the same.
        ours = self.run_tool(self.tools.slq2d, "--run=main()", "fails.slq")
        reference = self.run_tool(self.tools.silq, "--run=main()", "fails.slq")
        self.assertEqual(ours[:2], reference[:2])
        self.assertEqual(ours[:2], (0, ""))
        self.assertEqual(ours[2].splitlines()[0], reference[2].splitlines()[0])
        self.assertEqual(self.run_tool(self.tools.slq2d, "--run", "fails.slq")[0], 1)

    def test_main_function_and_extra_expressions(self):
        self.assertEqual(self.run_tool(self.tools.slq2d, "--main-function=second", "other.slq"), (0, "2\n", ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "--run=main()", "--and-run=second()", "other.slq"), (0, "1\n2\n", ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "other.slq"), (0, "1\n", ""))  # runs `main` by default

    def test_seed_makes_a_run_repeatable(self):
        first = self.run_tool(self.tools.slq2d, "--run=measure(state())", "--seed=7", "--repeat=40", "other.slq")
        again = self.run_tool(self.tools.slq2d, "--run=measure(state())", "--seed=7", "--repeat=40", "other.slq")
        self.assertEqual(first, again)
        self.assertEqual(set(first[1].split()), {"0", "1"})

    def test_generated_d_can_be_kept(self):
        code, text, _ = self.run_tool(self.tools.slq2d, "--emit-d", "other.slq")
        self.assertEqual(code, 0)
        self.assertIn("module slqmain;", text)
        self.assertIn("slq_main", text)
        target = self.work / "kept.d"
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--emit-d={target}", "other.slq"), (0, "", ""))
        self.assertEqual(target.read_text(encoding="utf-8"), text)
        binary = self.work / "kept"
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--exe={binary}", "--root=second", "other.slq"), (0, "", ""))
        self.assertEqual(self.run_tool(str(binary)), (0, "1\n", ""))
        # Functions that are only translated, with nothing to run, are a
        # module for another program: no `main` is written. A program that is
        # built has one all the same, which runs nothing.
        self.assertIn("\nint main(string[] args)", text)
        code, module, _ = self.run_tool(self.tools.slq2d, "--emit-d", "--root=notmain", "nomain.slq")
        self.assertEqual(code, 0)
        self.assertIn("slq_notmain", module)
        self.assertNotIn("\nint main(", module)
        binary = self.work / "nothing"
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--exe={binary}", "--root=notmain", "nomain.slq"), (0, "", ""))
        self.assertEqual(self.run_tool(str(binary)), (0, "", ""))

    def test_checks_stay_unless_given_up(self):
        # A build is optimized either way; only --yolo drops the bounds checks
        # and assertions, and says so in its name. The profile of a program
        # names what it was built with.
        def profile(*options):
            binary = self.work / ("built" + "".join(options))
            self.assertEqual(self.run_tool(self.tools.slq2d, *options, f"--exe={binary}", "--root=second", "other.slq"), (0, "", ""))
            ran = subprocess.run([str(binary)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60,
                                 check=False, env={**os.environ, "SLQ_PROFILE": "1"})
            self.assertEqual((ran.returncode, ran.stdout), (0, "1\n"), ran.stderr)
            return ran.stderr
        self.assertRegex(profile(), r"sort, bounds checks\n")
        self.assertRegex(profile("--yolo"), r"sort, no bounds checks\n")
        self.assertRegex(profile("--dflags=-O0"), r"sort, bounds checks\n")
        code, out, err = self.run_tool(self.tools.slq2d, "--fast", "--run", "other.slq")  # its name until it was renamed
        self.assertEqual((code, out), (1, ""))
        self.assertIn("unknown option --fast", err)

    def test_what_is_not_supported_is_refused(self):
        for arguments in (("--trace", "--run", "other.slq"), ("--summarize", "other.slq"), ("--fmt=compact", "--run", "other.slq")):
            with self.subTest(arguments=arguments):
                code, out, err = self.run_tool(self.tools.slq2d, *arguments)
                self.assertEqual((code, out), (3, ""))
                self.assertIn("is not supported", err)
        # What slq2d cannot translate: a `return` under a quantum condition inside a loop, in a function with gates.
        code, out, err = self.run_tool(self.tools.slq2d, "--run=earlier()", "other.slq")
        self.assertEqual((code, out), (3, ""))
        self.assertIn("slq2d: unsupported", err)
        # (A quantum array from a function with gates was such a case once.)
        self.assertEqual(self.run_tool(self.tools.slq2d, "--run=ghz(3)", "other.slq"), self.run_tool(self.tools.silq, "--run=ghz(3)", "other.slq"))

    def test_functions_are_values(self):
        # A function that is printed is printed as the interpreter prints it:
        # its definition and what it captured.
        for expression in ("H", "second", "(x:𝔹)⇒H(x)", "adder(3)", "adder(3)(4)", "twice(adder(2))(5)"):
            with self.subTest(expression=expression):
                expected = self.run_tool(self.tools.silq, f"--run={expression}", "other.slq")
                self.assertEqual(expected[0], 0, expected[2])
                self.assertEqual(self.run_tool(self.tools.slq2d, f"--run={expression}", "other.slq"), expected)


if __name__ == "__main__":
    unittest.main()
