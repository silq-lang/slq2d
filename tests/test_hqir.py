"""Programs of HQIR: what `silq --compile` writes for a Silq program, and what
`hqir -O3 --dump` makes of that, run by slq2d, print what `silq --run` prints
for the Silq program. (`hqir` is used if it is on PATH or named by HQIR;
without it, those tests are skipped.)"""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402
import random_hqir  # noqa: E402

PROBES = Path(__file__).resolve().parent / "probes" / "hqir"

# Tests of Silq's own suite whose output does not depend on chance, among them
# states, unions, errors, arithmetic on more than 64 qubits, functions as
# values, uncomputation, a classical call of an adder that applies a Fourier
# transform (on a state of its own), integers of widths that unions bind, in a
# tuple; and those that use the library's fixed-point
# functions, which hqir does not have (only `silq --compile` for them).
SUITE = [
    "boolNSub", "opAssignToFunction2", "unpackBottom2", "wildcardVec1", "divbyzero2", "indexOutOfBounds22",
    "firstClassFunction1", "earlyReturn8", "abortContinuation3", "captureIndexReplacement3", "swapTuple1",
    "assignQuantumArray", "bitwiseNegativePowers1", "concatTuple1", "conditionalChainParity1", "conditionalDup5",
    "distinguishStates", "dynamicTupleSlice3", "forgetSynthesis2", "higherOrderReverse2", "integerPhase",
    "arraySlice1", "classicalQfreeReverse1", "cnot4", "deutsch_oracle", "testMod6", "tupleUpdate5", "badForget",
    "convertTuple", "doWhile1", "sumArray", "gqsp_fast", "unionValueInType1", "earlyReturn37_1",
    "knownValueEquality1", "loopExitOpenedRenamed1", "vectorToArrayAnnotationEval1", "doWhileBodyHidesParameter1",
    "phaseQ", "qpe", "draper2", "unionComponentUpdates1",
]
FIXED = ["asinQ", "invQ", "sinQ"]


class HqirTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tools = differential.find_tools()
        cls.suite = Path(cls.tools.silq).parent / "test"
        if not cls.suite.is_dir():
            raise unittest.SkipTest(f"no test suite beside the Silq interpreter ({cls.suite})")
        cls.hqir = shutil.which(os.environ.get("HQIR") or "hqir")
        cls.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2d-hqir-")
        cls.work = Path(cls.temporary_directory.name)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "temporary_directory"):
            cls.temporary_directory.cleanup()

    def run_tool(self, arguments, cwd, timeout=600, settings=None):
        ran = subprocess.run(arguments, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout,
                             check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache"), **(settings or {})})
        return ran.returncode, ran.stdout, ran.stderr

    def lowered(self, source: Path, form: str) -> Path:
        """The HQIR of a Silq file: `silq --compile` (form "c"), or `hqir -O3 --dump` (form "o"), as `NAME.hqir` in a
        folder of its own beside a link to the Silq file and the files beside it, where slq2d finds it by its name."""
        folder = self.work / form / source.parent.name
        if not folder.is_dir():
            folder.mkdir(parents=True)
            for file in source.parent.glob("*.slq"):
                (folder / file.name).symlink_to(file)
        command = [self.tools.silq, "--compile", "--", str(source)] if form == "c" else \
            [self.hqir, "--silq-compiler", self.tools.silq, "-O3", "--dump", str(source)]
        status, text, error = self.run_tool(command, source.parent)
        self.assertEqual(status, 0, f"{' '.join(command)}: {error[-500:]}")
        target = folder / (source.stem + ".hqir")
        target.write_text(text)
        return target

    def compare(self, source: Path, form: str, expected=None, settings=({},)):
        """slq2d on the HQIR of `source` prints what `silq --run` prints for it (or `expected`), with its status."""
        if expected is None:
            expected = self.run_tool([self.tools.silq, "--run", source.name], source.parent)[:2]
        lowered = str(self.lowered(source, form))
        for setting in settings:
            got = self.run_tool([self.tools.slq2d, lowered], source.parent, settings=setting)
            self.assertEqual((got[0], got[1]), expected, f"{source.name} ({form}, {setting}): {got[2][-500:]}")

    def test_compiled(self):
        for name in SUITE + FIXED:
            with self.subTest(name):
                self.compare(self.suite / (name + ".slq"), "c")

    def test_optimized(self):
        if self.hqir is None:
            self.skipTest("hqir not found; put it on PATH or set HQIR")
        # (Without `--all`, hqir leaves out the print function, which nothing calls: slq2d has Silq's writer make it.)
        for name in SUITE:
            with self.subTest(name):
                self.compare(self.suite / (name + ".slq"), "o")

    def test_words_of_qubits(self):
        # What the machine does to qubits, step by step or for many rows at a time, with checks of the runtime and what
        # waits done at once, and with every loop on several threads: sums of a register and what is made of itself,
        # values that are only there under a condition, a search, and a failure between what a program prints.
        settings = ({}, {"SLQ_CHECK": "1", "SLQ_QASM_WAIT": "0"}, {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "2", "SLQ_NARROW_WORDS": "0"},
                    {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "4", "SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2", "SLQ_BUCKET_ROWS": "2"})
        for name in ("shifted", "halves", "order", "search"):
            for form in ["c"] + (["o"] if self.hqir else []):
                with self.subTest(name=name, form=form):
                    self.compare(PROBES / f"{name}.slq", form, settings=settings)

    def test_random_programs(self):
        # (See random_hqir.py, which found the first two of the probes above.)
        folder = self.work / "random"
        folder.mkdir()
        before = os.environ.get("SLQ2D_CACHE")
        os.environ["SLQ2D_CACHE"] = str(self.work / "cache")
        try:
            for kind, first in (("words", 0), ("conditions", 0), ("rounds", 0)):
                for number in range(first, first + 8):
                    with self.subTest(kind=kind, number=number):
                        self.assertIn(random_hqir.compare(self.tools.silq, self.hqir or "-", self.tools.slq2d, kind, number, folder), ([], ["skipped"]))
        finally:
            if before is None:
                del os.environ["SLQ2D_CACHE"]
            else:
                os.environ["SLQ2D_CACHE"] = before

    def test_fixed_point_functions(self):
        # The library's fixed-point functions, which hqir does not have, on classical values as the simulator
        # computes them, and on superpositions, where what the simulator leaves of the copies that the calls
        # consume is not left (see the probes).
        self.compare(PROBES / "fixed.slq", "c")
        self.compare(PROBES / "uncomputed.slq", "c", (0, " √1.0000000 · |0⟩\n"))
        self.compare(PROBES / "condition.slq", "c", (0, "-√0.5625000 · |-4⟩\n+√0.0625000 · |-3⟩\n+√0.0625000 · |-2⟩\n"
                                                       "+√0.0625000 · |-1⟩\n-√0.0625000 · |0⟩ \n-√0.0625000 · |1⟩ \n"
                                                       "-√0.0625000 · |2⟩ \n-√0.0625000 · |3⟩ \n"))

    def test_unions_printed_by_their_members(self):
        # Since Silq's master e049194d the simulator writes the member of a union by its static type, with the lengths
        # and widths of the value where the type mentions what the union binds, and the components of a vector of
        # such by the type of the first (see the probes of views): the HQIR, which has no types, is printed so by
        # the type that the Silq file gives the result.
        folder = self.work / "views"
        folder.mkdir(exist_ok=True)
        text = (Path(__file__).resolve().parent / "probes" / "views.slq").read_text(encoding="utf-8")
        names = ["vw2", "vw3", "vw7", "vw14", "vw15", "vw17", "vw18", "vw21", "vw23", "vw24"]
        for name in names:
            (folder / f"main_{name}.slq").write_text(text + f"def main(){{ return {name}(); }}\n", encoding="utf-8")
        for form in ["c"] + (["o"] if self.hqir else []):
            for name in names:
                with self.subTest(name=name, form=form):
                    self.compare(folder / f"main_{name}.slq", form)

    def test_the_machine_is_built_once(self):
        # Programs that are different run on the same executable; with --exe and --emit-d their words go with them.
        folder = self.work / "once"
        folder.mkdir()
        cache = {**os.environ, "SLQ2D_CACHE": str(folder / "cache")}

        def output(*arguments):
            ran = subprocess.run([*map(str, arguments)], cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False, env=cache)
            self.assertEqual((ran.returncode, ran.stderr), (0, ""))
            return ran.stdout

        for name, text, want in (("one", "x:=1:uint[4]; x+=2; return x;", " √1.0000000 · |3⟩\n"), ("two", "x:=H(0:𝔹); y:=dup(x); return (x,y);", " √0.5000000 · |[0,0]⟩\n+√0.5000000 · |[1,1]⟩\n")):
            (folder / f"{name}.slq").write_text(f"def main(){{ {text} }}\n", encoding="utf-8")
            (folder / f"{name}.hqir").write_text(output(self.tools.silq, "--compile", f"{name}.slq"), encoding="utf-8")
            self.assertEqual(output(self.tools.slq2d, f"{name}.hqir"), want)
            output(self.tools.slq2d, f"--exe=./{name}", f"{name}.hqir")
            self.assertEqual(output(f"./{name}"), want)
            output(self.tools.slq2d, f"--emit-d={name}.d", f"{name}.hqir")
            self.assertTrue((folder / f"{name}.words").stat().st_size > 100)
        self.assertEqual(len([x for x in (folder / "cache").iterdir() if len(x.name) == 40]), 1)

    def test_options(self):
        # Of a program of HQIR, only a function without arguments runs; a Silq file and one of HQIR do not go together.
        source = self.suite / "boolNSub.slq"
        lowered = self.lowered(source, "c")
        for arguments in (["--run=1+2", str(lowered)], [str(lowered), str(source)]):
            with self.subTest(arguments):
                status, _, error = self.run_tool([self.tools.slq2d, *arguments], source.parent)
                self.assertEqual(status, 1, error)
                self.assertIn("slq2d: ", error)


if __name__ == "__main__":
    unittest.main()
