"""Programs of HQIR: what `silq --compile` writes for a Silq program, and what
`hqir -O3 --dump` makes of that, run by slq2d with `--match-silq`, print what `silq --run` prints
for the Silq program. (`hqir` is used if it is on PATH or named by HQIR;
without it, those tests are skipped.)"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402
import random_hqir  # noqa: E402
import random_loops  # noqa: E402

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
            got = self.run_tool([self.tools.slq2d, "--match-silq", lowered], source.parent, settings=setting)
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
        for name in ("shifted", "halves", "knownparts", "order", "search"):
            for form in ["c"] + (["o"] if self.hqir else []):
                with self.subTest(name=name, form=form):
                    self.compare(PROBES / f"{name}.slq", form, settings=settings)

    def test_programs_without_a_superposition(self):
        # They run on the bits of their qubits, and Silq's functions for arrays are done by the machine itself: what they print
        # and where they fail is the same without either, on a state.
        whole = ({}, {"SLQ2D_HQ_NATIVE": "0"}, {"SLQ2D_HQ_SHORT": "0", "SLQ2D_HQ_MEMO": "0"}, {"SLQ2D_HQ_NATIVE": "0", "SLQ2D_HQ_MERGE": "0", "SLQ2D_HQ_PAIRS": "0"})
        self.compare(PROBES / "bits.slq", "c", settings=whole)
        if self.hqir:
            self.compare(PROBES / "bits.slq", "o", settings=whole + ({"SLQ2D_HQ_BITS": "0"},))
        folder = self.work / "without"
        folder.mkdir()
        # (Silq has no use for the gate `Y` of HQIR.)
        (folder / "y.hqir").write_text("def main()\n    %0 := qfree_call[qbuiltin.alloc_0]\n    %1 := mfree_call[qbuiltin.Y] <- %0\n    return %1\n", encoding="utf-8")
        for setting in ({}, {"SLQ2D_HQ_BITS": "0"}):
            self.assertEqual(self.run_tool([self.tools.slq2d, "y.hqir"], folder, settings=setting), (0, " √1.0000000∠1.5707963 · |1⟩\n", ""))
        source = """xs:=[1,2,3]:!uint[8][];
def beyond(){ x:=3:uint[4]; return xs[x]; }
def put(){ a:=[1:uint[4],2:uint[4]]; x:=2:uint[4]; a[x]+=1; return a; }
def empty(){ a:=[]:uint[4][]; x:=0:uint[4]; return a[x]; }
def many(){ a:=vector(3000,0:uint[20]); x:=3000:uint[12]; b:=dup(a); b[2]+=1; return (measure(a,b),dup(b[x])); }
def wrong(){ x:=5:uint[70]; y:=dup(x); y+=1; forget(y=x); return x; }
def apart(){ a:=vector(1000,0:uint[20]); b:=dup(a); b[17]+=1; forget(b=a); return a; }
"""
        for call, line, message in (("beyond", 2, "index out of bounds"), ("put", 3, "index out of bounds"), ("empty", 4, "Aborted"),
                                    ("many", 5, "index out of bounds"), ("wrong", 6, "bad forget"), ("apart", 7, "bad forget")):
            (folder / f"{call}.slq").write_text(source + f"def main(){{ return {call}(); }}\n", encoding="utf-8")
            self.assertEqual(self.run_tool([self.tools.silq, "--run", f"{call}.slq"], folder)[0], 1, call)
            lowered = str(self.lowered(folder / f"{call}.slq", "c"))
            for setting in ({}, {"SLQ2D_HQ_NATIVE": "0"}, {"SLQ2D_HQ_BITS": "0"}):
                with self.subTest(call=call, setting=setting):
                    got = self.run_tool([self.tools.slq2d, lowered], folder, settings=setting)
                    self.assertEqual(got[:2], (1, ""))
                    self.assertRegex(got[2], rf"{call}\.slq:{line}:\d+: error: {message}")

    def test_functions_that_cannot_be_run(self):
        # A function that cannot be run, as one that has a value of a function which is not there, fails where it is called, and only then: the ones
        # after it are read as they are.
        program = '''def never() <- %q
    $f := literal[func[nowhere]()]
    %r := mfree_call($f) <- %q
    return %r

def look() <- %q
    $m := call[qbuiltin.measure_qubit] <- %q
    return $m

def flip() <- %q
    %r := qfree_call[qbuiltin.X] <- %q
    return %r

def main()
    %0 := qfree_call[qbuiltin.alloc_0]
    $m := call[look] <- %0
    %1 := qfree_call[qbuiltin.alloc_0]
    if[$m=1] %2 := mfree_call[never] <- %1
    if[$m=0] %3 := qfree_call[flip] <- %1
    %4 := cmerge($m) <- %3, %2
    return %4
'''
        folder = self.work / "never"
        folder.mkdir()
        (folder / "a.hqir").write_text(program, encoding="utf-8")
        (folder / "b.hqir").write_text(program.replace("%0 := qfree_call[qbuiltin.alloc_0]", "%0 := qfree_call[qbuiltin.alloc_1]"), encoding="utf-8")
        self.assertEqual(self.run_tool([self.tools.slq2d, "a.hqir"], folder), (0, " √1.0000000 · |1⟩\n", ""))
        code, said, why = self.run_tool([self.tools.slq2d, "b.hqir"], folder)
        self.assertEqual((code, said), (1, ""))
        self.assertIn("error: a value of the function nowhere, which is not defined", why)

    def test_functions_that_apply_their_conditions_themselves(self):
        # `circuit_call`: functions that are told by which qubits their call is controlled. (`circuits.out`: what hqir has for it.)
        whole = ({}, {"SLQ_CHECK": "1", "SLQ_QASM_WAIT": "0"}, {"SLQ_CHECK": "1", "SLQ_FULL_ROWS": "2"}, {"SLQ2D_HQ_BITS": "0"})
        for setting in whole:
            self.assertEqual(self.run_tool([self.tools.slq2d, "circuits.hqir"], PROBES, settings=setting),
                             (0, (PROBES / "circuits.out").read_text(encoding="utf-8"), ""), setting)
        # Silq's arithmetic is made of such functions if it is asked for the other two kinds.
        expected = self.run_tool([self.tools.silq, "--run", "arithmetic.slq"], PROBES)
        for kind in ("mbu", "no-mbu"):
            status, text, error = self.run_tool([self.tools.silq, "--compile", f"--arithmetic-{kind}", "arithmetic.slq"], PROBES)
            self.assertEqual(status, 0, error)
            made = self.work / f"{kind}.hqir"
            made.write_text(text, encoding="utf-8")
            forms = [made]
            if self.hqir:
                forms.append(self.work / f"{kind}3.hqir")
                forms[1].write_text(self.run_tool([self.hqir, "-O3", "--dump", str(made)], PROBES)[1], encoding="utf-8")
                self.assertIn("circuit_call", forms[1].read_text(encoding="utf-8"))
            for form in forms:
                for setting in whole:
                    self.assertEqual(self.run_tool([self.tools.slq2d, "--match-silq=arithmetic.slq", str(form)], PROBES, settings=setting)[:2], expected[:2], (form, setting))

    def test_random_programs(self):
        # (See random_hqir.py, which found the first two of the probes above.)
        folder = self.work / "random"
        folder.mkdir()
        moves = {"SLQ_QASM_MOVES": "1", "SLQ_FULL_ROWS": "1", "SLQ_HOLES": "64", "SLQ_CHECK": "1"}
        for kind, first, settings in (("words", 0, {}), ("conditions", 0, {}), ("blocks", 0, {}), ("rounds", 0, {}), ("words", 100, moves), ("looks", 0, {}), ("looks", 100, moves), ("looks", 200, {"SLQ2D_HQ_NATIVE": "0"}), ("arrays", 0, {}),
                                      ("words-x", 0, {}), ("conditions-x", 0, {}), ("rounds-x", 0, {}), ("arrays-x", 100, {})):
            with mock.patch.dict(os.environ, {"SLQ2D_CACHE": str(self.work / "cache"), **settings}):
                for number in range(first, first + 8):
                    with self.subTest(kind=kind, number=number):
                        self.assertIn(random_hqir.compare(self.tools.silq, self.hqir or "-", self.tools.slq2d, kind, number, folder), ([], ["skipped"]))

    def test_long_loops(self):
        if not self.hqir:
            self.skipTest("no hqir")
        folder = self.work / "loops"
        folder.mkdir()
        with mock.patch.dict(os.environ, {"SLQ2D_CACHE": str(self.work / "cache")}):
            for number in (0, 208, 318):
                with self.subTest(number=number):
                    self.assertIsNone(random_loops.check(self.tools.slq2d, number, folder, [self.hqir, "--silq-compiler", self.tools.silq]))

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
        # such by the type of the first (see the probes of views): the HQIR, which has no types, is printed so with
        # `--match-silq`, by the type that the Silq file gives the result.
        folder = self.work / "views"
        folder.mkdir(exist_ok=True)
        text = (Path(__file__).resolve().parent / "probes" / "views.slq").read_text(encoding="utf-8")
        names = ["vw2", "vw3", "vw7", "vw14", "vw15", "vw17", "vw18", "vw21", "vw23", "vw24", "vw31", "vw32"]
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

    def test_the_result_is_printed_without_the_silq_file(self):
        # By what the HQIR says: with the function that makes a value of what `main` gives, as in the simulator, but for
        # brackets; without it, as `hqir --dump` writes no such function, from the classical part and the qubits.
        folder = self.work / "alone"
        folder.mkdir()
        (folder / "source").mkdir()
        source = folder / "source" / "some.slq"
        source.write_text("""def main(){
	x:=0:uint[4]; x[0]:=H(x[0]); y:=-3:int[5]; b:=1:𝔹;
	n:=measure(H(0:𝔹))·0+2;
	e:=[n,3]:!ℕ[]; f:=[dup(x[0]),dup(b)]:𝔹[];
	return (x,y,b,(1,2.5,n),e,f,(0:uint[2],5:!ℕ),());
}
""", encoding="utf-8")
        want = self.run_tool([self.tools.silq, "--run", "source/some.slq"], folder)
        self.assertEqual(want[:2], (0, " √0.5000000 · |(0,-3,1,(1,5/2,2),[2,3],[0,1],(0,5),())⟩\n+√0.5000000 · |(1,-3,1,(1,5/2,2),[2,3],[1,1],(0,5),())⟩\n"))
        (folder / "some.hqir").write_text(self.run_tool([self.tools.silq, "--compile", "source/some.slq"], folder)[1], encoding="utf-8")
        got = self.run_tool([self.tools.slq2d, "some.hqir"], folder)
        self.assertEqual(got[:2], (0, want[1].replace("(0,5)", "[0,5]")), got[2])
        if self.hqir:
            made = self.run_tool([self.hqir, "--silq-compiler", self.tools.silq, "-O3", "--dump", str(source)], folder)
            (folder / "some.hqir").write_text(made[1], encoding="utf-8")
            got = self.run_tool([self.tools.slq2d, "some.hqir"], folder)
            self.assertEqual(got[:2], (0, " √0.5000000 · |([0,0,0,0],[1,0,1,1,1],1,(1,5/2,2),[2,3],[0,1],([0,0],5),())⟩\n"
                                          "+√0.5000000 · |([1,0,0,0],[1,0,1,1,1],1,(1,5/2,2),[2,3],[1,1],([0,0],5),())⟩\n"), got[2])
            # With the Silq file, which has to be there then.
            for argument, status in (("--match-silq=source/some.slq", 0), ("--match-silq", 1), ("--match-silq=none.slq", 1)):
                with self.subTest(argument):
                    got = self.run_tool([self.tools.slq2d, argument, "some.hqir"], folder)
                    self.assertEqual(got[:2], want[:2] if not status else (1, ""), got[2])
                    self.assertEqual("there is no" in got[2], bool(status))

    def test_a_silq_file_that_is_another_one(self):
        # Beside the program, but it is not looked at, whatever is in it.
        folder = self.work / "another"
        folder.mkdir()
        (folder / "one.slq").write_text("def main(){ return measure(2:uint[3]); }\n", encoding="utf-8")
        (folder / "one.hqir").write_text(self.run_tool([self.tools.silq, "--compile", "one.slq"], folder)[1], encoding="utf-8")
        (folder / "one.slq").write_text("def main(){ return nothing; }\n", encoding="utf-8")
        self.assertEqual(self.run_tool([self.tools.slq2d, "one.hqir"], folder), (0, "2\n", ""))
        status, text, error = self.run_tool([self.tools.slq2d, "--match-silq", "one.hqir"], folder)
        self.assertEqual((status, text), (1, ""))
        self.assertIn("one.slq", error)

    def test_failures_without_the_silq_file(self):
        # The place is that of the HQIR, and the line of the file is not there to be shown. (Looking for it failed itself.)
        folder = self.work / "failures"
        folder.mkdir()
        source = folder / "fails.slq"
        source.write_text("def main(){\n\tx:=measure(0:𝔹);\n\tassert(x>1);\n\treturn x;\n}\n", encoding="utf-8")
        (folder / "fails.hqir").write_text(self.run_tool([self.tools.silq, "--compile", "fails.slq"], folder)[1], encoding="utf-8")
        self.assertEqual(self.run_tool([self.tools.slq2d, "fails.hqir"], folder), (1, "", "fails.slq:3:2: error: Aborted\n\tassert(x>1);\n\t^───────────\n"))
        source.unlink()
        self.assertEqual(self.run_tool([self.tools.slq2d, "fails.hqir"], folder), (1, "", "fails.slq:3: error: Aborted\n"))

    def test_the_calls_that_a_failure_happened_in(self):
        # As the HQIR has the places: those of `silq --compile`, and those of `hqir --no-strip`, which has put the functions into
        # one another. A loop, which is a function there, is no call. What fails in Silq's library is told in the simulator's words.
        folder = self.work / "calls"
        folder.mkdir()
        source = """def deep(n:!ℕ){
	if n=0 { return 3 sub 4; }
	return deep(n sub 1);
}
def half(n:!ℕ){
	return 5 div n;
}
def halves(){
	r:=0:!ℕ;
	for i in 0..3 {
		for j in 0..2 {
			r+=half(2 sub i);
		}
	}
	return r;
}
def power(){
	n:=measure(3:uint[3]) as !ℕ;
	k:=pow_mod(2,n sub 5,4);
	return k;
}
def main(){ return CALL; }
"""
        lines = source.split("\n")
        for call, message, places in (("deep(2)", "result of sub is negative", (2, 3, 3, 22)), ("halves()", "division by zero", (6, 12, 22)),
                                      ("power()", "result of sub is negative", (19, 22))):
            lines[21] = f"def main(){{ return {call}; }}"
            (folder / "calls.slq").write_text("\n".join(lines), encoding="utf-8")
            commands = [[self.tools.silq, "--compile", "calls.slq"]]
            if self.hqir:
                commands.append([self.hqir, "-O3", "--no-strip", "calls.slq", "--dump"])
            for command in commands:
                with self.subTest(call=call, command=Path(command[0]).name):
                    status, text, error = self.run_tool(command, folder)
                    self.assertEqual(status, 0, error)
                    (folder / "calls.hqir").write_text(text, encoding="utf-8")
                    self.assertEqual(self.run_tool([self.tools.slq2d, "calls.hqir"], folder), (1, "", self.told("calls.slq", lines, message, *places)))

    def test_random_failures_are_told_with_their_lines(self):
        # What fails for some basis states, in one place or in another, under conditions and in functions.
        import random_failures
        silq, slq2d = (str(Path(tool).resolve()) for tool in (self.tools.silq, self.tools.slq2d))
        for number in (*range(100, 104), 106, 107):
            with self.subTest(program=number):
                verdict, note = random_failures.compare_lowered(silq, slq2d, self.hqir, number, self.work)
                self.assertNotEqual(verdict, "different", note)

    @staticmethod
    def told(name: str, lines: list[str], message: str, *places: int) -> str:
        """What a failure says: the message at the first place, and the calls at the others (lines, from their first character)."""
        r = ""
        for k, number in enumerate(places):
            line = lines[number - 1]
            rest = line.lstrip("\t")
            lead = line[: len(line) - len(rest)]
            r += f"{name}:{number}:{len(lead) + 1}: {'note: called from here' if k else 'error: ' + message}\n{line}\n{lead}^{'─' * (len(rest) - 1)}\n"
        return r

    def test_the_places_of_failures_on_a_superposition(self):
        # What fails for what qubits are is found when a list of statements is done, and told with the place that it had.
        folder = self.work / "waiting"
        folder.mkdir()
        source = """def add[n:!ℕ](x:uint[n],const y:uint[n])mfree{
	x+=y;
	return x;
}
def wrong[n:!ℕ](const x:uint[n],y:uint[n]){
	forget(y=x+3);
}
def all[n:!ℕ](x:uint[n])mfree{
	for i in 0..n { x[i]:=H(x[i]); }
	return x;
}
def a[n:!ℕ](){
	x:=all(0:uint[n]);
	y:=x+1;
	z:=add(y,x);
	wrong(x,z);
	return x;
}
def b[n:!ℕ](){
	(x,y):=(all(0:uint[n]),all(0:uint[n]));
	z:=0:uint[n];
	for i in 0..n {
		if x[i] { z+=(y sub i); }
	}
	return (x,y,z);
}
def c[n:!ℕ](){
	x:=all(0:uint[n]);
	z:=x·2;
	for i in 0..n {
		w:=z+i;
		forget(w=x·2+i·i);
	}
	forget(z=2·x);
	return x;
}
def d[n:!ℕ](){
	x:=all(0:uint[n]);
	y:=[1,2,3]:!uint[4][];
	z:=y[x];
	return (x,z);
}
def main(){ return CALL; }
"""
        lines = source.split("\n")
        for call, message, places in (("a[3]()", "bad forget", (6, 16, 43)), ("a[8]()", "bad forget", (6, 16, 43)), ("b[3]()", "result of sub is negative", (23, 43)),
                                      ("b[5]()", "result of sub is negative", (23, 43)), ("c[3]()", "bad forget", (32, 43)), ("c[9]()", "bad forget", (32, 43)),
                                      ("d[2]()", "index out of bounds", (40, 43))):
            lines[42] = f"def main(){{ return {call}; }}"
            (folder / "waiting.slq").write_text("\n".join(lines), encoding="utf-8")
            commands = [[self.tools.silq, "--compile", "waiting.slq"]]
            if self.hqir:
                commands += [[self.hqir, "-O3", "--no-strip", "waiting.slq", "--dump"], [self.hqir, "-O3", "waiting.slq", "--dump"]]
            for command in commands:
                status, text, error = self.run_tool(command, folder)
                self.assertEqual(status, 0, error)
                (folder / "waiting.hqir").write_text(text, encoding="utf-8")
                expected = self.told("waiting.slq", lines, message, *places)
                if command[0] == self.hqir and "--no-strip" not in command:
                    expected = "(location missing): error: "
                for settings in ({}, {"SLQ_QASM_WAIT": "0"}, {"SLQ_THREADS": "3", "SLQ_PARALLEL_ROWS": "2"}):
                    with self.subTest(call=call, command=Path(command[0]).name, settings=settings), mock.patch.dict(os.environ, settings):
                        status, text, error = self.run_tool([self.tools.slq2d, "waiting.hqir"], folder)
                        self.assertEqual((status, text), (1, ""))
                        if expected.endswith("error: "):
                            self.assertTrue(error.startswith(expected) and error.endswith("with `--no-strip`\n"), error)
                        else:
                            self.assertEqual(error, expected)

    def test_circuits_of_programs(self):
        # `--match-silq` and `--match-hqir` for a circuit that `hqir --qasm` made: the result is that of the program, with the
        # classical ones, which only follow from what the circuit measures.
        source = PROBES / "outcomes.slq"
        possible = set()
        for _ in range(60):
            possible.add(self.run_tool([self.tools.silq, "--run", source.name], source.parent)[:2])
        circuits = [PROBES / "outcomes.qasm"]
        if self.hqir:
            for number, options in enumerate((["--qasm"], ["-O3", "--qasm"], ["-O3", "--qasm", "--use-mbu"])):
                status, text, error = self.run_tool([self.hqir, "--silq-compiler", self.tools.silq, *options, str(source)], source.parent)
                self.assertEqual(status, 0, error[-500:])
                circuits.append(self.work / f"outcomes{number}.qasm")
                circuits[-1].write_text(text)
        lowered = str(self.lowered(source, "c"))
        for circuit in circuits:
            for match in (f"--match-silq={source}", f"--match-hqir={lowered}"):
                with self.subTest(circuit=circuit.name, match=match):
                    printed = set()
                    for seed in range(8):
                        got = self.run_tool([self.tools.slq2d, match, f"--seed={seed}", str(circuit)], source.parent)
                        printed.add(got[:2] if match.startswith("--match-silq") else (got[0], got[1].replace("[", "(").replace("]", ")")))
                    expected = possible if match.startswith("--match-silq") else {(s, t.replace("[", "(").replace("]", ")")) for s, t in possible}
                    self.assertLessEqual(printed, expected)
                    self.assertGreater(len(printed), 2)
        # What a circuit measures to uncompute a qubit is no outcome of the program. (It can leave all of the state with the other sign.)
        source = PROBES / "byproduct.slq"

        def unsigned(text: str) -> str:
            return re.sub(r"(?m)^[-+ ]", "", text)

        possible = {unsigned(self.run_tool([self.tools.silq, "--run", source.name], source.parent)[1]) for _ in range(40)}
        for seed in range(12):
            status, text, error = self.run_tool([self.tools.slq2d, f"--seed={seed}", "--match-silq", "byproduct.qasm"], source.parent)
            self.assertEqual(status, 0, error)
            self.assertIn(unsigned(text), possible)
        # The brackets of the result are those of the type that the simulator finds, which can be another one than the writer of
        # HQIR, that has the loops made functions. (The circuit has no qubit at all.)
        source = self.work / "counted.slq"
        source.write_text("""def fail():⊥{ assert(false); }
def counted(k:!ℕ){ c:=1; v:=vector(c,0:𝔹); do { k+=1; } while k<2 { c+=1; fail(); } return (c,v.length); }
def main(){ return (counted(5),(1,1)); }
""", encoding="utf-8")
        (self.work / "counted.qasm").write_text('include "stdgates.inc";\nqubit[0] q;\n', encoding="utf-8")
        expected = self.run_tool([self.tools.silq, "--run", source.name], self.work)
        self.assertEqual(self.run_tool([self.tools.slq2d, "--match-silq=counted.slq", "counted.qasm"], self.work), expected)
        source = PROBES / "outcomes.slq"
        # Several runs, each with outcomes of its own.
        repeated = self.run_tool([self.tools.slq2d, "--repeat=6", "--seed=2", "--match-silq", "outcomes.qasm"], source.parent)
        self.assertEqual((repeated[0], repeated[1].count("1/2)⟩")), (0, 12))
        # The file of the program as a word of its own, or beside the circuit by its name, and the circuit from the standard input.
        text = (PROBES / "outcomes.qasm").read_text()
        one = self.run_tool([self.tools.slq2d, "--seed=3", "--match-silq=outcomes.slq", "outcomes.qasm"], source.parent)
        for arguments in (["--match-silq", "outcomes.slq", "outcomes.qasm"], ["--match-silq", "outcomes.qasm"], ["--stdin", "qasm", "--run", "--match-silq", "outcomes.slq"]):
            with self.subTest(arguments):
                ran = subprocess.run([self.tools.slq2d, "--seed=3", *arguments], cwd=source.parent, input=text, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                     timeout=300, check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache")})
                self.assertEqual((ran.returncode, ran.stdout), one[:2], ran.stderr)
        # Of another program, the outcomes are used up differently, or there are not as many qubits.
        for other, message in (("shifted.slq", "error: "), ("nowhere.slq", "there is no nowhere.slq")):
            status, _, error = self.run_tool([self.tools.slq2d, f"--match-silq={other}", "outcomes.qasm"], source.parent)
            self.assertEqual(status, 1)
            self.assertIn(message, error)
        self.assertEqual(self.run_tool([self.tools.slq2d, "--match-hqir=x.hqir", str(source)], source.parent)[0], 1)

    def test_circuits_of_the_suite(self):
        if self.hqir is None:
            self.skipTest("hqir not found; put it on PATH or set HQIR")
        for name in SUITE:
            source = self.suite / (name + ".slq")
            expected = self.run_tool([self.tools.silq, "--run", source.name], source.parent)[:2]
            if expected[0]:
                continue  # (a circuit has no checks that could fail)
            for options in (["--qasm"], ["-O3", "--qasm"]):
                with self.subTest(name=name, options=options):
                    status, text, error = self.run_tool([self.hqir, "--silq-compiler", self.tools.silq, *options, str(source)], source.parent)
                    if status:
                        continue  # (hqir makes no circuit of it)
                    circuit = self.work / f"{name}.qasm"
                    circuit.write_text(text)
                    got = self.run_tool([self.tools.slq2d, f"--match-silq={source}", str(circuit)], source.parent)
                    self.assertEqual(got[:2], expected, got[2][-500:])

    def test_programs_from_the_standard_input(self):
        # `silq --compile test.slq | slq2d --stdin hqir --match-silq test.slq`: the Silq file that the result is printed by is named,
        # or the places in the HQIR say it.
        source = self.suite / "wildcardVec1.slq"
        text = self.run_tool([self.tools.silq, "--compile", "--", source.name], source.parent)[1]
        expected = self.run_tool([self.tools.silq, "--run", source.name], source.parent)[:2]
        for arguments in (["--stdin", "hqir", "--run", "--match-silq", source.name], ["--match-silq", source.name, "--stdin=hqir"], ["--stdin-as=x.hqir", f"--match-silq={source.name}"],
                          ["--stdin", "hqir", "--match-silq"]):
            with self.subTest(arguments):
                ran = subprocess.run([self.tools.slq2d, *arguments], cwd=source.parent, input=text, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300,
                                     check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache")})
                self.assertEqual((ran.returncode, ran.stdout), expected, ran.stderr)

    def test_options(self):
        # Of a program of HQIR, only a function without arguments runs; a Silq file and one of HQIR do not go together.
        source = self.suite / "boolNSub.slq"
        lowered = self.lowered(source, "c")
        for arguments in (["--run=1+2", str(lowered)], [str(lowered), str(source)], ["--match-silq", str(source)]):
            with self.subTest(arguments):
                status, _, error = self.run_tool([self.tools.slq2d, *arguments], source.parent)
                self.assertEqual(status, 1, error)
                self.assertIn("slq2d: ", error)


if __name__ == "__main__":
    unittest.main()
