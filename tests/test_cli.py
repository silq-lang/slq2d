"""slq2d is called like the Silq interpreter: the same options must give the
same output, the same messages and the same exit status."""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402

CLI = Path(__file__).resolve().parent / "probes" / "cli"


def segment_bytes(binary: Path, kind: int) -> int | None:
    """How much memory the segments of a kind of an ELF file for 64 bits take, or None if it is something else."""
    import struct
    data = binary.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01":
        return None
    offset, size, count = struct.unpack_from("<Q", data, 32)[0], *struct.unpack_from("<HH", data, 54)
    headers = [struct.unpack_from("<IIQQQQQQ", data, offset + k * size) for k in range(count)]
    return sum(header[6] for header in headers if header[0] == kind)


def writable_bytes(path):
    """How many bytes of a 64-bit ELF program are data that can be written
    (the sections with contents that are loaded writable), or None for
    another kind of file."""
    import struct
    data = Path(path).read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return None
    section_headers = struct.unpack_from("<Q", data, 0x28)[0]
    entry_size, entries = struct.unpack_from("<HH", data, 0x3A)
    total = 0
    for index in range(entries):
        at = section_headers + index * entry_size
        kind = struct.unpack_from("<I", data, at + 4)[0]
        flags = struct.unpack_from("<Q", data, at + 8)[0]
        size = struct.unpack_from("<Q", data, at + 0x20)[0]
        if kind == 1 and flags & 1 and flags & 2:  # PROGBITS, WRITE, ALLOC
            total += size
    return total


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

    def run_tool(self, tool, *arguments, stdin=""):
        ran = subprocess.run([tool, *arguments], cwd=CLI, text=True, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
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
            ("--check", "--run", "other.slq"),        # the frontend's own check of the functions, then the run
            # An expression that does not parse, or does not type.
            ("--run=1+",), ("--run=nope",), ("--run-on=3", "unit.slq"), ("--run-on-each=[1+]", "sum.slq"),
            # An order or a complement of numbers that have none.
            ("--run=(1+2·𝑖)<(3:!int[8])",), ("--run=(3:!uint[70])≥𝑖",), ("--run=~(1/2)",), ("--run=~(1.5:!ℝ)",), ("--run=~(3:!ℂ)",),
            ("--run=1", "missing.slq"),               # a file that cannot be read
        ]
        for arguments in cases:
            with self.subTest(arguments=arguments):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments), self.run_tool(self.tools.silq, *arguments))

    def test_colours_where_the_simulator_writes_them(self):
        # A message is in colour where it goes to a terminal, as the
        # simulator writes it, and not where TERM=dumb (an editor's shell).
        import pty

        def run_on_terminal(tool, term, *arguments):
            leader, follower = pty.openpty()
            try:
                ran = subprocess.run([tool, *arguments], cwd=CLI, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=follower,
                                     timeout=300, check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache"), "TERM": term})
                os.close(follower)
                follower = -1
                chunks = []
                while True:
                    try:
                        chunk = os.read(leader, 65536)
                    except OSError:
                        break
                    if not chunk:
                        break
                    chunks.append(chunk)
                return ran.returncode, ran.stdout, b"".join(chunks).replace(b"\r\n", b"\n")
            finally:
                if follower >= 0:
                    os.close(follower)
                os.close(leader)
        for term in ("xterm", "dumb"):
            for arguments in (("--run", "fails.slq"), ("--run=nope",)):
                with self.subTest(term=term, arguments=arguments):
                    expected = run_on_terminal(self.tools.silq, term, *arguments)
                    got = run_on_terminal(self.tools.slq2d, term, *arguments)
                    self.assertEqual(got, expected)
                    self.assertEqual(b"\x1b[" in got[2], term != "dumb")

    def test_a_failed_expression_is_in_the_exit_status(self):
        ours = self.run_tool(self.tools.slq2d, "--run=main()", "fails.slq")
        self.assertEqual(ours, self.run_tool(self.tools.silq, "--run=main()", "fails.slq"))
        self.assertEqual(ours[:2], (1, ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "--run", "fails.slq")[0], 1)

    def test_how_states_are_printed(self):
        options = [("--style=compact",), ("--coords=cartesian",), ("--fmt=compact-cartesian",), ("--top",), ("--top=2",),
                   ("--top=0",), ("--top=2", "--fmt=cartesian"), ("--top=1", "--style=compact"), ("--top=0", "--fmt=compact-cartesian"),
                   ("--style", "pretty", "--coords", "polar"), ("--print-format=json-stream",)]
        for chosen in options:
            for call in ("s1()", "s2()", "s3()", "s4()", "s5()"):
                with self.subTest(options=chosen, call=call):
                    arguments = [*chosen, f"--run={call}", "formats.slq"]
                    self.assertEqual(self.run_tool(self.tools.slq2d, *arguments), self.run_tool(self.tools.silq, *arguments))
        for call in ("v1()", "v2()", "v3()", "v4()"):
            with self.subTest(call=call):
                arguments = ["--print-format=json-stream", f"--run={call}", "formats.slq"]
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments), self.run_tool(self.tools.silq, *arguments))

    def test_a_file_from_the_standard_input(self):
        source = (CLI / "formats.slq").read_text(encoding="utf-8")
        failing = source.replace("print(3)", "print(4 div 0)")
        for arguments, text in ((("--run", "--stdin"), source), (("--run", "--stdin"), failing), (("--run", "--stdin-as=a/b.slq"), failing),
                                (("--run", "--stdin", "unit.slq"), source), (("--run=2+2", "--stdin"), source),
                                (("--summarize=[name]", "--stdin", "other.slq"), source)):
            with self.subTest(arguments=arguments, failing=text is failing):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments, stdin=text), self.run_tool(self.tools.silq, *arguments, stdin=text))
        self.assertEqual(self.run_tool(self.tools.slq2d, "--stdin", stdin=source)[:2], (0, "3\n([1,2],1,1)\n"))
        # With the language, which is another word or behind `=`: also of a program that is none of Silq.
        for arguments in (("--stdin", "silq", "--run"), ("--stdin", "slq"), ("--stdin=silq",), ("--stdin-as=x.slq",)):
            with self.subTest(arguments=arguments):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments, stdin=source)[:2], (0, "3\n([1,2],1,1)\n"))
        circuit = "OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] q; bit[2] b;\nx q[0]; cx q[0],q[1]; b=measure q;\n"
        for arguments in (("--stdin", "qasm", "--run"), ("--stdin=qasm3",), ("--stdin-as=bell.qasm",)):
            with self.subTest(arguments=arguments):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments, "--bits", stdin=circuit), (0, "[1,1]\n", ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "--stdin-as=bell.qasm", stdin="qubit[2] q;\nfoo q[0];\n")[2].splitlines()[0][:14], "bell.qasm:2:0:")

    def test_what_is_said_without_a_run(self):
        # Nothing runs: the frontend, which is Silq's, says it.
        cases = [("--summarize=[name,arg-arity,ret-arity]", "formats.slq"), ("--summarize=[name,]", "formats.slq", "other.slq"),
                 ("--summarize=[nme]", "formats.slq"), ("--summarize=name", "formats.slq"), ("--summarize=[name,ret-arity]", "--run=3+4"),
                 ("--compile", "sum.slq"), ("--compile=main", "sum.slq"), ("--compile", "--run", "unit.slq"), ("--run=2+3", "--compile"),
                 ("--compile=main", "-o", str(self.work / "compiled"), "sum.slq")]
        for arguments in cases:
            with self.subTest(arguments=arguments):
                self.assertEqual(self.run_tool(self.tools.slq2d, *arguments), self.run_tool(self.tools.silq, *arguments))

    def test_the_help_names_every_option_of_the_simulator(self):
        # A drop-in replacement takes every option of the simulator, and says so.
        import re
        def options(text):
            return {match[1] for match in re.finditer(r"^(--[a-z-]+)", text, re.M)}
        # (Both on standard error, with status 1.)
        code, said, theirs = self.run_tool(self.tools.silq, "--help")
        self.assertEqual((code, said), (1, ""))
        code, said, ours = self.run_tool(self.tools.slq2d, "--help")
        self.assertEqual((code, said), (1, ""))
        self.assertIn("--run-on-each", options(theirs))
        self.assertEqual(options(theirs) - options(ours), set())

    def test_wrong_values_of_options(self):
        for option in ("--style=x", "--coords=x", "--fmt=x-y", "--top=x", "--print-format=x", "--seed=x", "--check=x", "--summarize=x", "--style"):
            with self.subTest(option=option):
                ours = self.run_tool(self.tools.slq2d, "--run", "other.slq", option)
                self.assertEqual(ours, self.run_tool(self.tools.silq, "--run", "other.slq", option))
                self.assertEqual(ours[:2], (1, ""))

    def test_main_function_and_extra_expressions(self):
        self.assertEqual(self.run_tool(self.tools.slq2d, "--main-function=second", "other.slq"), (0, "2\n", ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "--run=main()", "--and-run=second()", "other.slq"), (0, "1\n2\n", ""))
        self.assertEqual(self.run_tool(self.tools.slq2d, "other.slq"), (0, "1\n", ""))  # runs `main` by default

    def test_seed_makes_a_run_repeatable(self):
        first = self.run_tool(self.tools.slq2d, "--run=measure(state())", "--seed=7", "--repeat=40", "other.slq")
        again = self.run_tool(self.tools.slq2d, "--run=measure(state())", "--seed=7", "--repeat=40", "other.slq")
        self.assertEqual(first, again)
        self.assertEqual(set(first[1].split()), {"0", "1"})

    def test_what_cannot_be_written(self):
        folder = self.work / "folder"
        folder.mkdir()
        (self.work / "file").write_text("", encoding="utf-8")
        (self.work / "one.hqir").write_text("", encoding="utf-8")
        for option in ("--exe", "--emit-d", "--error-json"):
            for path, why in ((folder, "it is a directory"), (folder / "no" / "x", f"there is no directory {folder / 'no'}"), (self.work / "file" / "x", f"{self.work / 'file'} is no directory")):
                for program in ("other.slq", "one.hqir"):
                    with self.subTest(option=option, path=str(path), program=program):
                        self.assertEqual(self.run_tool(self.tools.slq2d, f"{option}={path}", program), (1, "", f"slq2d: cannot write {path}: {why}\n"))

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
        # What such a program can rely on: the functions, and all that is
        # told of an error, as text.
        (self.work / "slqmain.d").write_text(self.run_tool(self.tools.slq2d, "--emit-d", "--root=tenth", "nomain.slq")[1], encoding="utf-8")
        (self.work / "around.d").write_text("""import slqmain, std.stdio;
void main(){
    write(slq_tenth(Z(2)).toString());
    try slq_tenth(Z(0));
    catch(SlqError e) write("|", e.msg, "|", e.rendered);
}
""", encoding="utf-8")
        compiler = self.run_tool(self.tools.slq2d, "--help")[2].rsplit("the D compiler is ", 1)[1].strip()
        subprocess.run([compiler, "-of=around", "around.d", "slqmain.d"], cwd=self.work, check=True)
        self.assertEqual(self.run_tool(str(self.work / "around")),
                         (0, "5|division by zero|nomain.slq:2:24: error: division by zero\ndef tenth(n:!ℕ){ return 10 div n; }\n                        ^───────\n", ""))
        # One that runs ghosts has two versions, and is a function of its name all the same.
        module = self.run_tool(self.tools.slq2d, "--emit-d", "--root=stepped", "nomain.slq")[1]
        self.assertIn("(bool slqW=true)(", module)
        (self.work / "slqmain.d").write_text(module, encoding="utf-8")
        (self.work / "around.d").write_text("""import slqmain, std.stdio, std.traits;
void main(){
    Parameters!slq_stepped[1] n=Z(3);
    auto step=&slq_stepped;
    foreach(q;0..3) write(step(q&1,n)," ");
    try step(0,Z(0));
    catch(SlqError e) write(e.msg);
}
""", encoding="utf-8")
        subprocess.run([compiler, "-of=around", "around.d", "slqmain.d"], cwd=self.work, check=True)
        self.assertEqual(self.run_tool(str(self.work / "around")), (0, "3 2 3 result of sub is negative", ""))
        # Also as a header that the D compiler makes of them, which holds the
        # functions that are put where they are called.
        apart = self.work / "apart"
        apart.mkdir()
        (apart / "slqmain.d").write_text(self.run_tool(self.tools.slq2d, "--emit-d", "--root=counted", "nomain.slq")[1], encoding="utf-8")
        subprocess.run([compiler, "-c", "-H", "-Hf=slqmain.di", "-of=slqmain.o", "slqmain.d"], cwd=apart, check=True)
        (apart / "slqmain.d").rename(apart / "gone.d")
        (apart / "header.d").write_text("import slqmain, std.stdio;\nvoid main(){ write(slq_counted(Z(20)).toString()); }\n", encoding="utf-8")
        subprocess.run([compiler, "-of=header", "header.d", "slqmain.o"], cwd=apart, check=True)
        self.assertEqual(self.run_tool(str(apart / "header")), (0, "4", ""))
        binary = self.work / "nothing"
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--exe={binary}", "--root=notmain", "nomain.slq"), (0, "", ""))
        self.assertEqual(self.run_tool(str(binary)), (0, "", ""))

    def test_functions_as_an_object_file(self):
        # The same functions as an object file for another program, compiled as a whole or in parts, with their declarations
        # beside it: also one that has two versions, and one that is put in place of its calls.
        compiler = self.run_tool(self.tools.slq2d, "--help")[2].rsplit("the D compiler is ", 1)[1].strip()
        for parts in ("1", "3:0"):
            with self.subTest(parts=parts), mock.patch.dict(os.environ, {"SLQ2D_PARTS": parts, "SLQ2D_PARTS_SHOW": "1"}):
                folder = self.work / f"object{parts[0]}"
                folder.mkdir()
                roots = [f"--root={name}" for name in ("notmain", "tenth", "counted", "stepped")]
                self.assertEqual(self.run_tool(self.tools.slq2d, f"--object={folder / 'functions.o'}", *roots, "nomain.slq"), (0, "", ""))
                self.assertEqual(sorted(file.name for file in folder.iterdir()), ["functions.o", "slqmain.di", "slqrt.di"])
                (folder / "around.d").write_text("""import slqmain, std.stdio, std.traits;
void main(){
    Parameters!slq_stepped[1] n=Z(3);
    auto step=&slq_stepped;
    foreach(q;0..3) write(step(q&1,n)," ");
    try step(0,Z(0));
    catch(SlqError e) write(e.msg);
    write(" ", slq_notmain(), " ", slq_counted(Z(20)).toString(), " ", slq_tenth(Z(2)).toString());
    try slq_tenth(Z(0));
    catch(SlqError e) write("|", e.msg, "|", e.rendered);
}
""", encoding="utf-8")
                subprocess.run([compiler, "-of=around", "around.d", "functions.o"], cwd=folder, check=True)
                self.assertEqual(self.run_tool(str(folder / "around")),
                                 (0, "3 2 3 result of sub is negative 1 4 5|division by zero|nomain.slq:2:24: error: division by zero\n"
                                     "def tenth(n:!ℕ){ return 10 div n; }\n                        ^───────\n", ""))
        code, _, error = self.run_tool(self.tools.slq2d, f"--object={self.work / 'none.o'}", "--run=second()", "other.slq")
        self.assertEqual(code, 1)
        self.assertIn("--exe is for that", error)

    def test_functions_called_on_threads_with_small_stacks(self):
        # What functions keep from one call to the next, such as the arguments for which nothing in a block that no basis state takes
        # fails, belongs to the thread that calls them. It is a pointer for each: what a thread has of its own is a part of its stack,
        # and once that of a large program was 60 KB, all of what some libraries give the threads that they start.
        compiler = self.run_tool(self.tools.slq2d, "--help")[2].rsplit("the D compiler is ", 1)[1].strip()
        folder = self.work / "threads"
        folder.mkdir()
        count = 60
        (folder / "many.slq").write_text("".join(
            f"def low{k}(const xs:!ℕ[],k:!ℕ):!uint[8]{{ return (xs[k]%{k + 2}) as !uint[8]; }}\n"
            f"def step{k}(x:!𝔹,const xs:!ℕ[],k:!ℕ){{ y:=0:uint[8]; z:=x:𝔹; if z {{ y+=low{k}(xs,k); }} return measure(z,y)[1]; }}\n" for k in range(count)), encoding="utf-8")
        roots = [f"--root=step{k}" for k in range(count)]
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--object={folder / 'functions.o'}", *roots, str(folder / "many.slq")), (0, "", ""))
        calls = "".join(f"    sum+=slq_step{k}(1,xs,Z(turn%3));\n" for k in range(count))
        (folder / "around.d").write_text(f"""import slqmain, std.stdio, core.thread;
ulong work(){{
    Z[] xs=[Z(100),Z(201),Z(302)];
    ulong sum=0;
    foreach(turn;0..200) {{
{calls}    }}
    return sum;
}}
void main(){{
    ulong[4] sums;
    Thread[] threads;
    foreach(k;0..4) threads~=(size_t k)=>new Thread((){{ sums[k]=work(); }},65536);
    foreach(t;threads) t.start();
    foreach(t;threads) t.join();
    immutable alone=work();
    foreach(s;sums) assert(s==alone);
    write(alone);
}}
""".replace("threads~=(size_t k)=>new Thread((){ sums[k]=work(); },65536);", "threads~=((size_t k)=>new Thread((){ sums[k]=work(); },65536))(k);"), encoding="utf-8")
        subprocess.run([compiler, "-of=around", "around.d", "functions.o"], cwd=folder, check=True)
        expected = sum((100 + 101 * (turn % 3)) % (k + 2) for turn in range(200) for k in range(count))
        self.assertEqual(self.run_tool(str(folder / "around")), (0, str(expected), ""))
        own = segment_bytes(folder / "around", 7)  # (PT_TLS)
        if own is not None:
            self.assertLess(own, 4500)

    def test_the_programs_are_for_windows_as_well(self):
        # What --emit-d writes compiles for Windows with nothing but D's own library, whose modules for POSIX are empty there:
        # a program of Silq and a circuit, which is a table that the program reads.
        compiler = self.run_tool(self.tools.slq2d, "--help")[2].rsplit("the D compiler is ", 1)[1].strip()
        if "LDC" not in subprocess.run([compiler, "--version"], text=True, stdout=subprocess.PIPE, check=True).stdout:
            self.skipTest("the D compiler has one target")
        (self.work / "coin.slq").write_text("def main(){ x:=H(0:𝔹); y:=0:uint[9]; if x { y+=300; } return (measure(x),y); }\n", encoding="utf-8")
        (self.work / "bell.qasm").write_text("OPENQASM 3;\ninclude \"stdgates.inc\";\nqubit[2] q; bit[2] b;\nh q[0]; cx q[0],q[1]; b=measure q;\n", encoding="utf-8")
        for source in ("coin.slq", "bell.qasm"):
            with self.subTest(source=source):
                self.assertEqual(self.run_tool(self.tools.slq2d, f"--emit-d={self.work / 'windows.d'}", str(self.work / source)), (0, "", ""))
                ran = subprocess.run([compiler, "-mtriple=x86_64-windows-msvc", "-J.", "-c", "-o-", "windows.d"], cwd=self.work, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
                self.assertEqual((ran.returncode, ran.stdout), (0, ""))

    def test_the_same_program_every_time(self):
        # What slq2d writes for a program does not depend on where in memory things are. Tables of what is worked
        # out once for an expression once had the addresses of expressions as keys: a copy of a type's width that was
        # gone could leave its address to another expression, which was then taken for it. In Silq's
        # qft_general.slq that made `log₂(N)` in a width a call of `ceil`, in two runs of eight.
        tests = Path(__file__).resolve().parent.parent / "silq" / "test"
        programs = set()
        for _ in range(8):
            ran = subprocess.run([self.tools.slq2d, "--emit-d", "--run", "qft_general.slq"], cwd=tests, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, timeout=300, check=False, env={**os.environ, "SLQ2D_CACHE": str(self.work / "cache")})
            self.assertEqual(ran.returncode, 0, ran.stderr[:2000])
            programs.add(ran.stdout)
        self.assertEqual(len(programs), 1)

    def test_tables_are_read_only_data(self):
        # A table of numbers of the top level is data that nothing writes. If
        # the D compiler put it where data can be written, the collector
        # would scan all of it in every collection (LDC does that with an
        # array initializer of a variable of a module, whatever its type, so
        # the table is written as an expression of an immutable type).
        count = 60000
        numbers = ",".join(str((i * 2654435761) % 1000003) for i in range(count))
        source = self.work / "table.slq"
        source.write_text(f"table:=[{numbers}]:!uint[32][];\ndef main()⇒table[3]+table[{count - 1}];\n", encoding="utf-8")
        reference = self.run_tool(self.tools.silq, "--run", str(source))
        binary = self.work / "table"
        self.assertEqual(self.run_tool(self.tools.slq2d, f"--exe={binary}", str(source)), (0, "", ""))
        self.assertEqual(self.run_tool(str(binary)), reference)
        writable = writable_bytes(binary)
        if writable is None:
            self.skipTest("the program is not a 64-bit ELF file: its sections are not looked at")
        self.assertLess(writable, count * 8)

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
        # (`--trace` was, once.)
        self.assertEqual(self.run_tool(self.tools.slq2d, "--trace", "--run", "other.slq"), self.run_tool(self.tools.silq, "--trace", "--run", "other.slq"))
        # What slq2d cannot translate: a function that calls itself with another type each time, as often as only the running program knows.
        code, out, err = self.run_tool(self.tools.slq2d, "--run=refused()", "other.slq")
        self.assertEqual((code, out), (3, ""))
        self.assertIn("slq2d: unsupported", err)
        # (Such cases once: a quantum array from a function with gates, a `return` under a quantum condition inside a loop, a union that binds one of two types,
        # a function that calls itself with another type a known number of times.)
        for call in ("ghz(3)", "earlier()", "either()", "deep()"):
            self.assertEqual(self.run_tool(self.tools.slq2d, f"--run={call}", "other.slq"), self.run_tool(self.tools.silq, f"--run={call}", "other.slq"))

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
