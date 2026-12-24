"""Run Silq through the interpreter and through slq2d, so that callers can
require the two to agree.

Reusable from other projects: load this file and call `find_tools()` once.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import unittest
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


@dataclass
class Tools:
    silq: str
    slq2d: str


def find_tools() -> Tools:
    """Locate the interpreter (SILQ, else the pinned checkout's, else `silq` on
    PATH) and slq2d (SLQ2D, else this repository's build), or raise
    unittest.SkipTest naming the one that is missing. slq2d knows its own
    Silq library and D compiler."""
    pinned = REPO / "silq" / "silq"
    silq = shutil.which(os.environ.get("SILQ") or (str(pinned) if pinned.is_file() else "silq"))
    if silq is None:
        raise unittest.SkipTest("Silq interpreter not found; run `make interpreter` or set SILQ")
    slq2d = shutil.which(os.environ.get("SLQ2D") or str(REPO / "build" / "slq2d"))
    if slq2d is None:
        raise unittest.SkipTest("slq2d not built; run `make` or set SLQ2D")
    # The tools are run from other working directories: keep absolute paths.
    return Tools(str(Path(silq).absolute()), str(Path(slq2d).resolve()))


def interpret(tools: Tools, cwd: Path, source: str, entry: str, timeout: int = 300) -> str:
    """Return the interpreter's combined output for `measure(entry())`."""
    return interpret_expression(tools, cwd, [source], f"measure({entry}())", timeout)


def interpret_expression(tools: Tools, cwd: Path, sources: list[str], expression: str, timeout: int = 300) -> str:
    """Return the combined output of `silq --run=expression sources...`,
    without the frontend's warnings, each of which is the message, the line of
    the source and a line that marks the place in it. The same is not run
    twice: slq2d's programs are compared with it under several settings."""
    states = [(Path(cwd) / source).stat() for source in sources]
    key = (tools.silq, str(cwd), tuple(sources), expression, tuple((s.st_mtime_ns, s.st_size) for s in states))
    if key not in INTERPRETED:
        result = subprocess.run(
            [tools.silq, f"--run={expression}", *sources],
            cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=timeout, check=False,
        )
        INTERPRETED[key] = re.sub(r"(?m)^\S+:\d+:\d+: warning: .*\n.*\n *\^─*\n", "", result.stdout)
    return INTERPRETED[key]


INTERPRETED: dict[tuple, str] = {}


def build(tools: Tools, work: Path, cwd: Path, source: str, entries: list[str], tag: str) -> Path:
    """Build a program that prints `measure(entry())` for each entry, one per line."""
    return build_expressions(tools, work, cwd, [source], [f"measure({entry}())" for entry in entries], tag)


def build_expression(tools: Tools, work: Path, cwd: Path, sources: list[str], expression: str, tag: str) -> Path:
    """Build the program `slq2d --run=expression sources...` would run."""
    return build_expressions(tools, work, cwd, sources, [expression], tag)


def build_expressions(tools: Tools, work: Path, cwd: Path, sources: list[str], expressions: list[str], tag: str) -> Path:
    """Build one program that prints each expression in turn."""
    runs = [f"--run={expressions[0]}", *(f"--and-run={e}" for e in expressions[1:])]
    return _emit_and_compile(tools, work, cwd, [*runs, *sources], tag)


def _emit_and_compile(tools: Tools, work: Path, cwd: Path, arguments: list[str], tag: str) -> Path:
    binary = work / tag
    built = subprocess.run(
        [tools.slq2d, f"--exe={binary}", *arguments],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600, check=False,
    )
    if built.returncode != 0:
        raise AssertionError(f"slq2d rejected {arguments}:\n{built.stderr}")
    return binary


def run_binary(binary: Path, settings: dict[str, str] | None = None, timeout: int = 300) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(binary)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=timeout, check=False, env={**os.environ, **(settings or {})},
    )


def compare_values(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                   source: str, entries: list[str], tag: str) -> None:
    """Assert that every entry prints exactly the same line in D as in the interpreter."""
    ran = run_binary(build(tools, work, cwd, source, entries, tag))
    case.assertEqual(ran.returncode, 0, f"emitted D failed: {ran.stderr}")
    lines = ran.stdout.strip().splitlines()
    case.assertEqual(len(lines), len(entries))
    for entry, line in zip(entries, lines):
        with case.subTest(source=source, entry=entry):
            reference = interpret(tools, cwd, source, entry)
            case.assertNotIn("error", reference, f"interpreter failed on {entry}")
            case.assertEqual(line, reference.rstrip("\n"))


def compare_expressions(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                        sources: list[str], expressions: list[str], tag: str, settings: dict[str, str] | None = None) -> None:
    """Assert that `slq2d --run=e1 --run=e2 ...` prints exactly what `silq
    --run=e` prints for each expression in turn. A result can take several
    lines: an unmeasured superposition is printed one term per line.
    (`settings`: variables of the environment for the program of slq2d.)"""
    ran = run_binary(build_expressions(tools, work, cwd, sources, expressions, tag), settings)
    case.assertEqual(ran.returncode, 0, f"emitted D failed: {ran.stderr}")
    rest = ran.stdout
    for expression in expressions:
        with case.subTest(expression=expression):
            reference = interpret_expression(tools, cwd, sources, expression)
            case.assertNotIn("error", reference, f"interpreter failed on {expression}")
            case.assertEqual(rest[:len(reference)], reference)
        rest = rest[len(reference):]
    case.assertEqual(rest, "")


SUBSCRIPTS = "₀₁₂₃₄₅₆₇₈₉"


def renumbered(output: str) -> str:
    """The output with the references of every `dump` in it numbered by where
    they first appear among its variables, and the terms of its state in the
    order of the values that these have. Two dumps that are alike but for the
    numbers become the same text."""
    lines, done = output.split("\n"), []
    while lines:
        if lines[0] != "/────────":
            done.append(lines.pop(0))
            continue
        end = lines.index("────────/")
        block, lines = lines[:end], lines[end + 1:]
        middle = block.index("VARIABLES")
        variables, terms = block[middle + 1:], [line for line in block[2:middle] if line]
        numbers: dict[str, int] = {}
        for old in re.findall(r"ref\((\d+)\)", "\n".join(variables)):
            numbers.setdefault(old, len(numbers))
        rows = []
        for term in terms:
            amplitude, kets = term.lstrip("+ ").split("·", 1) if len(terms) > 1 else term.split("·", 1)
            row = []
            for ket in [] if kets == "|⟩" else kets.split("⊗"):
                value, old = re.fullmatch(rf"\|(.*)⟩([{SUBSCRIPTS}]+)", ket).groups()
                old = "".join(str(SUBSCRIPTS.index(digit)) for digit in old)
                row.append((numbers.setdefault(old, len(numbers)), value))
            rows.append((sorted(row), amplitude))
        done += ["DUMP"] + [f"{amplitude} {row}" for row, amplitude in sorted(rows)]
        done += [re.sub(r"ref\((\d+)\)", lambda found: f"ref({numbers[found[1]]})", line) for line in variables]
    return "\n".join(done)


def compare_dumps(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                  sources: list[str], expressions: list[str], tag: str, settings: dict[str, str] | None = None) -> None:
    """Like `compare_expressions`, up to the numbers of the references in what
    `dump` prints: slq2d's are its own."""
    ran = run_binary(build_expressions(tools, work, cwd, sources, expressions, tag), settings)
    case.assertEqual(ran.returncode, 0, f"emitted D failed: {ran.stderr}")
    rest = renumbered(ran.stdout)
    for expression in expressions:
        with case.subTest(expression=expression):
            reference = renumbered(interpret_expression(tools, cwd, sources, expression))
            case.assertNotIn("error", reference, f"interpreter failed on {expression}")
            case.assertIn("DUMP", reference)
            case.assertEqual(rest[:len(reference)], reference)
        rest = rest[len(reference):]
    case.assertEqual(rest, "")


def compare_traces(case: unittest.TestCase, tools: Tools, cwd: Path, source: str, expressions: list[str]) -> None:
    """Assert that a run with `--trace` shows the same statements and states, up
    to the numbers of the references, and ends in the same way."""
    for expression in expressions:
        with case.subTest(expression=expression):
            said = []
            for tool in (tools.silq, tools.slq2d):
                ran = subprocess.run([tool, f"--run={expression}", "--trace", source], cwd=cwd, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
                said.append((ran.returncode, renumbered(ran.stdout), ran.stderr))
            case.assertIn("STATEMENT", said[0][1])
            case.assertEqual(said[1], said[0])


def compare_failures(case: unittest.TestCase, tools: Tools, cwd: Path, source: str,
                     calls: list[tuple[str, str]], options: tuple[str, ...] = (), places: bool = True) -> None:
    """Assert that each call fails on both sides with the message (what the
    first line with `error: ` says), with the same exit status and the same
    output before it; and in the same place, in the same calls, unless
    `places` is false."""
    def said(ran: subprocess.CompletedProcess) -> str | None:
        for line in ran.stderr.splitlines():
            if "error: " in line:
                return line[line.index("error: ") + len("error: "):]
        return None
    for call, message in calls:
        with case.subTest(call=call):
            reference, ours = [subprocess.run([tool, *options, f"--run={call}", source], cwd=cwd, text=True, stdout=subprocess.PIPE,
                                              stderr=subprocess.PIPE, timeout=300, check=False) for tool in (tools.silq, tools.slq2d)]
            case.assertEqual(said(reference), message)
            case.assertEqual(said(ours), message)
            case.assertEqual((ours.returncode, ours.stdout), (reference.returncode, reference.stdout))
            if places:
                # (Each tool names its own copy of the library.)
                case.assertEqual(*[re.sub(r"\S*/library/", "library/", ran.stderr) for ran in (ours, reference)])


def compare_fault(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                  source: str, entry: str, tag: str, message: str = "index out of bounds") -> None:
    """Assert that the entry faults with `message` on both sides."""
    case.assertIn(message, interpret(tools, cwd, source, entry))
    ran = run_binary(build(tools, work, cwd, source, [entry], tag))
    case.assertNotEqual(ran.returncode, 0)
    case.assertIn(message, ran.stderr)
    case.assertEqual(ran.stdout, "")
