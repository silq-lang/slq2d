"""Run zero-argument lifted Silq entry points through the Silq interpreter and
through slq2c + a C compiler, so callers can require the results to agree.

Reusable from other projects: load this file and call `find_tools()` once.
"""
from __future__ import annotations

import ast
import os
import shutil
import subprocess
import unittest
from dataclasses import dataclass
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


@dataclass
class Tools:
    silq: str
    slq2c: str
    cc: str
    library: str


def find_tools() -> Tools:
    """Locate the tools from SILQ, SLQ2C, CC and SILQ_SRC/SILQ_LIBRARY, or raise
    unittest.SkipTest naming the one that is missing."""
    silq = shutil.which(os.environ.get("SILQ") or "silq")
    if silq is None:
        raise unittest.SkipTest("Silq executable not found; set SILQ")
    slq2c = shutil.which(os.environ.get("SLQ2C") or str(REPO / "build" / "slq2c"))
    if slq2c is None:
        raise unittest.SkipTest("slq2c not built; run `make SILQ_SRC=...` or set SLQ2C")
    cc = shutil.which(os.environ.get("CC") or "cc")
    if cc is None:
        raise unittest.SkipTest("no C compiler found; set CC")
    library = os.environ.get("SILQ_LIBRARY")
    if not library:
        source = os.environ.get("SILQ_SRC")
        base = Path(source) if source else Path(silq).resolve().parent
        library = str(base / "library")
    if not Path(library, "prelude.slq").is_file():
        raise unittest.SkipTest(f"Silq library not found at {library}; set SILQ_SRC or SILQ_LIBRARY")
    # The tools are run from other working directories: keep absolute paths.
    return Tools(str(Path(silq).absolute()), str(Path(slq2c).resolve()), cc, str(Path(library).resolve()))


def to_lists(value):
    """Silq prints mixed tuples with parentheses and uniform ones with brackets;
    compare shape-insensitively."""
    if isinstance(value, (list, tuple)):
        return [to_lists(item) for item in value]
    return int(value)


def interpret(tools: Tools, cwd: Path, source: str, entry: str, timeout: int = 300) -> str:
    """Return the interpreter's combined output for `measure(entry())`.

    Its exit status is 0 even for a runtime error, so inspect the text."""
    result = subprocess.run(
        [tools.silq, f"--run=measure({entry}())", source],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=timeout, check=False,
    )
    return result.stdout


def build(tools: Tools, work: Path, cwd: Path, source: str, entries: list[str], tag: str) -> Path:
    """Emit C for `entries` and compile it; raise AssertionError with the tool's
    message if slq2c rejects the source or the C does not compile."""
    emitted = subprocess.run(
        [tools.slq2c, tools.library, source, *entries],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
    )
    if emitted.returncode:
        raise AssertionError(f"slq2c rejected {source} {entries}:\n{emitted.stderr}")
    c_file = work / f"{tag}.c"
    c_file.write_text(emitted.stdout, encoding="utf-8")
    binary = work / tag
    compiled = subprocess.run(
        [tools.cc, "-O1", "-o", str(binary), str(c_file)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
    )
    if compiled.returncode:
        raise AssertionError(f"C compiler failed on {tag}:\n{compiled.stderr[:2000]}")
    return binary


def run_binary(binary: Path, timeout: int = 300) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(binary)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=timeout, check=False,
    )


def compare_values(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                   source: str, entries: list[str], tag: str) -> None:
    """Assert that every entry gives the same value in C as in the interpreter."""
    ran = run_binary(build(tools, work, cwd, source, entries, tag))
    case.assertEqual(ran.returncode, 0, f"emitted C failed: {ran.stderr}")
    lines = ran.stdout.strip().splitlines()
    case.assertEqual(len(lines), len(entries))
    for entry, line in zip(entries, lines):
        with case.subTest(source=source, entry=entry):
            reference = interpret(tools, cwd, source, entry)
            case.assertNotIn("error", reference, f"interpreter failed on {entry}")
            case.assertEqual(to_lists(ast.literal_eval(line)), to_lists(ast.literal_eval(reference.strip())))


def compare_fault(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                  source: str, entry: str, tag: str, message: str = "index out of bounds") -> None:
    """Assert that the entry faults with `message` on both sides."""
    case.assertIn(message, interpret(tools, cwd, source, entry))
    ran = run_binary(build(tools, work, cwd, source, [entry], tag))
    case.assertNotEqual(ran.returncode, 0)
    case.assertIn(message, ran.stderr)
    case.assertEqual(ran.stdout, "")
