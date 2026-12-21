"""Run zero-argument lifted Silq entry points through the Silq interpreter and
through slq2d + a D compiler, so callers can require the results to agree.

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
    slq2d: str
    dc: str
    library: str


def find_tools() -> Tools:
    """Locate the tools from SILQ, SLQ2D, DC and SILQ_SRC/SILQ_LIBRARY, or raise
    unittest.SkipTest naming the one that is missing."""
    silq = shutil.which(os.environ.get("SILQ") or "silq")
    if silq is None:
        raise unittest.SkipTest("Silq executable not found; set SILQ")
    slq2d = shutil.which(os.environ.get("SLQ2D") or str(REPO / "build" / "slq2d"))
    if slq2d is None:
        raise unittest.SkipTest("slq2d not built; run `make SILQ_SRC=...` or set SLQ2D")
    dc = find_d_compiler()
    if dc is None:
        raise unittest.SkipTest("no D compiler found; set DC or SILQ_SRC")
    library = os.environ.get("SILQ_LIBRARY")
    if not library:
        source = os.environ.get("SILQ_SRC")
        base = Path(source) if source else Path(silq).resolve().parent
        library = str(base / "library")
    if not Path(library, "prelude.slq").is_file():
        raise unittest.SkipTest(f"Silq library not found at {library}; set SILQ_SRC or SILQ_LIBRARY")
    # The tools are run from other working directories: keep absolute paths.
    return Tools(str(Path(silq).absolute()), str(Path(slq2d).resolve()), dc, str(Path(library).resolve()))


def find_d_compiler() -> str | None:
    """DC if set; else the LDC that the Silq checkout names in version-ldc.txt;
    else ldmd2, ldc2 or dmd on PATH. All three accept `-of=` and `-od=`."""
    explicit = os.environ.get("DC")
    if explicit:
        found = shutil.which(explicit)
        return str(Path(found).absolute()) if found else None
    source = os.environ.get("SILQ_SRC")
    if source:
        version_file = Path(source, "version-ldc.txt")
        version = version_file.read_text().strip() if version_file.is_file() else ""
        for candidate in sorted(Path(source).glob(f"ldc2-{version}*/bin/ldmd2")):
            return str(candidate.resolve())
    for name in ("ldmd2", "ldc2", "dmd"):
        found = shutil.which(name)
        if found:
            return found
    return None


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
    """Emit D for `entries` and compile it; raise AssertionError with the tool's
    message if slq2d rejects the source or the D does not compile."""
    emitted = subprocess.run(
        [tools.slq2d, tools.library, source, *entries],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
    )
    if emitted.returncode:
        raise AssertionError(f"slq2d rejected {source} {entries}:\n{emitted.stderr}")
    d_file = work / f"{tag}.d"
    d_file.write_text(emitted.stdout, encoding="utf-8")
    binary = work / tag
    compiled = subprocess.run(
        [tools.dc, f"-of={binary}", f"-od={work}", str(d_file)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
    )
    if compiled.returncode:
        raise AssertionError(f"D compiler failed on {tag}:\n{(compiled.stderr or compiled.stdout)[:2000]}")
    return binary


def run_binary(binary: Path, timeout: int = 300) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(binary)], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=timeout, check=False,
    )


def compare_values(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                   source: str, entries: list[str], tag: str) -> None:
    """Assert that every entry gives the same value in D as in the interpreter."""
    ran = run_binary(build(tools, work, cwd, source, entries, tag))
    case.assertEqual(ran.returncode, 0, f"emitted D failed: {ran.stderr}")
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
