"""Run zero-argument lifted Silq entry points through the Silq interpreter and
through slq2d + a D compiler, so callers can require the results to agree.

Reusable from other projects: load this file and call `find_tools()` once.
"""
from __future__ import annotations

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
    library: str | None  # None: use the directory slq2d was built against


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
    if not library and os.environ.get("SILQ_SRC"):
        library = str(Path(os.environ["SILQ_SRC"]) / "library")
    if library:
        if not Path(library, "prelude.slq").is_file():
            raise unittest.SkipTest(f"Silq library not found at {library}; set SILQ_SRC or SILQ_LIBRARY")
        library = str(Path(library).resolve())
    # The tools are run from other working directories: keep absolute paths.
    return Tools(str(Path(silq).absolute()), str(Path(slq2d).resolve()), dc, library)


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


def interpret(tools: Tools, cwd: Path, source: str, entry: str, timeout: int = 300) -> str:
    """Return the interpreter's combined output for `measure(entry())`.

    Its exit status is 0 even for a runtime error, so inspect the text."""
    return interpret_expression(tools, cwd, [source], f"measure({entry}())", timeout)


def interpret_expression(tools: Tools, cwd: Path, sources: list[str], expression: str, timeout: int = 300) -> str:
    """Return the combined output of `silq --run=expression sources...`."""
    result = subprocess.run(
        [tools.silq, f"--run={expression}", *sources],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=timeout, check=False,
    )
    return result.stdout


def build(tools: Tools, work: Path, cwd: Path, source: str, entries: list[str], tag: str) -> Path:
    """Emit D for `entries` and compile it; raise AssertionError with the tool's
    message if slq2d rejects the source or the D does not compile."""
    return _emit_and_compile(tools, work, cwd, [source, *entries], tag)


def build_expression(tools: Tools, work: Path, cwd: Path, sources: list[str], expression: str, tag: str) -> Path:
    """As `build`, for `slq2d --run=expression sources...`."""
    return _emit_and_compile(tools, work, cwd, [f"--run={expression}", *sources], tag)


def _emit_and_compile(tools: Tools, work: Path, cwd: Path, arguments: list[str], tag: str) -> Path:
    d_file = work / f"{tag}.d"
    options = [f"--library={tools.library}"] if tools.library else []
    emitted = subprocess.run(
        [tools.slq2d, *options, "-o", str(d_file), *arguments],
        cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False,
    )
    if emitted.returncode:
        raise AssertionError(f"slq2d rejected {arguments}:\n{emitted.stderr}")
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
                        sources: list[str], expressions: list[str], tag: str) -> None:
    """Assert that `slq2d --run=e1 --run=e2 ...` prints exactly what `silq
    --run=e` prints for each expression in turn. A result can take several
    lines: an unmeasured superposition is printed one term per line."""
    binary = _emit_and_compile(tools, work, cwd, [*(f"--run={e}" for e in expressions), *sources], tag)
    ran = run_binary(binary)
    case.assertEqual(ran.returncode, 0, f"emitted D failed: {ran.stderr}")
    rest = ran.stdout
    for expression in expressions:
        with case.subTest(expression=expression):
            reference = interpret_expression(tools, cwd, sources, expression)
            case.assertNotIn("error", reference, f"interpreter failed on {expression}")
            case.assertEqual(rest[:len(reference)], reference)
        rest = rest[len(reference):]
    case.assertEqual(rest, "")


def compare_fault(case: unittest.TestCase, tools: Tools, work: Path, cwd: Path,
                  source: str, entry: str, tag: str, message: str = "index out of bounds") -> None:
    """Assert that the entry faults with `message` on both sides."""
    case.assertIn(message, interpret(tools, cwd, source, entry))
    ran = run_binary(build(tools, work, cwd, source, [entry], tag))
    case.assertNotEqual(ran.returncode, 0)
    case.assertIn(message, ran.stderr)
    case.assertEqual(ran.stdout, "")
