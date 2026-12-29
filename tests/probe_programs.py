#!/usr/bin/env python3
"""Writes a small program for each function without parameters in `tests/probes`, for `random_changes.py` to change.

    python3 tests/probe_programs.py DIRECTORY

A program has the function, what the function needs of its file, and a `main` that returns what it gives. There are more than four
thousand, most of them a few lines: what a change breaks in one of them is easy to read, and they use the parts of the language
that slq2d has got wrong before.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

NAME = re.compile(r"[^\W\d]\w*'*")
DEFINITION = re.compile(r"^(?:def|dat) ([^\W\d]\w*'*)|^([^\W\d]\w*'*)\s*(?::[^=;{}]*)?:=")


def parts(text: str) -> list[str]:
    """The declarations of a file, each with the lines that go on in it."""
    found: list[list[str]] = []
    for line in text.split("\n"):
        if line.startswith("//"):
            continue
        starts = line and not line[0].isspace() and line[0] not in "})]" and not re.match(r"else|⇒|\{", line)
        if starts:
            found.append([line])
        elif found:
            found[-1].append(line)
    return ["\n".join(lines).rstrip() for lines in found]


def programs(text: str):
    """For each function without parameters, its name and the program."""
    declared = parts(text)
    where: dict[str, int] = {}
    for k, part in enumerate(declared):
        first = DEFINITION.search(part)
        if first:
            where.setdefault(first[1] or first[2], k)
        for more in re.finditer(r"(?:^|[};] ?)def ([^\W\d]\w*'*)", part):  # (several definitions on a line stay together)
            where.setdefault(more[1], k)
    imports = {k for k, part in enumerate(declared) if part.startswith("import")}
    names = [set(NAME.findall(part)) for part in declared]
    for k, part in enumerate(declared):
        entry = re.match(r"def ([^\W\d]\w*'*)\(\)", part)
        if not entry or entry[1] == "main":
            continue
        needed, todo = {k} | imports, [k]
        while todo:
            for name in names[todo.pop()]:
                other = where.get(name)
                if other is not None and other not in needed:
                    needed.add(other)
                    todo.append(other)
        body = "\n".join(declared[j] for j in sorted(needed))
        yield entry[1], f"// args: --run\n{body}\ndef main(){{ return {entry[1]}(); }}\n"


def main() -> int:
    out, count = Path(sys.argv[1]), 0
    out.mkdir(parents=True, exist_ok=True)
    probes = Path(__file__).resolve().parent / "probes"
    for path in sorted(probes.rglob("*.slq")):
        for name, program in programs(path.read_text(encoding="utf-8")):
            (out / f"{path.stem}_{name}.slq").write_text(program, encoding="utf-8")
            count += 1
    print(f"{count} programs in {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
