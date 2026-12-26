"""What slq2d keeps of what it builds: where, under which name, and for how
long. A build is found again only for the same program, and builds that are
not used go."""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402

HASH = re.compile(r"[0-9A-F]{40}")
DAY = 24 * 3600


def name(number: int) -> str:
    """A name as the cache gives them, for a file that the test puts there."""
    return f"{number:040X}"


class CacheTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tools = differential.find_tools()

    def setUp(self):
        self.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2d-cache-")
        self.addCleanup(self.temporary_directory.cleanup)
        self.work = Path(self.temporary_directory.name)
        self.cache = self.work / "cache"
        self.source = self.work / "program.slq"

    def run_slq2d(self, *arguments, flags="-O0", **environment):
        # Not optimized, unless a test says otherwise: these tests build what
        # every program shares many times over, which takes seconds otherwise.
        env = {**os.environ, "SLQ2D_CACHE": str(self.cache), **environment}
        ran = subprocess.run([self.tools.slq2d, f"--dflags={flags}", *arguments], cwd=self.work, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, timeout=300, check=False, env={k: v for k, v in env.items() if v is not None})
        return ran.returncode, ran.stdout, ran.stderr

    def write(self, value, path=None):
        (path or self.source).write_text(f"def main(){{\n\treturn {value};\n}}\n", encoding="utf-8")

    def programs(self, cache=None):
        return sorted(p.name for p in (cache or self.cache).iterdir() if p.is_file() and not p.is_symlink() and HASH.fullmatch(p.name))

    def runtimes(self, cache=None):
        return sorted(p.name for p in (cache or self.cache).iterdir() if p.is_dir() and p.name.startswith("rt-") and HASH.fullmatch(p.name[3:]))

    def age(self, path, seconds):
        then = time.time() - seconds
        os.utime(path, (then, then))

    def test_an_edited_file_is_another_program(self):
        self.write(41)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "41\n", ""))
        first = self.programs()
        self.assertEqual((len(first), len(self.runtimes())), (1, 1))
        self.write(42)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "42\n", ""))
        self.assertEqual(len(self.programs()), 2)
        # What it was before is found again, and is not built again.
        before = (self.cache / first[0]).stat().st_ino
        self.write(41)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "41\n", ""))
        self.assertEqual(len(self.programs()), 2)
        self.assertEqual((self.cache / first[0]).stat().st_ino, before)
        # Unless that is asked for.
        self.assertEqual(self.run_slq2d("--no-cache", "program.slq"), (0, "41\n", ""))
        self.assertEqual(len(self.programs()), 2)
        self.assertNotEqual((self.cache / first[0]).stat().st_ino, before)
        self.assertEqual(len(self.runtimes()), 1)

    def test_an_edited_import_is_another_program(self):
        (self.work / "part.slq").write_text("def part(){\n\treturn 5;\n}\n", encoding="utf-8")
        self.source.write_text("import part;\ndef main(){\n\treturn part()+1;\n}\n", encoding="utf-8")
        self.assertEqual(self.run_slq2d("program.slq"), (0, "6\n", ""))
        (self.work / "part.slq").write_text("def part(){\n\treturn 7;\n}\n", encoding="utf-8")
        self.assertEqual(self.run_slq2d("program.slq"), (0, "8\n", ""))
        self.assertEqual(self.run_slq2d("--run=part()*2", "part.slq"), (0, "14\n", ""))

    def test_a_program_in_parts(self):
        # A large program is compiled in parts, by several D compilers at the same time. It does the same, fails in the same
        # places and calls, and to the cache it is the same program.
        probes = Path(__file__).resolve().parent / "probes"
        for source, calls, status in (("ghosts.slq", ["ag1()", "ag3()", "dv1()", "dv5()"], 0), ("ghosts.slq", ["ge1()"], 1), ("longtables.slq", ["t1()", "t4()", "t8()"], 0),
                                      ("gates.slq", ["b1()", "b7()", "b14()"], 0), ("errors.slq", ["r1()"], 1), ("closures.slq", ["h1()", "h2()", "h3()"], 0)):
            arguments = [f"--run={calls[0]}", *(f"--and-run={call}" for call in calls[1:]), str(probes / source)]
            whole = self.run_slq2d(*arguments, SLQ2D_PARTS="1")
            self.assertEqual(whole[0], status, whole)
            before = self.programs()
            self.assertEqual(self.run_slq2d(*arguments, SLQ2D_PARTS="3:0"), whole)
            self.assertEqual(self.programs(), before)
            # (How many parts, and up to which length a function is in each of them.)
            for parts in ("2:0", "3:0", "7:300"):
                with self.subTest(source=source, parts=parts):
                    self.assertEqual(self.run_slq2d("--no-cache", *arguments, SLQ2D_PARTS=parts, SLQ2D_PARTS_SHOW="1"), whole)

    def test_a_build_makes_room(self):
        self.write(1)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "1\n", ""))
        real_program, real_runtime = self.programs()[0], self.runtimes()[0]
        self.age(self.cache / real_program, 2 * DAY)  # run two days ago

        def program(number, seconds):
            path = self.cache / name(number)
            path.write_bytes(b"old build")
            self.age(path, seconds)
            return path.name

        def runtime(number, seconds):
            path = self.cache / ("rt-" + name(number))
            path.mkdir()
            (path / "slqrt.o").write_bytes(b"old runtime")
            self.age(path, seconds)
            return path.name

        # 204 programs that were run after it, the oldest of them a day ago, and one of long ago.
        recent = [program(1000 + i, 60 + i * (DAY // 204)) for i in range(204)]
        ancient = program(5000, 40 * DAY)
        # Five runtimes that programs were built with two to six hours ago, and one of long ago.
        used = [runtime(2000 + i, (2 + i) * 3600) for i in range(5)]
        unused = runtime(6000, 31 * DAY)
        # What two builds left behind when they were interrupted, and one that may still be going on.
        left = [self.cache / f"{name(3000)}.123.d", self.cache / f"{name(3000)}.123.tmp.o", self.cache / f"rt-{name(3001)}.77"]
        left[0].write_text("left"), left[1].write_text("left"), left[2].mkdir()
        (left[2] / "slqrt.d").write_text("left")
        for path in left:
            self.age(path, 2 * 3600)
        going = self.cache / f"{name(3002)}.456.d"
        going.write_text("going on")
        # What is not a build is nobody's business, whatever it looks like.
        others = [self.cache / "notes.txt", self.cache / name(7000).lower(), self.cache / (name(7001) + ".bak"),
                  self.cache / "rt-notes", self.cache / "rt", self.cache / name(7002)]
        others[0].write_text("mine"), others[1].write_text("mine"), others[2].write_text("mine")
        others[3].mkdir(), others[4].mkdir()
        (others[3] / "slqrt.o").write_text("mine")
        outside = self.work / "outside.txt"
        outside.write_text("mine")
        others[5].symlink_to(outside)
        for path in others[:5]:
            self.age(path, 100 * DAY)
        os.utime(others[5], (0, 0), follow_symlinks=False)

        self.write(2)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "2\n", ""))
        programs = self.programs()
        self.assertEqual(len(programs), 200)
        # The new one, the 199 that were run last before it, and nothing older.
        kept = set(programs)
        self.assertNotIn(ancient, kept)
        self.assertNotIn(real_program, kept)  # 204 others were run after it
        self.assertEqual(len(kept - set(recent)), 1)
        self.assertEqual(kept & set(recent), set(recent[:199]))
        # The runtime in use and the three that were used last before it.
        self.assertEqual(set(self.runtimes()), {real_runtime, *used[:3]})
        self.assertNotIn(unused, self.runtimes())
        self.assertEqual([path.exists() for path in left], [False, False, False])
        self.assertTrue(going.exists())
        self.assertTrue(all(path.exists() or path.is_symlink() for path in others))
        self.assertEqual(outside.read_text(), "mine")
        self.assertEqual((others[3] / "slqrt.o").read_text(), "mine")

        # Running what is there removes nothing and counts as a use.
        self.age(self.cache / recent[198], 29 * DAY)
        mark = (self.cache / recent[198]).stat().st_mtime
        self.assertEqual(self.run_slq2d("program.slq"), (0, "2\n", ""))
        self.assertEqual(len(self.programs()), 200)
        self.assertEqual((self.cache / recent[198]).stat().st_mtime, mark)
        new = (kept - set(recent)).pop()
        self.age(self.cache / new, 29 * DAY)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "2\n", ""))
        self.assertLess(time.time() - (self.cache / new).stat().st_mtime, 600)

    def test_a_runtime_in_use_stays(self):
        # Four runtimes were used after this one, but within the hour another
        # slq2d may still be building a program with it.
        self.write(1)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "1\n", ""))
        first = self.runtimes()[0]
        self.age(self.cache / first, 1800)
        for i in range(4):
            path = self.cache / ("rt-" + name(10 + i))
            path.mkdir()
            self.age(path, 60 * i)
        self.write(2)
        self.assertEqual(self.run_slq2d("program.slq", flags="-O0 -release"), (0, "2\n", ""))
        self.assertEqual(len(self.runtimes()), 6)
        self.assertIn(first, self.runtimes())

    def test_the_cache_can_be_cleared(self):
        self.write(1)
        self.assertEqual(self.run_slq2d("program.slq"), (0, "1\n", ""))
        (self.cache / "notes.txt").write_text("mine")
        (self.cache / f"{name(1)}.99.d").write_text("left")
        code, out, err = self.run_slq2d("--clear-cache")
        self.assertEqual((code, out), (0, ""))
        self.assertRegex(err, r"^slq2d: removed 1 program and 1 runtime \(\d+\.\d MiB\) from " + re.escape(str(self.cache)) + r"\n$")
        self.assertEqual([p.name for p in self.cache.iterdir()], ["notes.txt"])
        # With something to run, that is run afterwards.
        code, out, err = self.run_slq2d("--clear-cache", "program.slq")
        self.assertEqual((code, out), (0, "1\n"))
        self.assertRegex(err, r"^slq2d: removed 0 programs and 0 runtimes \(0 bytes\) from ")
        self.assertEqual((len(self.programs()), len(self.runtimes())), (1, 1))
        # A cache that is not there is empty.
        code, out, err = self.run_slq2d("--clear-cache", SLQ2D_CACHE=str(self.work / "none"))
        self.assertEqual((code, out), (0, ""))
        self.assertIn("removed 0 programs and 0 runtimes", err)
        self.assertFalse((self.work / "none").exists())

    def test_where_builds_are_kept(self):
        self.write(3)
        home = self.work / "home"
        home.mkdir()
        places = [
            ({"SLQ2D_CACHE": str(self.work / "a"), "XDG_CACHE_HOME": str(self.work / "x"), "HOME": str(home)}, self.work / "a"),
            ({"SLQ2D_CACHE": None, "XDG_CACHE_HOME": str(self.work / "x"), "HOME": str(home)}, self.work / "x" / "slq2d"),
            ({"SLQ2D_CACHE": None, "XDG_CACHE_HOME": None, "HOME": str(home)}, home / ".cache" / "slq2d"),
            ({"SLQ2D_CACHE": "", "XDG_CACHE_HOME": "", "HOME": str(home)}, home / ".cache" / "slq2d"),  # empty is not set
        ]
        for environment, place in places:
            with self.subTest(place=place):
                code, _, text = self.run_slq2d("--help", **environment)
                self.assertEqual(code, 1)  # (as the simulator's help: on standard error, with status 1)
                self.assertIn(f"Here builds are kept in {place}\n", text)
        environment, place = places[1]
        self.assertEqual(self.run_slq2d("program.slq", **environment), (0, "3\n", ""))
        self.assertEqual((len(self.programs(place)), len(self.runtimes(place))), (1, 1))
        self.assertFalse(self.cache.exists())

    def test_another_compiler_at_the_same_path_builds_again(self):
        # What a compiler built is not used once another compiler is at its path.
        _, _, text = self.run_slq2d("--help", DC=None)
        compiler = re.search(r"^and the D compiler is (.*)$", text, re.M).group(1)
        wrapper = self.work / "dc"

        def install(comment):
            wrapper.write_text(f"#!/bin/sh\n# {comment}\nexec '{compiler}' \"$@\"\n")
            wrapper.chmod(0o755)

        self.write(4)
        install("one")
        self.assertEqual(self.run_slq2d(f"--dc={wrapper}", "program.slq"), (0, "4\n", ""))
        self.assertEqual(self.run_slq2d(f"--dc={wrapper}", "program.slq"), (0, "4\n", ""))
        self.assertEqual((len(self.programs()), len(self.runtimes())), (1, 1))
        install("another")
        self.assertEqual(self.run_slq2d(f"--dc={wrapper}", "program.slq"), (0, "4\n", ""))
        self.assertEqual((len(self.programs()), len(self.runtimes())), (2, 2))
        # The same for one that is found through PATH.
        self.assertEqual(self.run_slq2d("--dc=dc", "program.slq", PATH=f"{self.work}{os.pathsep}{os.environ['PATH']}"), (0, "4\n", ""))
        self.assertEqual((len(self.programs()), len(self.runtimes())), (3, 3))
        install("a third")
        self.assertEqual(self.run_slq2d("--dc=dc", "program.slq", PATH=f"{self.work}{os.pathsep}{os.environ['PATH']}"), (0, "4\n", ""))
        self.assertEqual((len(self.programs()), len(self.runtimes())), (4, 4))


if __name__ == "__main__":
    unittest.main()
