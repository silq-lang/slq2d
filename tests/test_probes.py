"""Differential tests of slq2c against the Silq interpreter on small probes."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential  # noqa: E402

PROBES = Path(__file__).resolve().parent / "probes"

# file -> (entries compared by value, entries that must fault out of bounds)
CASES = {
    "scalars.slq": (["e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8"], []),
    "bits.slq": (["f1", "f2", "f3", "f4", "f5", "f6"], []),
    "tables.slq": (["g1", "g2", "g3", "g4"], ["g5", "g6"]),
    "arrays.slq": (["h1", "h4", "h5", "h6", "h7", "h9"], ["h2", "h3", "h8"]),
}


class ProbeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tools = differential.find_tools()
        cls.temporary_directory = tempfile.TemporaryDirectory(prefix="slq2c-tests-")
        cls.work = Path(cls.temporary_directory.name)

    @classmethod
    def tearDownClass(cls):
        if hasattr(cls, "temporary_directory"):
            cls.temporary_directory.cleanup()

    def test_values_match_the_interpreter(self):
        for name, (entries, _) in CASES.items():
            differential.compare_values(self, self.tools, self.work, PROBES, name, entries, Path(name).stem)

    def test_out_of_bounds_faults_on_both_sides(self):
        for name, (_, faulting) in CASES.items():
            for entry in faulting:
                with self.subTest(source=name, entry=entry):
                    differential.compare_fault(
                        self, self.tools, self.work, PROBES, name, entry, f"{Path(name).stem}-{entry}"
                    )

    def test_gates_are_rejected_not_miscompiled(self):
        source = self.work / "gates.slq"
        source.write_text(
            "def flip()qfree:𝔹{ x:=0:𝔹; x:=X(x); return x; }\n"
            "def had(){ x:=H(0:𝔹); return measure(x); }\n",
            encoding="utf-8",
        )
        for entry in ("flip", "had"):
            with self.subTest(entry=entry):
                with self.assertRaisesRegex(AssertionError, "unsupported primitive"):
                    differential.build(self.tools, self.work, self.work, "gates.slq", [entry], f"gates-{entry}")


if __name__ == "__main__":
    unittest.main()
