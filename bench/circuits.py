#!/usr/bin/env python3
"""Time the circuits of bench/circuits on several numbers of threads, and the same circuits in qblaze.

    bench/circuits.py [--slq2d build/slq2d] [--qblaze PATH] [--threads 1,2,4,...] [--runs 5] [--yolo] [CIRCUIT ...]

A circuit is a name and its arguments, as in `arr 20 8` (bench/circuits/arr.slq on 20 qubits, 8 rounds); without
any, those of the table in the README. Each is built once (with slq2d's default flags, or with `--yolo`), and run
`--runs` times with each number of threads; the fastest run counts, as the time that the program's own profile
(SLQ_PROFILE) gives for all it did, which leaves out starting the process. `--qblaze` is the program that
bench/circuits/qblaze builds (`cargo build --release` there makes target/release/circuits, which is taken if it
is there); it is run the same way, with T for the number of threads, and its time is from the first gate to the
last measurement. trotter has no qblaze version.
"""
import argparse, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = ["grover 16 10", "grover 20 4", "grover 24 1", "arr 16 40", "arr 20 8", "arr 24 2", "qft 18", "qft 22", "qft 25"]


def fastest(command, settings, runs, pattern):
    best = None
    for _ in range(runs):
        ran = subprocess.run(command, capture_output=True, text=True, env={**os.environ, **settings})
        found = re.search(pattern, ran.stdout + ran.stderr)
        if ran.returncode or not found:
            sys.exit(f"{' '.join(command)} failed:\n{ran.stdout}{ran.stderr}")
        best = min(best or float("inf"), float(found[1]))
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--qblaze", default=None)
    parser.add_argument("--threads", default=None, help="comma-separated; default: 1 and the powers of two up to the CPUs")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--yolo", action="store_true", help="build without bounds checks")
    parser.add_argument("circuits", nargs="*")
    args = parser.parse_args()
    cpus = len(os.sched_getaffinity(0))
    threads = [int(t) for t in args.threads.split(",")] if args.threads else [t for t in (1 << k for k in range(12)) if t <= cpus]
    qblaze = args.qblaze or (str(HERE / "circuits" / "qblaze" / "target" / "release" / "circuits")
                             if (HERE / "circuits" / "qblaze" / "target" / "release" / "circuits").exists() else None)
    circuits = [c.split() for c in (args.circuits or TABLE)]
    print(f"{cpus} CPUs; slq2d {'with --yolo' if args.yolo else 'with its default flags'}; the fastest of {args.runs} runs, in seconds")
    print(f"{'circuit':<16}{'threads':>8}{'slq2d':>10}" + (f"{'qblaze':>10}" if qblaze else ""))
    with tempfile.TemporaryDirectory(prefix="slq2d-circuits-") as work:
        for name, *numbers in circuits:
            exe = os.path.join(work, "-".join([name] + numbers))
            given = numbers[0] if len(numbers) == 1 else "(" + ",".join(numbers) + ")"
            built = subprocess.run([args.slq2d, "--no-cache", f"--exe={exe}", f"--run-on={given}"] + (["--yolo"] if args.yolo else [])
                                   + [str(HERE / "circuits" / f"{name}.slq")], capture_output=True, text=True)
            if built.returncode:
                sys.exit(f"{name} {' '.join(numbers)} does not build:\n{built.stdout}{built.stderr}")
            for t in threads:
                ours = fastest([exe], {"SLQ_PROFILE": "1", "SLQ_THREADS": str(t)}, args.runs, r"slq2d:\s+([0-9.]+) s\s+in all")
                line = f"{name + ' ' + ' '.join(numbers):<16}{t:>8}{ours:>10.3f}"
                if qblaze and name != "trotter":
                    line += f"{fastest([qblaze, name] + numbers, {'T': str(t)}, args.runs, r': ([0-9.]+) s'):>10.3f}"
                print(line, flush=True)


if __name__ == "__main__":
    main()
