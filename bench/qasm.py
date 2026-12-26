#!/usr/bin/env python3
"""Time programs of OpenQASM on several numbers of threads, and the same ones in qblaze.

    bench/qasm.py [--slq2d build/slq2d] [--qblaze PATH] [--threads 1,2,4,...] [--runs 5] [--limit 60] [--bits] FILE.qasm ...

The time is what the program's own profile (SLQ_PROFILE) gives for all it did, the least of `--runs` runs: it leaves out
reading and translating the file (the column `reading`, once for each file) and starting the process. `rows` is the
largest state that slq2d had. Of the final state only the largest term is printed; with `--bits` (see the README) no state.
`--qblaze` is the program `words` that bench/circuits/qblaze builds (`cargo build --release` there; it is taken if it is
there): it runs the table that slq2d makes of a program, so programs that are more than a table are left out there. Its
time is from the first gate to the last measurement. A run that takes longer than `--limit` seconds counts as that.

The circuits of the README are those of QASMBench, https://github.com/pnnl/QASMBench.
"""
import argparse, os, re, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def fastest(command, settings, runs, limit, pattern):
    best, found = None, None
    for _ in range(runs):
        try:
            ran = subprocess.run(command, capture_output=True, text=True, env={**os.environ, **settings}, timeout=limit)
        except subprocess.TimeoutExpired:
            return None, None
        m = re.search(pattern, ran.stdout + ran.stderr)
        if ran.returncode or not m:
            return None, (ran.stderr or ran.stdout).strip().split("\n")[-1][:60]
        if best is None or float(m[1]) < best:
            best, found = float(m[1]), ran.stderr
    return best, found


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--qblaze", default=None)
    parser.add_argument("--threads", default=None, help="comma-separated; default: 1 and the powers of two up to the CPUs")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--limit", type=float, default=60)
    parser.add_argument("--bits", action="store_true", help="print only the classical variables")
    parser.add_argument("files", nargs="+")
    args = parser.parse_args()
    cpus = len(os.sched_getaffinity(0))
    threads = [int(t) for t in args.threads.split(",")] if args.threads else [t for t in (1 << k for k in range(12)) if t <= cpus]
    built = HERE / "circuits" / "qblaze" / "target" / "release" / "words"
    qblaze = args.qblaze or (str(built) if built.exists() else None)
    bits = ["--bits"] if args.bits else []
    print(f"{cpus} CPUs; the fastest of {args.runs} runs, in seconds")
    print(f"{'circuit':<24}{'threads':>8}{'reading':>10}{'slq2d':>10}{'rows':>14}" + (f"{'qblaze':>10}" if qblaze else ""))
    with tempfile.TemporaryDirectory(prefix="slq2d-qasm-") as work:
        for file in args.files:
            name, exe, table = Path(file).stem, os.path.join(work, "program"), os.path.join(work, "program.words")
            start = time.time()
            made = subprocess.run([args.slq2d, f"--emit-d={work}/program.d", *bits, file], capture_output=True, text=True)
            reading = time.time() - start
            if made.returncode or subprocess.run([args.slq2d, f"--exe={exe}", *bits, file]).returncode:
                print(f"{name:<24}{made.stderr.strip().split(chr(10))[0]}")
                continue
            # (A program that is more than its table has code of its own.)
            alone = "void qaProgram()" not in Path(work, "program.d").read_text()
            for t in threads:
                ours, said = fastest([exe, "--top=1", f"--threads={t}"], {"SLQ_PROFILE": "1"}, args.runs, args.limit, r"slq2d:\s+([0-9.]+) s\s+in all")
                rows = re.search(r"largest state (\d+) rows", said or "")
                line = f"{name:<24}{t:>8}{reading:>10.3f}" + (f"{ours:>10.3f}{rows[1]:>14}" if ours is not None else f"{said or f'over {args.limit:g}':>24}")
                if qblaze and alone:
                    theirs, _ = fastest([qblaze, table], {"T": str(t)}, args.runs, args.limit, r"([0-9.]+) s, ")
                    line += f"{theirs:>10.3f}" if theirs is not None else f"{f'over {args.limit:g}':>10}"
                print(line, flush=True)


if __name__ == "__main__":
    main()
