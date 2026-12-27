#!/usr/bin/env python3
"""Time programs of HQIR in slq2d, and in the simulator of hqir if there is one.

    bench/hqir.py [--slq2d build/slq2d] [--silq silq] [--hqir hqir] [--threads 1,2,4,...] [--runs 5] [--limit 60] [FILE.slq ...]

Each file (without any, those of bench/hqir) becomes HQIR as `hqir -O3 --dump` optimizes it. The time is that
of a whole run of the command on that, `slq2d FILE.hqir` and `hqir --run FILE.hqir`, the least of `--runs` runs: it has the
reading of the file in it. `statements` is how many the machine of slq2d runs. A run that takes longer than `--limit` seconds
counts as that; `fails` is one that ends with an error.
"""
import argparse, os, re, shutil, subprocess, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def fastest(command, runs, limit, env):
    best = None
    for _ in range(runs):
        start = time.time()
        try:
            ran = subprocess.run(command, capture_output=True, text=True, timeout=limit, env=env)
        except subprocess.TimeoutExpired:
            return f"> {limit:g}"
        took = time.time() - start
        if ran.returncode:
            return "fails"
        best = took if best is None else min(best, took)
    return f"{best:.3f}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--silq", default=shutil.which("silq"), help="Silq's compiler, which hqir calls")
    parser.add_argument("--hqir", default=os.environ.get("HQIR") or shutil.which("hqir"))
    parser.add_argument("--threads", default=None, help="comma-separated; default: 1 and the powers of two up to the CPUs")
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--limit", type=float, default=60)
    parser.add_argument("files", nargs="*")
    args = parser.parse_args()
    if not args.hqir or not args.silq:
        parser.error("hqir and silq are needed (--hqir, --silq)")
    cpus = len(os.sched_getaffinity(0))
    threads = [int(t) for t in args.threads.split(",")] if args.threads else [t for t in (1 << k for k in range(12)) if t <= cpus]
    files = args.files or sorted(str(f) for f in (HERE / "hqir").glob("*.slq"))
    print(f"{cpus} CPUs; the fastest of {args.runs} runs, in seconds")
    print(f"{'program':<16}{'statements':>12}{'threads':>9}{'slq2d':>10}{'hqir --run':>12}")
    with tempfile.TemporaryDirectory(prefix="slq2d-hqir-") as work:
        for file in files:
            name, made = Path(file).stem, os.path.join(work, Path(file).stem + ".hqir")
            with open(made, "w") as out:
                if subprocess.run([args.hqir, "--silq-compiler", args.silq, "-O3", file, "--dump"], stdout=out).returncode:
                    continue
            # (The first run builds the machine, if this is the first program of HQIR.)
            counted = subprocess.run([args.slq2d, made], capture_output=True, text=True, env={**os.environ, "SLQ_HQ_PROFILE": "1"})
            found = re.search(r"statements: (\d+)", counted.stderr)
            for t in threads:
                ours = fastest([args.slq2d, f"--threads={t}", made], args.runs, args.limit, os.environ)
                theirs = fastest([args.hqir, "--run", "--thread-count", str(t), made], args.runs, args.limit, os.environ)
                print(f"{name:<16}{found[1] if found else '?':>12}{t:>9}{ours:>10}{theirs:>12}", flush=True)


if __name__ == "__main__":
    main()
