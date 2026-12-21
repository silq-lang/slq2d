#!/usr/bin/env python3
"""Time bench/order.slq on several numbers of threads.

    bench/order.py [--slq2d build/slq2d] [--threads 1,2,4,...] [--runs K] [N A]

Builds the program once for the modulus N and the base A, then runs it with
each number of threads and prints the wall time, the peak memory and where the
time went (the program's own SLQ_PROFILE report), so that the output can be
pasted into a message as it is. Without N and A it takes a modulus whose
superposition has about two million rows; `--list` prints larger ones.
"""
import argparse, os, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (bits of N, N, A, order of A modulo N): the state reaches `order` rows in
# the last round, and half of that (a whole in between) for most of the
# others. About 50 bytes per row at the peak: 32 for the row and the rest for
# the table and the flags of the gate that is at work on it.
INSTANCES = [
    (20, 355207, 28, 177008), (24, 8037221, 38, 2007888), (26, 24324623, 39, 12157380),
    (28, 83356891, 37, 13889772), (30, 446941877, 39, 223449798), (32, 1247078587, 35, 207834660),
    (34, 7911035087, 39, 3955428600), (36, 30332750533, 39, 2527700184),
]


def measure(work, command):
    """Runs a command: (seconds, peak resident KiB of that process, status, stdout, stderr)."""
    with open(os.path.join(work, "out"), "w+") as out, open(os.path.join(work, "err"), "w+") as err:
        start = time.monotonic()
        child = subprocess.Popen(command, stdout=out, stderr=err, env={**os.environ, "SLQ_PROFILE": "1"})
        _, status, usage = os.wait4(child.pid, 0)
        seconds = time.monotonic() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0), err.seek(0)
        return seconds, usage.ru_maxrss, child.returncode, out.read(), err.read()


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--threads", default=None, help="comma-separated; default: powers of two up to the CPUs")
    parser.add_argument("--runs", type=int, default=1, help="runs per number of threads; the fastest is reported")
    parser.add_argument("--list", action="store_true", help="print the instances and what they need")
    parser.add_argument("modulus", nargs="?", type=int, default=8037221)
    parser.add_argument("base", nargs="?", type=int, default=38)
    args = parser.parse_args()
    if args.list:
        for bits, n, a, order in INSTANCES:
            print(f"{bits} bits: N={n} A={a}  {order} rows, about {order * 50 / 2**30:.1f} GiB")
        return
    cpus = os.cpu_count() or 1
    if args.threads:
        threads = [int(t) for t in args.threads.split(",")]
    else:
        threads = [t for t in (1, 2, 4, 8, 16, 32, 64, 128, 256) if t < cpus] + [cpus]
    with tempfile.TemporaryDirectory(prefix="slq2d-bench-") as work:
        binary = os.path.join(work, "order")
        built = subprocess.run([args.slq2d, f"--exe={binary}", f"--run-on=({args.modulus},{args.base})",
                                str(HERE / "order.slq")], text=True, stderr=subprocess.PIPE)
        if built.returncode:
            sys.exit(f"slq2d could not build the benchmark:\n{built.stderr}")
        print(f"order finding modulo {args.modulus} with base {args.base}, {cpus} CPUs", flush=True)
        base = None
        for count in threads:
            best = None
            for _ in range(args.runs):
                seconds, peak, status, result, report = measure(work, [binary, f"--threads={count}"])
                if status:
                    sys.exit(f"the benchmark failed with {count} threads:\n{report}")
                if best is None or seconds < best[0]:
                    best = (seconds, peak, report, result.strip())
            seconds, peak, report, result = best
            base = base or seconds
            print(f"\n{count:3d} threads: {seconds:8.3f} s  ({base / seconds:5.2f}x)  peak {peak / 2**20:.2f} GiB  result {result}")
            for line in report.splitlines():
                print("    " + line.replace("slq2d: ", ""))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
