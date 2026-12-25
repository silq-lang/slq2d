#!/usr/bin/env python3
"""Time any Silq program on several numbers of threads.

    bench/scaling.py [--slq2d build/slq2d] [--threads 1,2,4,...] [--env NAME=a,b] [--runs K] [--plain] FILE [--run=EXPR]

Builds FILE once with slq2d's `--yolo` (`--plain`: with the default flags), with `--run=EXPR` if one is
given and `main` otherwise, then runs it with each number of threads, and with each combination of the
values that `--env` gives for settings of the runtime (`default`: not set), such as
`--env SLQ_THREAD_BYTES=default,65536,1048576`. A line per run: the time that the program's own profile
(SLQ_PROFILE) gives for all it did, which leaves out starting the process, how busy the threads were in
the loops they share, and how much faster than the first number of threads that is. Such a table, from a
machine with many cores, says where more threads stop helping a program, or start to hurt.
"""
import argparse, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--threads", default=None, help="comma-separated; default: 1 and the powers of two up to the CPUs")
    parser.add_argument("--env", action="append", default=[], metavar="NAME=a,b",
                        help="a setting to compare values of (`default`: not set); may be given several times")
    parser.add_argument("--runs", type=int, default=3, help="runs of each; the fastest counts")
    parser.add_argument("--plain", action="store_true", help="build with slq2d's default flags instead of --yolo")
    parser.add_argument("file")
    parser.add_argument("--run", default=None, help="the expression to run, as `silq --run=`; default: main")
    args = parser.parse_args()
    cpus = os.cpu_count() or 1
    threads = [int(t) for t in args.threads.split(",")] if args.threads else \
        [t for t in (1, 2, 4, 8, 16, 32, 64, 128, 256) if t < cpus] + [cpus]
    variants = [{}]
    for name, values in (e.split("=", 1) for e in args.env):
        variants = [{**settings, name: value} for settings in variants for value in values.split(",")]
    with tempfile.TemporaryDirectory(prefix="slq2d-scaling-") as work:
        binary = os.path.join(work, "program")
        built = subprocess.run([args.slq2d, *([] if args.plain else ["--yolo"]), f"--exe={binary}",
                                *([f"--run={args.run}"] if args.run else []), args.file], text=True, stderr=subprocess.PIPE)
        if built.returncode:
            sys.exit(f"slq2d could not build {args.file}:\n{built.stderr}")
        print(f"{args.file}{' ' + args.run if args.run else ''}, built with {'the default flags' if args.plain else '--yolo'}, "
              f"{cpus} CPUs; the fastest of {args.runs} runs")
        print(f"{'threads':>7}  {'settings':<32} {'seconds':>9}  {'busy':>5}  {'faster':>6}")
        for settings in variants:
            shown = " ".join(f"{n}={v}" for n, v in settings.items()) or "-"
            env = {**os.environ, "SLQ_PROFILE": "1", **{n: v for n, v in settings.items() if v != "default"}}
            first = None
            for count in threads:
                best = None
                for _ in range(args.runs):
                    ran = subprocess.run([binary, f"--threads={count}"], capture_output=True, text=True, env=env)
                    found = re.search(r"slq2d:\s+([0-9.]+) s\s+in all", ran.stderr)
                    if ran.returncode or not found:
                        sys.exit(f"the program failed with {count} threads:\n{ran.stderr[-2000:]}")
                    busy = re.search(r"threads at work (\d+)%", ran.stderr)
                    seconds = float(found[1])
                    if best is None or seconds < best[0]:
                        best = (seconds, busy[1] + "%" if busy else "-")
                first = first or best[0]
                print(f"{count:7d}  {shown:<32} {best[0]:9.3f}  {best[1]:>5}  {first / best[0]:5.2f}x", flush=True)


if __name__ == "__main__":
    main()
