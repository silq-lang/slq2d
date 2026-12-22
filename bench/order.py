#!/usr/bin/env python3
"""Time bench/order.slq on several numbers of threads.

    bench/order.py [--slq2d build/slq2d] [--threads 1,2,4,...] [--sort ...] [--stream ...] [--env NAME=a,b] [--runs K] [N A]

Builds the program once for the modulus N and the base A, with slq2d's
`--fast` (-O3 -release -boundscheck=off -mcpu=native; `--plain` builds with
the default flags instead, which keep bounds checks), then runs it with
each number of threads and prints the wall time, the peak memory and where the
time went (the program's own SLQ_PROFILE report), so that the output can be
pasted into a message as it is. Without N and A it takes a modulus whose
superposition has about two million rows; `--list` prints larger ones, with
how much work each is. `--sort` runs everything once per way of sorting rows:
`bucket` is the default of slq2d, `quick` the sort that qblaze has, and
`fused` the buckets with the multiplication dealing its products into them.
`--stream` does the same for SLQ_STREAM, the size of state in MiB from which
rows are written past the cache (0: never; `default`: leave it to slq2d), and
`--env NAME=a,b` for any other setting, such as SLQ_PIN=0,1. Left to itself,
slq2d finds out whether memory sets the pace and then streams and fuses.
"""
import argparse, os, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
# (bits of N, N, A, order of A modulo N). The state has as many rows as the
# powers of A that the rounds so far can reach: it doubles per round until it
# is the odd part of the order times a power of two, and takes up the rest of
# the order in the last rounds. About 50 bytes per row at the peak: 24 for the
# row, and as much again for the block that a rewrite of the rows fills.
INSTANCES = [
    (20, 355207, 28, 177008), (24, 8037221, 38, 2007888), (26, 24324623, 39, 12157380),
    (28, 83356891, 37, 13889772), (30, 446941877, 39, 223449798), (32, 1247078587, 35, 207834660),
    (34, 7911035087, 39, 3955428600), (36, 30332750533, 39, 2527700184),
]


def measure(work, command, settings={}):
    """Runs a command: (seconds, peak resident KiB of that process, status, stdout, stderr)."""
    with open(os.path.join(work, "out"), "w+") as out, open(os.path.join(work, "err"), "w+") as err:
        start = time.monotonic()
        child = subprocess.Popen(command, stdout=out, stderr=err, env={**os.environ, "SLQ_PROFILE": "1", **settings})
        _, status, usage = os.wait4(child.pid, 0)
        seconds = time.monotonic() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0), err.seek(0)
        return seconds, usage.ru_maxrss, child.returncode, out.read(), err.read()


def effort(modulus, order):
    """Rows that a pass over the state reads, summed over the rounds: what the time is proportional to."""
    from math import gcd
    m = (modulus - 1).bit_length()
    return sum(2 * min(2**i, order // gcd(order, 2 ** (2 * m - i + 1))) for i in range(2 * m + 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--threads", default=None, help="comma-separated; default: powers of two up to the CPUs")
    parser.add_argument("--sort", default=None, help="comma-separated ways of sorting rows to compare: bucket, quick, fused")
    parser.add_argument("--stream", default=None, help="comma-separated values of SLQ_STREAM to compare, such as default,0,64")
    parser.add_argument("--env", action="append", default=[], metavar="NAME=a,b",
                        help="another setting to compare values of (`default`: not set); may be given several times")
    parser.add_argument("--plain", action="store_true", help="build with slq2d's default flags instead of --fast")
    parser.add_argument("--runs", type=int, default=1, help="runs per number of threads; the fastest is reported")
    parser.add_argument("--list", action="store_true", help="print the instances and what they need")
    parser.add_argument("modulus", nargs="?", type=int, default=8037221)
    parser.add_argument("base", nargs="?", type=int, default=38)
    args = parser.parse_args()
    if args.list:
        default = effort(8037221, 2007888)
        for bits, n, a, order in INSTANCES:
            print(f"{bits} bits: N={n} A={a}  {order} rows, about {order * 50 / 2**30:.1f} GiB, "
                  f"{effort(n, order) / default:.1f} times the work of the default")
        return
    # A build/slq2d that is older than its source is another version than this
    # checkout: what it measures would be reported under the wrong one.
    tool, source = Path(args.slq2d), HERE.parent / "slq2d.d"
    if not tool.exists():
        sys.exit(f"there is no {args.slq2d}: run `make` first")
    if (source.exists() and tool.resolve().parent == (HERE.parent / "build").resolve()
            and tool.stat().st_mtime < source.stat().st_mtime):
        sys.exit(f"{args.slq2d} is older than slq2d.d: run `make` first")
    cpus = os.cpu_count() or 1
    if args.threads:
        threads = [int(t) for t in args.threads.split(",")]
    else:
        threads = [t for t in (1, 2, 4, 8, 16, 32, 64, 128, 256) if t < cpus] + [cpus]
    with tempfile.TemporaryDirectory(prefix="slq2d-bench-") as work:
        binary = os.path.join(work, "order")
        mode = [] if args.plain else ["--fast"]
        built = subprocess.run([args.slq2d, *mode, f"--exe={binary}", f"--run-on=({args.modulus},{args.base})",
                                str(HERE / "order.slq")], text=True, stderr=subprocess.PIPE)
        if built.returncode:
            sys.exit(f"slq2d could not build the benchmark:\n{built.stderr}")
        print(f"order finding modulo {args.modulus} with base {args.base}, built with "
              f"{'the default flags' if args.plain else '--fast'}, {cpus} CPUs", flush=True)
        variants = [{}]
        for name, values in [("SLQ_SORT", args.sort), ("SLQ_STREAM", args.stream)] + [tuple(e.split("=", 1)) for e in args.env]:
            if values:
                variants = [{**settings, name: value} for settings in variants for value in values.split(",")]
        for settings in variants:
            if settings:
                print("\n" + " ".join(f"{name}={value}" for name, value in settings.items()))
            settings = {name: value for name, value in settings.items() if value != "default"}
            base = None
            for count in threads:
                best = None
                for _ in range(args.runs):
                    seconds, peak, status, result, report = measure(work, [binary, f"--threads={count}"], settings)
                    if status:
                        sys.exit(f"the benchmark failed with {count} threads:\n{report}")
                    if "largest state" not in report:
                        sys.exit(f"{args.slq2d} built a program that prints no profile: is it up to date? (run `make`)")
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
