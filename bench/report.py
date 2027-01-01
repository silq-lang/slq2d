#!/usr/bin/env python3
"""Time a selection of programs on every number of threads of this machine, for a report that can be sent.

    bench/report.py [--slq2d build/slq2d] [--out slq2d-report.txt] [--threads 1,2,4,...] [--quick] [--list] [PROGRAM ...]

The programs are of different kinds: gates on a state with a row for every number, quantum walks, sums, sorting
(order finding), a circuit in OpenQASM; states that fit in a cache and such that do not; and loops so short that
threads can only get in each other's way. Each is built once with slq2d's default flags and run with 1, 2, 4, …
threads up to the number of cores, with as many as there are CPUs, with one per core that is given a core (`tied`),
or that only after 50 ms (`late`), or then the cores that share a cache (`near`), with a thread for each 64 KiB that a
loop goes over and not for each 256 (`more`), with what a pass over a full state writes going past the cache (`past`), with
blocks of 2^16 amplitudes in such a pass (`wide`), and as slq2d does it by itself (`auto`), some times each; the fastest
run counts, as the time that the program's own profile gives for all it did.
What the report has: what the processor and its caches are, the versions, how busy the machine was, the table of
seconds, and the profiles with one thread and with one per core. There are no names of the machine, of users or of
directories in it.

It takes about half an hour on a machine with 64 cores and 10 GiB of free memory (programs that need more than there
is are left out), and says on the terminal how far it is. `--quick` takes smaller states, for a minute or two; names
of programs (see `--list`) run only these.
"""
import argparse, math, os, random, re, resource, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Name, file, the expression to run, about how much memory it takes (GiB); then the smaller expression for --quick, and
# settings. (`sorted`: without the shortcut for states that have all rows, so that the rows are sorted after each sum.)
PROGRAMS = [
    ("search 20", "circuits/grover.slq", "main(20,4)", 0.1, "main(16,4)"),
    ("search 26", "circuits/grover.slq", "main(26,1)", 2.5, "main(20,1)"),
    ("conditions 16", "circuits/arr.slq", "main(16,40)", 0.1, "main(12,40)"),
    ("conditions 20", "circuits/arr.slq", "main(20,8)", 0.1, "main(16,8)"),
    ("conditions 26", "circuits/arr.slq", "main(26,2)", 2.5, "main(18,2)"),
    ("fourier 22", "circuits/qft.slq", "main(22)", 0.2, "main(18)"),
    ("fourier 27", "circuits/qft.slq", "main(27)", 5, "main(20)"),
    ("spins 24", "circuits/trotter.slq", "main(24,4)", 0.7, "main(18,4)"),
    ("cycle 10", "walks.slq", "cycle(10,10000)", 0.1, "cycle(8,2000)"),
    ("cycle 22", "walks.slq", "cycle(22,20)", 0.4, "cycle(16,20)"),
    ("sums 22", "walks.slq", "sums(11,20)", 0.4, "sums(8,20)"),
    ("sums 26", "walks.slq", "sums(13,3)", 5, "sums(9,3)"),
    ("sorted 22", "walks.slq", "sums(11,20)", 0.4, "sums(8,20)", {"SLQ_FULL_ROWS": "0"}),
    ("sorted 26", "walks.slq", "sums(13,3)", 5, "sums(9,3)", {"SLQ_FULL_ROWS": "0"}),
    ("torus", "walks.slq", "torus(200,300)", 0.1, "torus(40,60)"),
    ("order 24", "order.slq", "main(8037221,38)", 0.3, "main(355207,28)"),
    ("order 26", "order.slq", "main(24324623,39)", 1.5, "main(355207,28)"),
    ("circuit 16", None, (16, 200), 0.1, (12, 100)),
    ("circuit 24", None, (24, 28), 0.8, (18, 30)),
]


def circuit(qubits, layers):
    """A circuit in OpenQASM: layers of any rotation on each qubit and of `cx` between neighbours."""
    chance = random.Random(qubits * 1000 + layers)
    lines = ["OPENQASM 2.0;", 'include "qelib1.inc";', f"qreg q[{qubits}];", f"creg c[{qubits}];"]
    for layer in range(layers):
        for k in range(qubits):
            a, b, c = (chance.uniform(0, 2 * math.pi) for _ in range(3))
            lines.append(f"u3({a:.6f},{b:.6f},{c:.6f}) q[{k}];")
        for k in range(layer % 2, qubits - 1, 2):
            lines.append(f"cx q[{k}],q[{k + 1}];")
    return "\n".join([*lines, "measure q -> c;"]) + "\n"


def told(command, **more):
    try:
        ran = subprocess.run(command, capture_output=True, text=True, timeout=60, **more)
        return ran.stdout.strip() if ran.returncode == 0 else ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def read(path):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return ""


def cores(allowed):
    """How many cores the CPUs that this process may use are."""
    seen = set()
    for cpu in allowed:
        siblings = read(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")
        seen.add(siblings or str(cpu))
    return len(seen)


def machine(allowed, count):
    lines = []
    keep = ("Architecture", "Model name", "Thread(s) per core", "Core(s) per socket", "Socket(s)", "CPU max MHz", "Hypervisor vendor",
            "L1d cache", "L2 cache", "L3 cache", "NUMA node(s)", "NUMA node0 CPU(s)", "NUMA node1 CPU(s)")
    for line in told(["lscpu"], env={**os.environ, "LC_ALL": "C"}).splitlines():
        name, _, value = line.partition(":")
        if name.strip() in keep:
            lines.append(f"{name.strip()}: {value.strip()}")
    flags = re.search(r"^flags\s*:\s*(.*)$", read("/proc/cpuinfo"), re.M)
    if flags:
        lines.append("Vectors: " + " ".join(f for f in ("avx2", "fma", "bmi2", "avx512f", "avx512dq", "avx512vl", "avx512_vbmi2", "gfni") if f in flags[1].split()))
    lines.append(f"CPUs of this process: {len(allowed)}, on {count} cores")
    memory = dict(re.findall(r"^(\w+):\s+(\d+) kB", read("/proc/meminfo"), re.M))
    lines.append(f"Memory: {int(memory.get('MemTotal', 0)) / 2**20:.0f} GiB, {int(memory.get('MemAvailable', 0)) / 2**20:.0f} GiB of it free")
    lines.append(f"System: {os.uname().sysname} {os.uname().release}")
    governor = read("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor")
    if governor:
        lines.append(f"Governor: {governor}")
    huge = re.search(r"\[(\w+)\]", read("/sys/kernel/mm/transparent_hugepage/enabled"))
    if huge:
        lines.append(f"Transparent huge pages: {huge[1]}")
    lines.append(f"Load when it began: {os.getloadavg()[0]:.2f}")
    return lines


def available():
    found = re.search(r"^MemAvailable:\s+(\d+) kB", read("/proc/meminfo"), re.M)
    return int(found[1]) / 2**20 if found else float("inf")


def times(command, settings, runs, limit):
    """The fastest of some runs, as many as there is time for: its seconds, how busy its threads were, its profile."""
    best, spent = None, 0.0
    for k in range(runs):
        begun, before = time.monotonic(), resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            ran = subprocess.run(command, capture_output=True, text=True, env={**os.environ, "SLQ_PROFILE": "1", **settings}, timeout=limit)
        except subprocess.TimeoutExpired:
            return best or (None, f"more than {limit:g} s", "")
        spent += time.monotonic() - begun
        found = re.search(r"slq2d:\s+([0-9.]+) s\s+in all", ran.stderr)
        if ran.returncode or not found:
            return None, "fails: " + (ran.stderr.strip().splitlines() or ["?"])[-1][:200], ""
        busy = re.search(r"threads at work (\d+)%", ran.stderr)
        if best is None or float(found[1]) < best[0]:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            system = (f"slq2d: {after.ru_utime - before.ru_utime:.3f} s of all threads in the program, {after.ru_stime - before.ru_stime:.3f} s in the system, "
                      f"{after.ru_minflt - before.ru_minflt} pages asked for; {time.monotonic() - begun:.3f} s from its start to its end")
            best = (float(found[1]), busy[1] if busy else "", "\n".join([*(l for l in ran.stderr.splitlines() if l.startswith("slq2d:")), system]))
        if k and spent > limit / 10:
            break
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--slq2d", default=str(HERE.parent / "build" / "slq2d"))
    parser.add_argument("--out", default="slq2d-report.txt")
    parser.add_argument("--threads", default=None, help="comma-separated; default: 1 and the powers of two up to the number of cores, and that")
    parser.add_argument("--runs", type=int, default=5, help="runs of each, fewer of those that take long; the fastest counts")
    parser.add_argument("--limit", type=float, default=100, help="seconds after which a run is stopped")
    parser.add_argument("--quick", action="store_true", help="smaller states")
    parser.add_argument("--list", action="store_true", help="print the names of the programs and the memory they take")
    parser.add_argument("programs", nargs="*")
    args = parser.parse_args()
    if args.list:
        for name, _, what, memory, *_ in PROGRAMS:
            print(f"{name:<15}{memory:>5} GiB  {what if isinstance(what, str) else 'layers of rotations and cx, %d qubits, %d layers' % what}")
        return
    if not Path(args.slq2d).exists():
        sys.exit(f"there is no {args.slq2d}: run `make` first")
    # (Whether what is measured is what is there: patches that were applied since are not in it.)
    if args.slq2d == parser.get_default("slq2d") and subprocess.run(["make", "-q", "build/slq2d"], cwd=HERE.parent, capture_output=True).returncode == 1:
        sys.exit("build/slq2d is older than its sources: run `make` first (or name it with --slq2d, to measure it all the same)")
    unknown = [p for p in args.programs if p not in [q[0] for q in PROGRAMS]]
    if unknown:
        sys.exit(f"there is no program `{unknown[0]}` (see --list)")
    allowed = sorted(os.sched_getaffinity(0))
    count = cores(allowed)
    threads = [int(t) for t in args.threads.split(",")] if args.threads else sorted({t for t in (1 << k for k in range(12)) if t < count} | {count})
    columns = [(str(t), {"SLQ_THREADS": str(t)}) for t in threads]
    if not args.threads and len(allowed) > count:
        columns.append((str(len(allowed)), {"SLQ_THREADS": str(len(allowed))}))
    if not args.threads and count > 1:
        columns.append((f"{count} tied", {"SLQ_THREADS": str(count), "SLQ_PIN": "1"}))
        columns.append((f"{count} late", {"SLQ_THREADS": str(count), "SLQ_PIN": "3"}))
        columns.append((f"{count} near", {"SLQ_THREADS": str(count), "SLQ_PIN": "4"}))
        columns.append((f"{count} more", {"SLQ_THREADS": str(count), "SLQ_THREAD_BYTES": "65536"}))
        columns.append((f"{count} past", {"SLQ_THREADS": str(count), "SLQ_PASS_PAST": "20"}))
        columns.append((f"{count} wide", {"SLQ_THREADS": str(count), "SLQ_PASS_BITS": "16"}))
    columns.append(("auto", {}))
    for name in ("SLQ_THREADS", "SLQ_PIN", "SLQ_THREAD_BYTES", "SLQ_PASS_PAST", "SLQ_PASS_BITS"):
        os.environ.pop(name, None)
    text = ["What bench/report.py of slq2d found" + (" (--quick)" if args.quick else ""), ""]
    text += machine(allowed, count)
    here = str(HERE.parent)
    text.append(f"slq2d: {told(['git', '-C', here, 'log', '-1', '--format=%h %cd %s', '--date=short'])[:100] or 'not from a checkout'}"
                + (" (changed)" if told(["git", "-C", here, "status", "--porcelain", "slq2d.d", "hqir2d.d", "qasm2d.d"]) else ""))
    config = Path(args.slq2d).resolve().parent / "config" / "slq2d_config.txt"
    compiler = read(config).splitlines()[1:2]
    if compiler:
        text.append("Compiler: " + (told([str(Path(compiler[0]).with_name("ldc2")), "--version"]).splitlines() or ["?"])[0])
    text += ["", f"Seconds, the fastest of up to {args.runs} runs, by the number of threads:", "", f"{'':<15}" + "".join(f"{c[0]:>9}" for c in columns)]
    busy, profiles = [f"{'':<15}" + "".join(f"{c[0]:>9}" for c in columns)], []
    chosen = [p for p in PROGRAMS if not args.programs or p[0] in args.programs]
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="slq2d-report-") as work:
        for number, (name, file, what, memory, small, *more) in enumerate(chosen):
            if args.quick:
                what, memory = small, 0.1
            say = f"[{number + 1}/{len(chosen)}, {time.monotonic() - started:.0f} s] {name}"
            if memory * 1.2 > available():
                text.append(f"{name:<15}  (left out: it takes {memory} GiB)")
                continue
            print(say, end="", file=sys.stderr, flush=True)
            if file is None:
                source = Path(work, "circuit.qasm")
                source.write_text(circuit(*what))
                command = [args.slq2d, "--bits", str(source)]
            else:
                command = [os.path.join(work, "program")]
                built = subprocess.run([args.slq2d, "--no-cache", f"--exe={command[0]}", f"--run={what}", str(HERE / file)], capture_output=True, text=True)
                if built.returncode:
                    print("  does not build", file=sys.stderr)
                    text.append(f"{name:<15}  (does not build: {(built.stderr.strip().splitlines() or ['?'])[0][:150]})")
                    continue
            line, work_line, found = f"{name:<15}", f"{name:<15}", {}
            for label, settings in columns:
                seconds, note, profile = times(command, {**settings, **(more[0] if more else {})}, args.runs, args.limit)
                found[label] = profile
                line += f"{'-' if seconds is None else format(seconds, '.4f' if seconds < 1 else '.3f'):>9}"
                work_line += f"{note + '%' if seconds is not None and note else '-':>9}"
                print(f"  {label}: {'-' if seconds is None else format(seconds, '.3f')}", end="", file=sys.stderr, flush=True)
                if seconds is None:
                    profiles.append(f"{name}, {label}: {note}")
            print(file=sys.stderr)
            text.append(line)
            busy.append(work_line)
            for label in dict.fromkeys([columns[0][0], str(threads[-1])]):
                if found.get(label):
                    profiles += [f"{name}, threads: {label}", *("  " + l[len("slq2d:"):].strip() for l in found[label].splitlines()[:40]), ""]
            # (What there is so far, in case it is stopped.)
            Path(args.out).write_text("\n".join(text) + "\n", encoding="utf-8")
    text += ["", "How much of the time of the loops that they share the threads were at work:", "", *busy, "", f"Load at the end: {os.getloadavg()[0]:.2f}", "",
             "Profiles:", "", *profiles]
    Path(args.out).write_text("\n".join(text) + "\n", encoding="utf-8")
    print(f"{time.monotonic() - started:.0f} s; the report is in {args.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
