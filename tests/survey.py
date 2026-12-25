"""Drop-in survey: run every .slq file in a directory through the Silq
interpreter and through slq2d with the options the file asks for.

    python3 tests/survey.py SILQ SLQ2D DIRECTORY [RECORDS.jsonl] [JOBS] [FILE...]

With FILEs, only those files of the directory are run (`-` stands for no
records or for the default number of jobs).

A Silq test names its options in a leading `// args: ...` comment. Files
whose options run something (`--run`, `--run=`, `--run-on=`, `--run-on-each=`)
are run through both tools from inside the directory, with exactly those
options, and the standard output and exit status are compared; the state that
`dump` prints up to the numbers in it, which are slq2d's own. Of a program that
fails, everything it says about that is compared as well. Where the two
tools disagree they are both run several more times: a file whose output
varies measures something random. It is counted as random if some output of
slq2d is one of the interpreter's, and apart if none is after thirty runs of
each. (A random program whose first runs happen to agree counts as the same.)

With SLQ2D_SURVEY_MAINS=1 in the environment, a file whose options run
nothing but that has a `def main` is run as well, with its options and
`--run`: most of these are tests of the frontend, but a program that the
interpreter can run is one that slq2d has to run too.

Prints how many files slq2d refuses (and why), and for the rest whether it
prints what the interpreter prints. Each child runs in its own process group
with a memory cap, so a runaway is recorded instead of disturbing the rest.
"""
import atexit, collections, json, os, re, shlex, shutil, signal, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from differential import renumbered

silq, slq2d, directory = sys.argv[1:4]
silq, slq2d = [os.path.abspath(tool) if "/" in tool else tool for tool in (silq, slq2d)] # (they run in the directory)
jobs = int(sys.argv[5]) if len(sys.argv) > 5 and sys.argv[5] != "-" else os.cpu_count() or 1
only = set(sys.argv[6:])
work = Path(tempfile.mkdtemp(prefix="slq2d-survey-"))
atexit.register(shutil.rmtree, work, ignore_errors=True)
MEMORY_CAP = 4 << 30
RUNS = ("--run", "--run-on", "--run-on-each")


def limit():
    # Own process group (so a timeout can kill everything the child started)
    # and an address-space cap (so a runaway fails by itself, deterministically).
    import resource
    os.setsid()
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_CAP, MEMORY_CAP))


def run(cmd, timeout):
    p = subprocess.Popen(cmd, cwd=directory, text=True, errors="replace", stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, preexec_fn=limit,
                         env={**os.environ, "SLQ2D_CACHE": str(work)})
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.communicate()
        return None, "", "timeout"


MAINS = os.environ.get("SLQ2D_SURVEY_MAINS") == "1"


def options(path):
    head = path.read_bytes()[:400].decode("utf-8", "replace").lstrip()
    if head.startswith(("// skip", "//skip")):
        return None
    match = re.search(r"^// ?args:(.*)$", head, re.M)
    try:
        found = shlex.split(match.group(1).split("///")[0]) if match else []  # (behind that: the errors that the line expects)
    except ValueError:
        return None
    if any(o.split("=")[0] in RUNS for o in found):
        return found
    if MAINS and re.search(r"^def main\s*\(", path.read_text(encoding="utf-8", errors="replace"), re.M):
        return found + ["--run"]
    return None


def printed(ran):
    code, out, _ = ran
    return code, renumbered(out) if "QUANTUM STATE" in out else out


def said(err):
    # (Each tool names its own copy of the library.)
    return re.sub(r"\S*/library/", "library/", err)


def survey(path):
    args = options(path)
    if args is None:
        return {"file": path.name, "kind": "not run"}
    code, out, err = run([silq, *args, path.name], 30)
    if code is None:
        return {"file": path.name, "kind": "interpreter timeout"}
    got_code, got, got_err = run([slq2d, *args, path.name], 300)
    record = {"file": path.name, "args": args, "silq": [code, out[:300]], "slq2d": [got_code, got[:300]]}
    first = got_err.strip().splitlines()[0] if got_err.strip() else ""
    # What slq2d refuses is refused whatever the program would have printed.
    if got_code == 3 or "slq2d: unsupported" in first or first.startswith("slq2d: --"):
        reason = re.search(r"slq2d: (unsupported:? [^`]*?)(?: `|$)", first)
        prim = re.search(r"unsupported primitive `([^`]+)`", first)
        record.update(kind="refused", reason=("unsupported primitive " + prim.group(1)) if prim
                      else reason.group(1).strip() if reason else first[:80])
    elif got_code == 4:
        record.update(kind="generated D does not compile", message=got_err[:400])
    elif got_code is None:
        record.update(kind="slq2d timeout")
    elif printed((got_code, got, "")) == printed((code, out, "")):
        record.update(kind="identical" if said(got_err) == said(err) else "same output, different error", message=first[:200])
    else:
        # A difference may only mean that the program measures something
        # random: both sides run some more. A program whose outputs vary is
        # random if some output of slq2d is one of the interpreter's; if none
        # is after many more runs, that is counted apart, to be looked at (a
        # program with very many outcomes ends up there, and so does one
        # that slq2d gets wrong).
        reference = {printed((code, out, ""))} | {printed(run([silq, *args, path.name], 30)) for _ in range(6)}
        ours = {printed((got_code, got, ""))} | {printed(run([slq2d, *args, path.name], 300)) for _ in range(6)}
        if len(reference) > 1 or len(ours) > 1:
            if not reference & ours:
                reference |= {printed(run([silq, *args, path.name], 30)) for _ in range(24)}
                ours |= {printed(run([slq2d, *args, path.name], 300)) for _ in range(24)}
            if reference & ours:
                return {"file": path.name, "kind": "random"}
            record.update(kind="random, no common output", message=got_err[:300],
                          outcomes=[len(reference), len(ours)])
            return record
        record.update(kind="differs", message=got_err[:300])
    return record


files = sorted(path for path in Path(directory).glob("*.slq") if not only or path.name in only)
with ThreadPoolExecutor(max_workers=jobs) as pool:
    records = list(pool.map(survey, files))
if len(sys.argv) > 4 and sys.argv[4] != "-":
    with open(sys.argv[4], "w", encoding="utf-8") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False) + "\n")
tally = collections.Counter(record["kind"] for record in records)
print("files:", len(files))
for kind, count in tally.most_common():
    print(f"  {count:5d}  {kind}")
print("top reasons for refusing:")
for reason, count in collections.Counter(r["reason"] for r in records if r["kind"] == "refused").most_common(20):
    print(f"  {count:5d}  {reason}")
for record in records:
    if record["kind"] in ("differs", "random, no common output", "same output, different error", "generated D does not compile", "slq2d timeout"):
        print(f"{record['kind'].upper()} {record['file']} {' '.join(record.get('args', []))}: "
              f"silq={record['silq']!r} slq2d={record['slq2d']!r} {record.get('message', '')[:160]!r}")
