"""Coverage and agreement survey: run every .slq file in a directory through
the Silq interpreter and through slq2d, as `--run=main()` on both sides.

    python3 tests/survey.py SILQ SLQ2D D_COMPILER DIRECTORY [RECORDS.jsonl]

Prints how many files slq2d rejects (and why), and for those it accepts whether
the emitted program compiles, runs, and prints exactly what the interpreter
prints. Each child runs in its own process group with a memory cap, so a
runaway is recorded instead of disturbing the rest. Run it by itself: it is
sensitive to memory pressure from other jobs.
"""
import collections, os, re, subprocess, sys, tempfile
from pathlib import Path
silq, slq2d, dc, directory = sys.argv[1:5]
work = Path(tempfile.mkdtemp(prefix="slq2d-survey-"))
def limit():
    # Own process group (so a timeout can kill everything the child started)
    # and an address-space cap (so a runaway fails by itself, deterministically).
    import resource
    os.setsid()
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_CAP, MEMORY_CAP))
MEMORY_CAP = 4 << 30
def run(cmd, cwd=None, timeout=20):
    import signal
    p = subprocess.Popen(cmd, cwd=cwd, text=True, errors="replace", stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=limit)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        try: os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError: pass
        p.communicate()
        return None, "", "timeout"
records = []
tally = collections.Counter(); reasons = collections.Counter(); mismatches = []; other = []
files = sorted(Path(directory).glob("*.slq"))
for f in files:
    code, out, errtext = run([silq, "--run=main()", f.name], cwd=directory)
    if code is None: tally["interpreter timeout"] += 1; continue
    if code != 0 or "error" in out or "error" in errtext or not out.strip():
        tally["no deterministic interpreter result (error, no main, or no output)"] += 1; continue
    if run([silq, "--run=main()", f.name], cwd=directory)[1] != out:
        tally["interpreter output varies between runs"] += 1; continue
    tally["interpreter gives a stable result"] += 1
    d = work / (f.stem + ".d")
    code, _, errtext = run([slq2d, "--run=main()", "-o", str(d), f.name], cwd=directory)
    if code != 0:
        first = errtext.strip().splitlines()[0] if errtext.strip() else "no message"
        records.append({"file": f.name, "kind": "rejected", "message": first})
        m = re.search(r"slq2d: (unsupported [a-z -]+?)(?: `|$)", first)
        prim = re.search(r"unsupported primitive `([^`]+)`", first)
        reasons[("unsupported primitive " + prim.group(1)) if prim else (m.group(1) if m else re.sub(r"^\S+:\d+:(\d+:)? ?", "", first)[:70])] += 1
        tally["rejected by slq2d"] += 1; continue
    binary = work / f.stem
    code, cout, cerr = run([dc, f"-of={binary}", f"-od={work}", str(d)], timeout=120)
    if code != 0:
        tally["emitted D does not compile"] += 1; records.append({"file": f.name, "kind": "nocompile", "message": (cerr or cout).strip()[:300]}); other.append((f.name, (cerr or cout).strip().splitlines()[0][:150] if (cerr or cout).strip() else "")); continue
    code, got, gerr = run([str(binary)])
    if code != 0:
        tally["emitted program fails at run time"] += 1; records.append({"file": f.name, "kind": "runfail", "message": gerr.strip()[:300]}); other.append((f.name, gerr.strip().splitlines()[0][:150] if gerr.strip() else "")); continue
    if got == out: tally["accepted and output identical"] += 1; records.append({"file": f.name, "kind": "identical"})
    else: tally["accepted but output DIFFERS"] += 1; mismatches.append((f.name, out.strip()[:70], got.strip()[:70])); records.append({"file": f.name, "kind": "differs", "silq": out.strip()[:200], "slq2d": got.strip()[:200]})
import json
if len(sys.argv) > 5:
    with open(sys.argv[5], "w", encoding="utf-8") as fh:
        for r in records: fh.write(json.dumps(r, ensure_ascii=False) + "\n")
print("files:", len(files))
for k, v in tally.most_common(): print(f"  {v:5d}  {k}")
print("top rejection reasons:")
for k, v in reasons.most_common(14): print(f"  {v:5d}  {k}")
for name, a, b in mismatches[:10]: print(f"MISMATCH {name}: silq={a!r} slq2d={b!r}")
for name, msg in other[:10]: print(f"PROBLEM {name}: {msg}")
