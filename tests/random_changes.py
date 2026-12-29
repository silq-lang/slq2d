#!/usr/bin/env python3
"""Silq's own tests with a few places changed, run by the simulator and by slq2d.

    python3 tests/random_changes.py SILQ SLQ2D DIRECTORY FIRST COUNT [OUT] [--dumps]

DIRECTORY is Silq's `test`. Program number N is one of its files that run and do not measure something random, with one to three
changes: a number, an operator or a variable is another one, a classical bit is a qubit, a statement is
left out, doubled, exchanged with the next, or under a condition, something is printed, `main` is called under a
quantum condition or twice, and the like. Most of what comes out is no program, and is changed anew until the frontend
takes it. What the two tools print, and where and how the program fails, has to be the same; if not, and if it is
not random, the program is written to OUT (as N.slq, with what both said). With `--dumps` the changes are statements that
print the state, in one to three places, and sometimes another one; the numbers of the references do not count.
"""
import json, os, random, re, signal, subprocess, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from differential import renumbered

TOKEN = re.compile(r"//[^\n]*|/\*.*?\*/|\"(?:\\.|[^\"\\])*\"|\d+(?:\.\d+)?|[^\W\d]\w*|:=|<-|←|\+=|-=|·=|⊕=|<=|>=|!=|==|→|⇒|\.\.|\s+|.", re.S)
KEYWORDS = set("def dat return if else then for in while repeat import measure const lifted qfree mfree true false let coerce as pun sub div H X Y Z rX rY rZ phase dup forget main print dump exit abort "
               "ℕ ℤ ℚ ℝ ℂ 𝔹 B N Z Q R C uint int qfixed rat vector π pi with do assert reverse λ typeof sqrt exp log sin cos floor ceil round".split())
GROUPS = [["+", "-", "·", "*", "sub", "div", "%", "^", "/"], ["<", ">", "≤", "≥", "=", "≠", "==", "!=", "<=", ">="], ["∧", "∨", "⊕", "&&", "||", "&", "|"],
          ["+=", "-=", "·=", "⊕=", ":=", "="], ["H", "X", "Y", "Z"], ["uint", "int"], ["qfree", "mfree", "lifted", ""], ["ℕ", "ℤ", "ℚ", "ℝ"], ["true", "false", "H(0:𝔹)", "H(1:𝔹)"], ["return", "return measure", "return dup"]]


def is_name(t):
    return re.fullmatch(r"[^\W\d]\w*", t) and t not in KEYWORDS


class Changed:
    """The text of a file, with changes."""
    def __init__(self, text, r, dumps=False):
        self.dumps = dumps
        self.r, self.text = r, re.sub(r"^\s*//.*\n", "", text, flags=re.M)

    def tokens(self, wanted):
        t = TOKEN.findall(self.text)
        where = [i for i, x in enumerate(t) if wanted(x) and not x.startswith(("//", "/*", '"'))]
        return t, where

    def lines(self, wanted=lambda l: l.rstrip().endswith(";")):
        l = self.text.split("\n")
        return l, [i for i, x in enumerate(l) if wanted(x)]

    def names(self):
        return [t for t in TOKEN.findall(self.text) if is_name(t)]

    def replace(self, wanted, by):
        t, where = self.tokens(wanted)
        if not where:
            return False
        i = self.r.choice(where)
        new = by(t[i])
        if new is None or new == t[i]:
            return False
        t[i] = new
        self.text = "".join(t)
        return True

    def number(self):
        return self.replace(str.isdigit, lambda x: self.r.choice(["0", "1", "2", "3", "4", str(int(x) + 1), str(max(0, int(x) - 1))]))

    def computed(self):
        """A number is what a function gives, everywhere where it is written or in one place."""
        if "def num_(" in self.text:
            return False
        t, where = self.tokens(str.isdigit)
        if not where:
            return False
        i = self.r.choice(where)
        n = t[i]
        for j in where if self.r.random() < 0.5 else [i]:
            if t[j] == n:
                t[j] = f"num_({n})"
        self.text = "".join(t) + self.r.choice(["\ndef num_(k:!ℕ)lifted⇒k;\n", "\ndef num_(k:!ℕ)lifted{ for i in 0..k { k=k; } return k; }\n", "\ndef num_(k:!ℕ)lifted{ if k=0 { return 0; } return num_(k sub 1)+1; }\n"])
        return True

    def operator(self):
        def other(x):
            g = self.r.choice([g for g in GROUPS if x in g])
            return self.r.choice(g)
        return self.replace(lambda x: any(x in g for g in GROUPS), other)

    def variable(self):
        names = self.names()
        return bool(names) and self.replace(is_name, lambda x: self.r.choice(names))

    def around(self):
        f = self.r.choice(["measure(%s)", "dup(%s)", "H(%s)", "X(%s)", "(%s,%s)", "[%s]", "¬%s", "(%s)", "-%s"])
        return self.replace(is_name, lambda x: f.replace("%s", x))

    def bit(self):
        a = re.search(r"\b[01]:!?𝔹|\bfalse\b|\btrue\b", self.text[(k := self.r.randrange(len(self.text) + 1)):])
        if not a:
            return False
        self.text = self.text[:k + a.start()] + self.r.choice(["H(0:𝔹)", "H(1:𝔹)", "X(0:𝔹)", "measure(X(0:𝔹))"]) + self.text[k + a.end():]
        return True

    def mode(self):
        a = [m for m in re.finditer(r"\bconst |\bqfree\b|\bmfree\b|\blifted\b|!(?=[\w𝔹(])|measure(?=\()|: ?(?=[^=\n]*=)", self.text)]
        if not a:
            return False
        m = self.r.choice(a)
        self.text = self.text[:m.start()] + self.text[m.end():]
        return True

    def add_mode(self):
        a = [m.start() for m in re.finditer(r"(?<=[(,])\s*(?=[^\W\d]\w*\s*:)|(?<=:)(?=[𝔹ℕℤℝui])", self.text)]
        if not a:
            return False
        k = self.r.choice(a)
        self.text = self.text[:k] + ("!" if self.text[k - 1] == ":" else "const ") + self.text[k:]
        return True

    def negate(self):
        a = list(re.finditer(r"\bif ([^{}\n]+?)\s*\{", self.text))
        if not a:
            return False
        m = self.r.choice(a)
        self.text = self.text[:m.start(1)] + "¬(" + m[1] + ")" + self.text[m.end(1):]
        return True

    def statement(self):
        l, where = self.lines()
        if not where:
            return False
        i = self.r.choice(where)
        indent = l[i][:len(l[i]) - len(l[i].lstrip())]
        name = self.r.choice(self.names() or ["x"])
        what = self.r.randrange(8)
        if what == 0:
            del l[i]
        elif what == 1:
            l.insert(i, l[i])
        elif what == 2 and i + 1 < len(l):
            l[i], l[i + 1] = l[i + 1], l[i]
        elif what == 3:
            l[i] = f"{indent}if {name} {{ {l[i].strip()} }}"
        elif what == 4:
            l[i] = f"{indent}for i_ in 0..{self.r.randrange(4)} {{ {l[i].strip()} }}"
        else:
            other = self.r.choice(self.names() or ["x"])
            l.insert(i + self.r.randrange(2), indent + self.r.choice([
                "print({0});", "print({0});", "dump();", "{0}:=dup({0});", "{0}={0};", "{0}:={0};", "if {0} {{ phase(π/4); }}", "if {0} {{ {1}:=X({1}); }}", "{0}:=H({0});",
                "({0},{1}):=({1},{0});", "{0}[0]:=X({0}[0]);", "{0}[0]:=H({0}[0]);", "forget({0});", "{0}+={1};", "{0}⊕={1};", "if {0} {{ return {1}; }}", "{0}_:={0};", "if {0} {{ {1}+=1; }}",
                "{0}:=measure({0});", "{0}:=({0},{1});", "{0}:=[{0},{0}];", "with {{ {0}_:=dup({0}); }} do {{ if {0}_ {{ phase(1); }} }}", "if ¬{0} {{ print({1}); }}"]).format(name, other))
        self.text = "\n".join(l)
        return True

    def main(self):
        if not re.search(r"^def main\s*\(\)", self.text, re.M):
            return False
        self.text = re.sub(r"\bmain\b", "main_", self.text) + "\n" + self.r.choice([
            "def main(){ c_:=H(0:𝔹); if c_ { r_:=main_(); }else{ r_:=main_(); } return (c_,r_); }",
            "def main(){ c_:=H(0:𝔹); if c_ { main_(); } return c_; }",
            "def main(){ r_:=main_(); s_:=main_(); return (r_,s_); }",
            "def main(){ r_:=[]; for i in 0..3 { r_~=[main_()]; } return r_; }",
            "def main(){ c_:=H(0:𝔹); r_:=if c_ then main_() else main_(); return (c_,r_); }",
            "def main(){ (r_,s_):=(main_(),H(0:𝔹)); if s_ { t_:=dup(r_); }else{ t_:=dup(r_); } return (r_,s_,t_); }",
            "def main(){ f_:=main_; return (f_(),f_()); }",
            "def main(){ c_:=H(0:𝔹); if c_ { return (0:𝔹,main_()); } r_:=main_(); return (c_,r_); }"]) + "\n"
        return True

    def dump(self):
        l, where = self.lines()
        where = [i for i in where if l[i][:1] in " \t"]
        if not where:
            return False
        i = self.r.choice(where)
        l.insert(i + self.r.randrange(2), l[i][:len(l[i]) - len(l[i].lstrip())] + "dump();")
        self.text = "\n".join(l)
        return True

    def change(self):
        r = self.r
        if self.dumps:
            for _ in range(r.choice([1, 1, 2, 3])):
                self.dump()
            if r.randrange(3):
                return self.text
        kinds = [self.number, *[self.computed] * r.choice([0, 0, 0, 3]), self.operator, self.variable, self.around, self.bit, self.mode, self.add_mode, self.negate, self.statement, self.statement, self.statement, self.main]
        for _ in range(r.choice([1, 1, 2, 2, 3])):
            for _ in range(5):
                if r.choice(kinds)():
                    break
        return self.text


def limit():
    import resource
    os.setsid()
    resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))


def run(cmd, folder, timeout, cache):
    p = subprocess.Popen(cmd, cwd=folder, text=True, errors="replace", stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, preexec_fn=limit, env={**os.environ, "SLQ2D_CACHE": cache})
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


def seen(ran):
    code, out, err = ran
    return code, renumbered(out) if "QUANTUM STATE" in out else out, re.sub(r"\S*/library/", "library/", err)


def candidates(directory):
    r = []
    for f in sorted(Path(directory).glob("*.slq")):
        text = f.read_text(encoding="utf-8", errors="replace")
        if re.match(r"\s*// ?args: *--run *(\n|$)", text) and len(text) < 6000:
            r.append(f)
    return r


def program(number, files, folder, silq, cache, dumps=False):
    """Changes a file until the frontend takes it: its name, or None."""
    r = random.Random(number)
    f = r.choice(files)
    text = f.read_text(encoding="utf-8", errors="replace")
    name = os.path.join(folder, "changed%d.slq" % number)
    for _ in range(30):
        new = Changed(text, r, dumps).change()
        with open(name, "w", encoding="utf-8") as o:
            o.write(new)
        code, out, err = run([silq, os.path.basename(name)], folder, 10, cache)
        if code == 0:
            return name, f.name
    os.unlink(name)
    return None, f.name


def compare(name, folder, silq, slq2d, cache):
    """Whether both tools do the same with it: `same`, `random`, `slow`, or what differs."""
    base = os.path.basename(name)
    want = run([silq, "--run", base], folder, 10, cache)
    if want[0] is None or want[0] < 0 or "Memory allocation failed" in want[2] or "out of memory" in want[2]:
        return "slow", want, None
    got = run([slq2d, "--run", base], folder, 200, cache)
    if seen(want) == seen(got):
        return "same" if want[0] == 0 else "fails the same", want, got
    a, b = {seen(want)}, {seen(got)}
    for _ in range(12):
        a.add(seen(run([silq, "--run", base], folder, 10, cache)))
        b.add(seen(run([slq2d, "--run", base], folder, 200, cache)))
        if a & b:
            return "random", want, got
    if len(a) > 3 or len(b) > 3:
        return "random, nothing in common", want, got
    return "DIFFERENT", want, got


def campaign(silq, slq2d, directory, numbers, keep=None, dumps=False):
    """How often each outcome came, and what is to be said about the programs that differ."""
    files, tally, said = candidates(directory), {}, []
    with tempfile.TemporaryDirectory(prefix="slq2d-changes-") as folder:
        cache = os.path.join(folder, ".cache")
        os.mkdir(cache)
        # (A test can import others.)
        for f in Path(directory).glob("*.slq"):
            os.symlink(f, os.path.join(folder, f.name))
        for number in numbers:
            name, of = program(number, files, folder, silq, cache, dumps)
            if not name:
                tally["no program"] = tally.get("no program", 0) + 1
                continue
            how, want, got = compare(name, folder, silq, slq2d, cache)
            tally[how] = tally.get(how, 0) + 1
            if how in ("DIFFERENT", "random, nothing in common"):
                text = f"{number} ({of}): {how}\n    silq: {want[0]} {want[1][:200]!r} {want[2][:300]!r}\n    slq2d: {got[0]} {got[1][:200]!r} {got[2][:300]!r}"
                if how == "DIFFERENT":
                    said.append(text)
                if keep:
                    print(text, flush=True)
                    os.makedirs(keep, exist_ok=True)
                    with open(name, encoding="utf-8") as i, open(os.path.join(keep, f"{number}.slq"), "w", encoding="utf-8") as o:
                        o.write(i.read())
            os.unlink(name)
    return tally, said


def main():
    silq, slq2d, directory, first, count = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    dumps = "--dumps" in sys.argv
    keep = next((x for x in sys.argv[6:] if x != "--dumps"), None)
    tally, said = campaign(silq, slq2d, directory, range(first, first + count), keep, dumps)
    if not keep:
        print("\n".join(said), end="\n" if said else "")
    print(", ".join(f"{n} {k}" for k, n in sorted(tally.items(), key=lambda x: -x[1])))
    sys.exit(1 if said else 0)


if __name__ == "__main__":
    main()
