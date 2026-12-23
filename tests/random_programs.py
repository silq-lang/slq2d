#!/usr/bin/env python3
"""Random Silq functions from much of the language, compared with the simulator.

    python3 tests/random_programs.py SILQ SLQ2D FIRST COUNT [KEEP]

Makes COUNT batches of functions, numbered from FIRST. The generator knows
the types of its variables only roughly: a function that Silq refuses is
dropped from its batch (most are fine). Of the others, each is run by
the simulator and by slq2d, and what they print has to be the same to the last
character; where the simulator reports an error, slq2d has to report one with
the same message. Functions that slq2d refuses are counted by the reason.

No function measures anything that is in a superposition, so every output is
determined. With KEEP, a directory, the batches in which something differs are
written there.
"""
import collections
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PER_BATCH = 24
FLAGS = "--dflags=-O0"  # (what matters is what slq2d writes, and that builds in half a second this way)


# ---- Types ----
# ("B",) a bit, ("N",) ℕ, ("Z",) ℤ, ("Q",) ℚ, ("I", n) and ("U", n) integers of
# n bits, ("T", …) a tuple, ("V", t, n) a vector, ("A", t) an array. A type is
# paired with whether it is quantum: a pair (type, quantum) for what has no
# components, and components have their own.
class Ty:
    def __init__(self, kind, args=(), quantum=False):
        self.kind, self.args, self.quantum = kind, tuple(args), quantum

    def __repr__(self):
        bang = "" if self.quantum else "!"
        if self.kind == "T":
            return "(" + "×".join(map(repr, self.args)) + ")" if self.args else "𝟙"
        if self.kind == "V":
            return f"({self.args[0]!r})^{self.args[1]}"
        if self.kind == "A":
            return f"({self.args[0]!r})[]"
        return bang + {"B": "𝔹", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "I": f"int[{(self.args or [0])[0]}]", "U": f"uint[{(self.args or [0])[0]}]"}[self.kind]

    def __eq__(self, other):
        return isinstance(other, Ty) and repr(self) == repr(other)

    def __hash__(self):
        return hash(repr(self))

    @property
    def classical(self):
        if self.kind == "T":
            return all(x.classical for x in self.args)
        if self.kind in "VA":
            return self.args[0].classical
        return not self.quantum

    def turned(self, quantum):
        """The same with every component quantum, or none."""
        if self.kind == "T":
            return Ty("T", [x.turned(quantum) for x in self.args])
        if self.kind == "V":
            return Ty("V", [self.args[0].turned(quantum), self.args[1]])
        if self.kind == "A":
            return Ty("A", [self.args[0].turned(quantum)])
        return Ty(self.kind, self.args, quantum and self.kind in "BIU")


BIT, QUBIT = Ty("B"), Ty("B", quantum=True)
NAT, INT, RAT = Ty("N"), Ty("Z"), Ty("Q")


class Function:
    """One function `t<k>` with the functions that it uses."""

    def __init__(self, rng, name):
        self.rng, self.name = rng, name
        self.counter = 0
        self.helpers = []      # (name, parameters [(type, const)], result, lifted)
        self.text = []
        self.reading = []      # variables that quantum conditions around read
        self.under = 0         # quantum conditions around
        self.loops = 0

    def fresh(self, prefix="v"):
        self.counter += 1
        return f"{prefix}{self.counter}"

    def pick(self, *options):
        return self.rng.choice(options)

    def chance(self, p):
        return self.rng.random() < p

    # ---- Types ----
    def scalar(self, quantum):
        kind = self.rng.choice(["B", "B", "B", "U", "I"] if quantum else ["B", "N", "N", "Z", "U", "I", "Q"])
        return Ty(kind, [self.pick(2, 3, 4, 8)] if kind in "UI" else [], quantum)

    def type(self, quantum, depth=2):
        kind = self.rng.random()
        if depth == 0 or kind < 0.6:
            return self.scalar(quantum)
        if kind < 0.75:
            return Ty("T", [self.type(quantum and self.chance(0.7), depth - 1) for _ in range(self.pick(2, 2, 3))])
        if kind < 0.88:
            return Ty("V", [self.type(quantum, depth - 1), self.pick(1, 2, 3)])
        return Ty("A", [self.type(quantum, depth - 1)])

    # ---- Expressions ----
    def literal(self, t):
        if t.kind == "B":
            return f"({self.pick(0, 1)}:{t!r})"
        if t.kind == "N":
            return f"({self.rng.randrange(6)}:!ℕ)"
        if t.kind == "Z":
            return f"({self.rng.randrange(-5, 6)}:!ℤ)"
        if t.kind == "Q":
            return f"(({self.rng.randrange(-5, 6)}:!ℤ)/({self.rng.randrange(1, 5)}:!ℤ))"
        if t.kind in "UI":
            n = t.args[0]
            lo, hi = (0, 2 ** n) if t.kind == "U" else (-2 ** (n - 1), 2 ** (n - 1))
            return f"({self.rng.randrange(lo, hi)}:{t!r})"
        if t.kind == "T":
            return "(" + ",".join(self.literal(x) for x in t.args) + ("," if len(t.args) == 1 else "") + ")"
        if t.kind == "V":
            if self.chance(0.3):
                return f"vector({t.args[1]},{self.literal(t.args[0])})"
            return f"([{','.join(self.literal(t.args[0]) for _ in range(t.args[1]))}]:{t!r})"
        return f"([{','.join(self.literal(t.args[0]) for _ in range(self.pick(0, 1, 2, 3)))}]:{t!r})"

    def places(self, env, t):
        """Reads of variables and of components of them that have the type."""
        found = []

        def inside(text, u, depth):
            if u == t:
                found.append(text)
            if depth == 0:
                return
            if u.kind == "T":
                for i, x in enumerate(u.args):
                    inside(f"{text}[{i}]", x, depth - 1)
            elif u.kind == "V" and u.args[1]:
                inside(f"{text}[{self.rng.randrange(u.args[1])}]", u.args[0], depth - 1)
        for name, u in env.items():
            inside(name, u, 2)
        return found

    def read(self, env, t):
        """A value of the type that leaves the variables as they are."""
        places = self.places(env, t)
        if places:
            place = self.rng.choice(places)
            return place if t.classical else f"dup({place})"
        return self.literal(t)

    def const(self, env, t):
        """The same where the value is only looked at."""
        places = self.places(env, t)
        return self.rng.choice(places) if places and self.chance(0.9) else self.literal(t)

    def integer(self, env, small=False):
        """A classical ℕ."""
        if small:
            return str(self.pick(0, 1, 1, 2, 2, 3))
        return self.expression(env, NAT, 1)

    def expression(self, env, t, depth=2):
        """A value of the type, from what the variables have; lifted."""
        rng = self.rng
        if depth == 0 or self.chance(0.25):
            return self.read(env, t)
        sub = lambda u: self.expression(env, u, depth - 1)
        look = lambda u: self.const(env, u) if self.chance(0.5) else sub(u)
        usable = [h for h in self.helpers if h[2] == t and h[3] and all(c for _, c in h[1])]
        if usable and self.chance(0.35):
            name, parameters, _, _ = rng.choice(usable)
            return f"{name}({','.join(look(u) for u, _ in parameters)})"
        if self.chance(0.08) and not t.kind == "Q":
            return f"(if {sub(BIT)} then {sub(t)} else {sub(t)})"
        if t.kind == "B":
            choice = rng.randrange(8)
            u = QUBIT if t.quantum and self.chance(0.8) else BIT
            if choice == 0:
                return f"(¬{look(t)})"
            if choice == 1:
                return f"({look(t)}⊕{look(u)})"
            if choice == 2:
                return f"({look(t)}&&{look(u)})"
            if choice == 3:
                return f"({look(u)}||{look(t)})"
            if choice in (4, 5):
                w = self.scalar(t.quantum)
                if t.quantum or w.kind in "BUI" or self.chance(0.7):
                    return f"({look(w)}{self.pick('==', '≠', '<', '≤', '>', '≥')}{look(w if self.chance(0.7) else w.turned(False))})"
            if choice == 6 and t.quantum:
                w = Ty("U", [self.pick(2, 3, 4)], True)
                return f"{self.const(env, w)}[{rng.randrange(w.args[0])}]" if self.places(env, w) else sub(t)
            return self.read(env, t)
        if t.kind in "NZ":
            choice = rng.randrange(9)
            if choice == 0:
                return f"({sub(t)}+{sub(t)})"
            if choice == 1:
                return f"({sub(t)}·{sub(t)})"
            if choice == 2:
                return f"({sub(t)} {'sub' if t.kind == 'N' else '-'} {sub(NAT)})"
            if choice == 3:
                return f"({sub(t)} div {rng.randrange(1, 5)})"
            if choice == 4:
                return f"({sub(t)}%{rng.randrange(1, 5)})"
            if choice == 5:
                arrays = [name for name, u in env.items() if u.kind in "AV"]
                if arrays:
                    return f"{rng.choice(arrays)}.length"
            if choice == 6 and t.kind == "N":
                return f"({sub(Ty('U', [self.pick(2, 3, 4)]))} as !ℕ)"
            if choice == 7:
                return f"({sub(NAT)}^{rng.randrange(0, 4)})"
            return self.read(env, t)
        if t.kind == "Q":
            return f"({sub(t)}{self.pick('+', '-', '·')}{sub(t if self.chance(0.6) else INT)})"
        if t.kind in "UI":
            choice = rng.randrange(7)
            u = t if self.chance(0.7) else t.turned(False)
            if choice in (0, 1):
                return f"({look(t)}{self.pick('+', '-', '·', '⊕', '&', '|')}{look(u)})"
            if choice == 2:
                return f"(~{look(t)})"
            if choice == 3 and t.quantum:
                return f"({look(t)}{self.pick('+', '-', '·')}{rng.randrange(0, 4)})"
            if choice == 4 and not t.quantum and t.kind == "U":
                return f"({look(t)} {self.pick('div', '%')} {rng.randrange(1, min(4, 2 ** t.args[0]))})"
            return self.read(env, t)
        if t.kind == "T":
            return "(" + ",".join(sub(x) for x in t.args) + ("," if len(t.args) == 1 else "") + ")"
        if t.kind == "V":
            element, n = t.args
            if self.chance(0.3):
                return f"vector({n},{look(element)})"
            if self.chance(0.3):
                i = self.fresh("i")
                return f"([{self.expression({**env, i: NAT}, element, depth - 1)} for {i} in 0..{n}]:{t!r})"
            return f"([{','.join(sub(element) for _ in range(n))}]:{t!r})"
        element = t.args[0]
        choice = rng.randrange(5)
        if choice == 0:
            return f"({sub(t)}~{sub(t)})"
        if choice == 1:
            i = self.fresh("i")
            return f"([{self.expression({**env, i: NAT}, element, depth - 1)} for {i} in 0..{self.pick(0, 1, 2, 3)}]:{t!r})"
        if choice == 2 and self.places(env, t):
            place = self.const(env, t)
            return f"({'dup(' if not t.classical else ''}{place}[{self.pick(0, 0, 1)}..{place}.length]{')' if not t.classical else ''}:{t!r})"
        if choice == 3:
            return f"array({self.pick(0, 1, 2, 3)},{look(element)})"
        return f"([{','.join(sub(element) for _ in range(self.pick(0, 1, 2)))}]:{t!r})"

    # ---- Statements ----
    def block(self, env, count, depth):
        """Statements that leave the same variables behind, of the same types."""
        inner = dict(env)
        lines = []
        for _ in range(count):
            lines += self.statement(inner, depth, inside=True)
        for name in [name for name in inner if name not in env]:
            # What the block made ends in it.
            lines += [f"measure({name});" if False else ""]
        return " ".join(x for x in lines if x)

    def changeable(self, env, quantum=None):
        return [name for name, t in env.items() if name not in self.reading and (quantum is None or t.classical != quantum)]

    def statement(self, env, depth, inside=False):
        rng = self.rng
        kinds = ["gate"] * 5 + ["update"] * 5 + ["component"] * 3 + ["call"] * 3 + ["phase", "swap", "with"]
        if not self.under:
            kinds += ["print", "assign", "assign", "assign"]
        else:
            kinds += ["print"]
        if not inside:
            kinds += ["define"] * 4 + ["define classical"] * 3 + ["function", "unpack", "append", "append", "undo"]
        if depth > 0:
            kinds += ["if classical"] * 2 + ["if quantum"] * 3 + ["for"] * 2 + ["while", "repeat"]
        kind = rng.choice(kinds)
        quantum = self.changeable(env, True)
        classical = [name for name in self.changeable(env, False)] if not self.under else []
        if kind == "define":
            name, t = self.fresh(), self.type(True)
            text = f"{name}:={self.expression(env, t)};"
            env[name] = t
            return [text]
        if kind == "define classical":
            name, t = self.fresh("c"), self.type(False)
            text = f"{name}:={self.expression(env, t)};"
            env[name] = t
            return [text]
        if kind == "gate":
            qubits = [p for n in quantum for p in self.places({n: env[n]}, QUBIT)]
            if not qubits:
                return []
            place = rng.choice(qubits)
            gate = self.pick("H", "H", "X", "Y", "Z", "rotY(π/3,", "rotX(1/2,", "rotZ(1/3,")
            return [f"{place}:={gate}{'' if gate.endswith(',') else '('}{place});"]
        if kind == "phase":
            condition = self.expression(env, QUBIT, 1)
            return [f"if {condition} {{ phase({self.pick('π', 'π/2', 'π/3', '1/2')}); }}"]
        if kind == "update":
            names = [n for n in quantum + classical if env[n].kind in "BUINZ"]
            if not names:
                return []
            name = rng.choice(names)
            t = env[name]
            others = {n: u for n, u in env.items() if n != name}
            value = self.expression(others, t if t.quantum and self.chance(0.6) else t.turned(False), 1)
            if t.kind == "B":
                return [f"{name}⊕={value};"]
            if t.kind == "N":
                return [f"{name}{self.pick('+=', '·=')}{value};"]
            return [f"{name}{self.pick('+=', '-=') if t.kind in 'UI' or self.chance(0.7) else '·='}{value};"]
        if kind == "component":
            names = [n for n in quantum + classical if env[n].kind in "TV"]
            if not names:
                return []
            name = rng.choice(names)
            t = env[name]
            index = rng.randrange(len(t.args) if t.kind == "T" else t.args[1])
            u = t.args[index] if t.kind == "T" else t.args[0]
            others = {n: x for n, x in env.items() if n != name}
            if u.kind == "B" and (u.quantum or not self.under):
                return [f"{name}[{index}]⊕={self.expression(others, u.turned(False) if not u.quantum or self.chance(0.4) else u, 1)};"]
            if u.kind in "UIZ" and (u.quantum or not self.under):
                return [f"{name}[{index}]{self.pick('+=', '-=')}{self.expression(others, u.turned(False) if not u.quantum or self.chance(0.4) else u, 1)};"]
            if u.classical and not self.under:
                return [f"{name}[{index}]={self.expression(env, u, 1)};"]
            return []
        if kind == "assign":
            if not classical:
                return []
            name = rng.choice(classical)
            return [f"{name}={self.expression(env, env[name])};"]
        if kind == "print":
            t = self.type(False, 1)
            return [f"print({self.expression(env, t, 1)});"]
        if kind == "swap":
            names = [n for n in quantum if env[n].kind == "V" and env[n].args[1] > 1]
            if names and self.chance(0.6):
                name = rng.choice(names)
                i, j = rng.sample(range(env[name].args[1]), 2)
                return [f"({name}[{i}],{name}[{j}]):=({name}[{j}],{name}[{i}]);"]
            pairs = [(a, b) for a in quantum for b in quantum if a < b and env[a] == env[b]]
            if pairs:
                a, b = rng.choice(pairs)
                return [f"({a},{b}):=({b},{a});"]
            return []
        if kind == "with":
            qubits = [n for n in quantum if env[n] == QUBIT]
            if len(qubits) < 1:
                return []
            name = self.fresh("w")
            source = self.expression(env, QUBIT, 1)
            target = rng.choice(qubits)
            if target in source:
                return []
            return [f"with {{ {name}:={source}; }} do {{ if {name} {{ {target}:={self.pick('H', 'X', 'Z')}({target}); }} }}"]
        if kind == "call":
            usable = [h for h in self.helpers if h[2] is not None and any(not c for _, c in h[1])]
            rng.shuffle(usable)
            for name, parameters, result, _ in usable:
                # (A parameter that is consumed comes back as the result.)
                target = [i for i, (_, c) in enumerate(parameters) if not c][0]
                names = [n for n in quantum + classical if env[n] == parameters[target][0]]
                if not names:
                    continue
                variable = rng.choice(names)
                others = {n: x for n, x in env.items() if n != variable}
                arguments = [variable if i == target else self.const(others, u) for i, (u, _) in enumerate(parameters)]
                return [f"{variable}:={name}({','.join(arguments)});"]
            return []
        if kind == "function":
            return self.nested(env)
        if kind == "unpack":
            names = [n for n in self.changeable(env) if env[n].kind in "TV" and (len(env[n].args) if env[n].kind == "T" else env[n].args[1])]
            if not names:
                return []
            name = rng.choice(names)
            t = env.pop(name)
            parts = t.args if t.kind == "T" else [t.args[0]] * t.args[1]
            new = [self.fresh() for _ in parts]
            env.update(zip(new, parts))
            return [f"({','.join(new)}{',' if len(new) == 1 else ''}):={name};"]
        if kind == "append":
            names = [n for n in self.changeable(env) if env[n].kind == "A"]
            if not names:
                return []
            name = rng.choice(names)
            others = {n: x for n, x in env.items() if n != name}
            element = env[name].args[0]
            if self.chance(0.5):
                return [f"{name}~=[{self.expression(others, element, 1)}];"]
            return [f"for {self.fresh('i')} in 0..{self.pick(1, 2)} {{ {name}~=[{self.expression(others, element, 1)}]; }}"]
        if kind == "undo":
            # A value that is made and forgotten again.
            name, t = self.fresh("u"), self.type(True, 1)
            value = self.expression(env, t, 1)
            return [f"{name}:={value};", f"forget({name}={value});"]
        if kind == "if classical":
            condition = self.expression(env, BIT)
            then = self.block(env, self.pick(1, 2, 3), depth - 1)
            other = self.block(env, self.pick(1, 2), depth - 1) if self.chance(0.4) else None
            return [f"if {condition} {{ {then} }}" + (f" else {{ {other} }}" if other is not None else "")]
        if kind == "if quantum":
            condition = self.expression(env, QUBIT, self.pick(0, 1, 1, 2))
            read = [n for n in env if re.search(rf"\b{n}\b", condition)]
            self.reading += read
            self.under += 1
            then = self.block(env, self.pick(1, 2, 3), depth - 1)
            other = self.block(env, self.pick(1, 2), depth - 1) if self.chance(0.4) else None
            self.under -= 1
            del self.reading[len(self.reading) - len(read):]
            return [f"if {condition} {{ {then} }}" + (f" else {{ {other} }}" if other is not None else "")]
        if kind == "for":
            i = self.fresh("i")
            lo, hi = self.pick(0, 0, 1), self.pick(1, 2, 3)
            body = self.block({**env, i: NAT}, self.pick(1, 2, 3), depth - 1) if False else self.loop(env, i, depth)
            return [f"for {i} in {self.pick(f'{lo}..{hi}', f'[{lo}..{hi})', f'({hi}..-1..{lo}]')} {{ {body} }}"]
        if kind == "repeat":
            return [f"repeat {self.pick(1, 2, 3)} {{ {self.block(env, self.pick(1, 2, 3), depth - 1)} }}"]
        if kind == "while":
            if self.under or inside:
                return []
            k = self.fresh("k")
            body = self.block(env, self.pick(1, 2), depth - 1)
            env[k] = NAT
            return [f"{k}:=0:!ℕ;", f"while {k}<{self.pick(1, 2, 3)} {{ {body} {k}+=1; }}"]
        raise AssertionError(kind)

    def loop(self, env, i, depth):
        self.reading.append(i)
        text = self.block({**env, i: NAT}, self.pick(1, 2, 3), depth - 1)
        self.reading.pop()
        return text

    # ---- Functions ----
    def helper(self, env=None):
        """A function: one that gives a value made from what it looks at, or one
        that changes what it is handed. With `env` it can use those variables."""
        rng = self.rng
        name = self.fresh("f")
        around = env or {}
        if self.chance(0.5):
            parameters = [(self.type(self.chance(0.6), 1), True) for _ in range(self.pick(1, 2, 2))]
            names = [self.fresh("p") for _ in parameters]
            quantum = any(not t.classical for t, _ in parameters)
            result = self.type(quantum and self.chance(0.8), 1)
            scope = {**around, **{n: t for n, (t, _) in zip(names, parameters)}}
            head = ",".join(f"const {n}:{t!r}" for n, (t, _) in zip(names, parameters))
            say = f"print({self.expression({n: t for n, t in scope.items() if t.classical}, NAT, 1)}); " if self.chance(0.25) else ""
            text = f"def {name}({head})lifted:{result!r}{{ {say}return {self.expression(scope, result)}; }}"
            return text, (name, parameters, result, True)
        t = self.type(True, 1)
        extra = [(self.type(self.chance(0.6), 0), True) for _ in range(self.pick(0, 1, 1))]
        own, names = self.fresh("p"), [self.fresh("p") for _ in extra]
        scope = {**around, own: t, **{n: u for n, (u, _) in zip(names, extra)}}
        saved = self.reading, self.under
        self.reading, self.under = list(around) + names, 0
        body = " ".join(x for _ in range(self.pick(1, 2, 3)) for x in self.statement(scope, 1, inside=True))
        self.reading, self.under = saved
        head = ",".join([f"{own}:{t!r}"] + [f"const {n}:{u!r}" for n, (u, _) in zip(names, extra)])
        text = f"def {name}({head}){self.pick('mfree', 'mfree', '')}{{ {body} return {own}; }}"
        return text, (name, [(t, False)] + extra, t, False)

    def nested(self, env):
        visible = {n: t for n, t in env.items() if self.chance(0.5) and n not in self.reading}
        text, helper = self.helper({n: t for n, t in visible.items()})
        self.helpers.append(helper)
        return [text]

    def make(self):
        rng = self.rng
        lines = []
        for _ in range(self.pick(0, 1, 2, 2)):
            text, helper = self.helper()
            helper_name = f"{self.name}_{helper[0]}"
            lines.append(re.sub(rf"\b{helper[0]}\b", helper_name, text))
            self.helpers.append((helper_name,) + helper[1:])
        env = {}
        body = []
        for _ in range(self.pick(1, 2, 3)):
            name, t = self.fresh(), self.type(True)
            body.append(f"{name}:={self.literal(t)};")
            env[name] = t
        if self.chance(0.7):
            name = self.fresh("q")
            body.append(f"{name}:=H(0:𝔹);")
            env[name] = QUBIT
        for _ in range(rng.randrange(3, 12)):
            body += self.statement(env, 2)
        names = list(env)
        lines.append(f"def {self.name}(){{ {' '.join(x for x in body if x)} return ({','.join(names)}{',' if len(names) == 1 else ''}); }}")
        return lines


def batch(number):
    rng = random.Random(number)
    made = []
    for k in range(PER_BATCH):
        for _ in range(20):
            try:
                made.append(Function(rng, f"t{k}").make())
                break
            except (IndexError, ValueError):
                continue
    return made


def run(command, cwd, timeout=120):
    try:
        done = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout)
        return done.stdout, done.stderr, done.returncode
    except subprocess.TimeoutExpired:
        return "", "timeout", -1


def well_typed(silq, functions, work):
    """Those of the functions that Silq accepts."""
    alive = dict(enumerate(functions))
    while alive:
        owner, lines = {}, []
        for k, text in alive.items():
            for line in text:
                lines.append(line)
                owner[len(lines)] = k
        (work / "batch.slq").write_text("\n".join(lines) + "\n")
        out, err, _ = run([silq, "batch.slq"], work)
        bad = {owner.get(int(m[1])) for m in re.finditer(r"^batch\.slq:(\d+):\d+: error", out + err, re.M)}
        if not bad:
            if "rror" in out + err or "ssert" in err:
                return {}, (out + err)[:300]
            return alive, None
        for k in bad:
            alive.pop(k, None)
    return {}, None


def message(err):
    for line in err.splitlines():
        if "error: " in line:
            said = line[line.index("error: ") + 7:]
            # (Of `dup(x[1..0])` the simulator computes the type first, in which that is `0 sub 1`.)
            return "slice lower bound exceeds slice upper bound" if said == "result of sub is negative" and "location missing" in line else said
    return None


def plain(out):
    """What is printed, without the sign of an angle that is zero but for rounding
    (and the space beside it): slq2d multiplies phases in another order than the
    simulator."""
    return re.sub("∠ *", "∠", out).replace("∠-0.0000000", "∠0.0000000")


def compare(silq, slq2d, number, keep, tally):
    functions = batch(number)
    with tempfile.TemporaryDirectory(prefix="slq2d-random-") as directory:
        work = Path(directory)
        alive, trouble = well_typed(silq, functions, work)
        tally["not Silq"] += len(functions) - len(alive)
        if trouble:
            tally["frontend trouble"] += 1
            print(f"batch {number}: the frontend says: {trouble}")
        names = [f"t{k}" for k in alive]
        reference = {}
        for name in names:
            reference[name] = run([silq, f"--run={name}()", "batch.slq"], work)
            if reference[name][1] == "timeout" or "Internal" in reference[name][1]:
                tally["simulator gives up"] += 1
                del reference[name]
        names = [name for name in names if name in reference]
        different = []

        def judge(name, ours):
            theirs = reference[name]
            if message(theirs[1]) != message(ours[1]) or plain(theirs[0]) != plain(ours[0]):
                different.append((name, theirs, ours))
                tally["different"] += 1
            else:
                tally["same error" if message(theirs[1]) else "identical"] += 1

        def alone(name):
            ours = run([slq2d, "--no-cache", FLAGS, f"--run={name}()", "batch.slq"], work, 300)
            if ours[2] == 3 or "slq2d: unsupported" in ours[1]:
                reason = re.sub(r"`[^`]*`", "`…`", ours[1].split("slq2d: ", 1)[-1].splitlines()[0])[:110]
                tally["refused"] += 1
                tally["refused: " + re.sub(r"\(ast\..*", "", reason).strip()] += 1
                print(f"batch {number} {name}: refused: {ours[1].splitlines()[0][:230]}")
            else:
                judge(name, ours)

        # All in one program; where that does not work, one by one.
        good = [name for name in names if message(reference[name][1]) is None]
        together = run([slq2d, "--no-cache", FLAGS] + [f"--{'and-run' if k else 'run'}={name}()" for k, name in enumerate(good)] + ["batch.slq"], work, 600) if good else ("", "", 0)
        if good and together[2] == 0 and not together[1] and plain(together[0]) == plain("".join(reference[name][0] for name in good)):
            tally["identical"] += len(good)
        else:
            for name in good:
                alone(name)
        for name in names:
            if name not in good:
                alone(name)
        for name, theirs, ours in different:
            print(f"batch {number} {name}: DIFFERENT")
            for who, what in (("silq", theirs), ("slq2d", ours)):
                print(f"    {who}: {what[0][:300]!r} {what[1][:300]!r}")
            if keep:
                k = int(name[1:])
                Path(keep, f"r{number}_{name}.slq").write_text("\n".join(alive[k]) + "\n")


def main():
    silq, slq2d = (str(Path(tool).resolve()) for tool in sys.argv[1:3])
    first, count = int(sys.argv[3]), int(sys.argv[4])
    keep = sys.argv[5] if len(sys.argv) > 5 else None
    if keep:
        Path(keep).mkdir(exist_ok=True)
    tally = collections.Counter()
    for number in range(first, first + count):
        compare(silq, slq2d, number, keep, tally)
    for what, n in sorted(tally.items(), key=lambda x: (":" in x[0], -x[1])):
        print(f"{n:6} {what}")
    sys.exit(1 if tally["different"] else 0)


if __name__ == "__main__":
    main()
