# slq2d

Translate type-checked [Silq](https://github.com/silq-lang/silq) programs into D.

The Silq interpreter is the semantic reference, but it is slow for large classical-reversible programs. slq2d is a second way to run the *same* source: it links Silq's own frontend, so parsing, type checking and lowering are Silq's, and it emits D from the lowered tree. A function that only maps basis values to basis values, which is all of a lifted program, becomes plain D on machine words. A function that applies a gate works on a sparse list of basis states instead (see [Superposition](#superposition)). It covers a subset of Silq and refuses the rest by name.

## Build and use

slq2d is compiled together with Silq's frontend. The version it is known to work with is pinned as the `silq` submodule; `make` checks it out if it is missing and lets Silq's own `dependencies-release.sh` download the LDC that Silq names in `version-ldc.txt`. The same LDC compiles the emitted code.

```sh
git clone --recursive https://github.com/tgehr/slq2d && cd slq2d
make
build/slq2d --run='f(3:int[8])' -o out.d FILE.slq     # like `silq --run=EXPR FILE.slq`; may be repeated
build/slq2d -o out.d FILE.slq ENTRY...                # or: measure(ENTRY()) for named zero-argument functions
silq/ldc2-*/bin/ldmd2 -O out.d -of=out && ./out
```

The generated `main` prints each result exactly as `silq --run=EXPR` does: a classical value on one line, an unmeasured quantum value as a state with one term per line. A named entry is measured first, so it always prints a plain value. To build against another Silq checkout (with its `ast/` and `util/` submodules), pass `SILQ_SRC=/path/to/silq`; then nothing is fetched. The Silq library directory of the checkout it was built against is compiled in; `--library=DIR` or `SILQ_LIBRARY` overrides it. `LDMD` defaults to the LDC version named in the checkout's `version-ldc.txt`, falling back to `ldmd2` on `PATH`. `DFLAGS=-O` gives a faster emitter at the cost of a build of several minutes instead of about twenty seconds.

## What is supported

**Types.** `𝔹`; `int[n]` and `uint[n]`, as machine words for a literal width of at most 64 and as unbounded integers for any other; `ℕ` and `ℤ`, unbounded (a value of up to 62 bits is held in place, a larger one on the heap); `ℚ`, exact; `ℝ`, a float or, as in the simulator, still the exact number it was made from (see below); `ℤmod[n]` and `ℤstar[n]`; tuples; `𝔹^n` up to 64 bits, packed in one word; arrays and vectors of anything, nested too; union types as their members. `ℂ`, function values and type values are not supported yet.

**Expressions and statements.** Arithmetic, comparison and bit operations, `div`, `%`, `sub`, `^`, `/`; conversions with `as`, `coerce` and `:`; `gcd`, `floor`, `ceil` and the real functions of the prelude; `π`; array and tuple literals, comprehensions over a range, indexing, slicing, concatenation and `~=`; patterns that take tuples and arrays apart, including `head ~ tail`; `if`, `for`, `while`, `repeat`, `assert`, `forget`, `print`; global tables and constants; templates with value parameters (`f[w,h](…)`); and the prelude's `dup`, `array` and `vector`.

`X` on a bit is a flip. `measure` is the identity in a program without gates, where every value is a single basis value.

Anything else is a hard error naming the construct and source line, never a guess: among the larger gaps are lambdas, nested functions that use variables around them and `reverse`.

slq2d does not check `lifted`/`qfree` annotations. It rejects by construct, so an unannotated function made only of supported operations is translated.

## Superposition

A function that applies `H`, `Y`, `Z`, `phase`, `rotX`, `rotY` or `rotZ`, or that calls one that does, is emitted in *branch mode*; so is every function that measures, once some function reachable from the entry applies a gate. Everything else is emitted exactly as before, so a program without gates produces the same D as it always did.

In branch mode the state is a list of rows, each a basis state with a complex amplitude, and each quantum variable of the function is a column with one value per row. Classical variables stay ordinary D variables, since every row shares the classical control flow.

- **A statement without gates** is emitted as a nested D function of the row index and run once per row: the same code a lifted function gets, with quantum variables read from and written to their columns. A call of a lifted function is part of that code. Classical operands are computed once, ahead of the rows.
- **A gate** on a bit pairs up the rows that agree on everything else, found by hashing the live columns, and applies its 2×2 matrix to each pair; a row without a partner gets one if the gate gives its other value an amplitude. Rows whose amplitude is at most 1e-15 in magnitude are dropped, the interpreter's threshold. `Z`, `Y` and `rotZ` need no pairing, and `phase` multiplies amplitudes.
- **Effects inside expressions.** A gate, a measurement or a call into a superposition in the middle of an expression is performed first, in evaluation order, into a temporary of its own: `q += measure(H(bit))/(2·y)` is a gate, a measurement, and then a classical statement. What the expression reads before such an effect is taken first. A tuple defined from a tuple is defined component by component, so `(bit,y) := (H(0),2^k)` is a gate and a classical definition.
- **A quantum condition** around gates is a mask column; gates and per-row statements inside it touch only its rows, and classical statements inside it run once, whatever the rows. A condition whose branches contain no gate is simply part of a per-row statement.
- **A classical value that turns quantum** at the start of a loop becomes a column there. A quantum `ℤmod[n]` or `ℤstar[n]` is a column of residues with its modulus kept once (below 2^62); `x ·= c` with a classical `c` is one pass over the rows with a multiplication that needs no division.
- **Liveness.** A column takes part in pairing only while it holds a variable. A use that is not a const lookup consumes the variable, as in the interpreter, and so do `forget` and the forgets the frontend records at scope boundaries; `forget` then fails with `bad forget` if two rows have become the same basis state.
- **`measure`** evaluates its argument per row, picks a row with probability |amplitude|², keeps the rows with the same value and renormalises.
- **Calls** between branch-mode functions pass columns for quantum arguments and return one value per row.

Silq's own `test/shor_semiprime_kitaev.slq` (order finding with one control qubit, a residue in superposition, rational and real phases, continued fractions) runs as it is.

Not translated yet, and refused: quantum arrays and tuples as variables of a branch-mode function (bit vectors up to 64 bits are fine, and `x[i]:=H(x[i])` works on them), `return` under a quantum condition, a classical variable that a quantum condition turns quantum outside the start of a loop, a classical vector that a component write turns quantum, the pattern-matching undo of a user-written `with` block, square-bracket calls of branch-mode functions and gates in a block that is used as a value. Large states are processed on several threads: see below.

### Threads

Above 4,096 rows (`SLQ_PARALLEL_ROWS`) the work is split over a thread pool with one thread per CPU (`SLQ_THREADS`): per-row statements, hashing, `phase` and the gates that need no pairing run on consecutive pieces of the rows, and for the other gates the rows are spread over buckets by the top bits of their hash, so that partners share a bucket and each bucket is paired and updated on its own. New rows are appended in bucket order, so the result does not depend on timing. Compaction and growth go column by column in parallel. Spreading the rows over buckets, `measure` and the check after `forget` are still sequential, and every gate allocates its tables afresh.

The results are the same on any number of threads: the tests force every one of these paths on states of a few rows and run three programs with about a million rows each. Whether it is *faster* is not established. On the two-CPU virtual machine this was written on, those three programs take 0.78 to 0.81 s on one thread and 0.82 to 0.83 s on two; it has not been run on a machine with more cores.

## Behaviour copied from the simulator

- **Numbers keep their kind.** Silq has no conversion node where an integer or a rational is used as a real, and the simulator leaves the value as it is: `x:!ℝ` can hold `7/2` exactly, arithmetic on exact values stays exact, and `floor` of such a value is exact however large it is. A value becomes a float where the simulator converts: at `as`, `coerce` and `:`, in an array literal whose elements have different types, where a function returns, at the end of a branch whose variables continue with a wider type, and for a literal. The same places convert here, so `(1:!ℝ)/3` prints `0.3333333333333333` and `b := sqrt(2); b = 7/2` prints `7/2` in both.
- Floats print in the shortest form that reads back as the same number (`1e2`, `0.1`), rationals as `n/d`.
- `div` and `%` round toward negative infinity; fixed-width results wrap; a conversion to an integer rounds half up; a conversion to `𝔹` asks whether the number is not zero; a conversion to `ℕ` fails on a negative value.
- `&&` and `||` stop at a classical left operand that decides the result; after a quantum one both sides are evaluated.
- A classical `assert` in a branch of a quantum condition is performed whether or not any basis state takes the branch.
- A `forget` that names a value fails with `bad forget` if the value is another one, also in a program without gates.
- An out-of-range index or bit position is an error.

## Where it differs

- A measurement draws from D's default random generator, not from the simulator's, so two runs of a program whose outcome is random agree only in distribution.
- After a `return` under a quantum condition the simulator goes on with the basis states that did not return, even if there are none, and a classical `assert` further down still fails. In a program without gates slq2d returns; in branch mode such a `return` is refused. The same holds for a run-time error in a classical operand under a quantum condition that no basis state takes.
- `x div y` with a float among the operands is the float `3.0` in the simulator although its type is an integer; here it is the integer `3`.
- An exponent of type `ℚ` or `ℝ` that holds an integer (a variable that was given one) makes an exact power in the simulator and a float here.
- Amplitudes are computed in a different order than in the simulator, so a printed probability could in principle differ in its last digit. None does in the tests.

## What the D target provides

- Arrays are garbage-collected D slices, so nothing leaks across a long run.
- `const` array parameters are `const` in the emitted D, so a write the emitter should not produce fails to compile.
- Locals are default-initialised, and D's own bounds checks remain as a backstop behind the explicit ones.

## Known limits

- Named entries must take no arguments; use `--run=EXPR` to pass some.
- See [Superposition](#superposition) for what branch mode refuses.

## Tests

```sh
make test
```

This builds the interpreter of the pinned checkout first, as the reference. `SILQ=/path/to/silq/silq` names another one.

`tests/test_probes.py` runs small entry points through both the interpreter and the emitted D and requires the printed lines to be identical: integers beyond 64 bits, rationals, reals, modular integers and their conversions; gates, measurements and calls inside expressions; and cases that must fault on both sides. For superposition, 33 programs whose result is deterministic (an unmeasured state, or a measurement with a certain outcome) must print exactly the interpreter's text, five programs that branch mode cannot translate, each of which it once accepted and got wrong, must be refused, and the Shor example is run thirty times and must find a factor each time. The tests skip if a tool is missing. `tests/differential.py` is the harness and can be loaded by other projects.

`tests/survey.py` runs a whole directory of `.slq` files through both tools and reports what slq2d refuses and whether the rest prints what the interpreter prints.

## License

Not yet chosen; that is for the repository owner to decide. Silq itself is under the Boost Software License 1.0.
