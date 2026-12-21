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

`𝔹`, `int[n]`/`uint[n]` up to 64 bits, classical `ℕ`/`ℤ`, tuples, `𝔹^n` bit vectors up to 64 bits (packed in one word), arrays of scalars or bit vectors, array and tuple literals, array concatenation and `~=`, global classical tables and constants, quantum-indexed reads and writes, constant tuple indexing, `if`, `for`, `while`, `repeat`, templates with value parameters (`f[w,h](…)`), and the prelude's `dup`, `array` and `vector`.

`X` on a bit is a flip. `measure` is the identity in a program without gates, where every value is a single basis value.

Anything else is a hard error naming the construct and source line, never a guess. A variable that one function uses at two different representations (say a tuple and then an array) is also refused.

slq2d does not check `lifted`/`qfree` annotations. It rejects by construct, so an unannotated function made only of supported operations is translated.

## Superposition

A function that applies `H`, `Y`, `Z`, `phase`, `rotX`, `rotY` or `rotZ`, or that calls one that does, is emitted in *branch mode*; so is every function that measures, once some function reachable from the entry applies a gate. Everything else is emitted exactly as before, so a program without gates produces the same D as it always did.

In branch mode the state is a list of rows, each a basis state with a complex amplitude, and each quantum variable of the function is a column with one value per row. Classical variables stay ordinary D variables, since every row shares the classical control flow.

- **A statement without gates** is emitted as a nested D function of the row index and run once per row: the same code a lifted function gets, with quantum variables read from and written to their columns. A call of a lifted function is part of that code.
- **A gate** on a bit pairs up the rows that agree on everything else, found by hashing the live columns, and applies its 2×2 matrix to each pair; a row without a partner gets one if the gate gives its other value an amplitude. Rows whose amplitude is at most 1e-15 in magnitude are dropped, the interpreter's threshold. `Z`, `Y` and `rotZ` need no pairing, and `phase` multiplies amplitudes.
- **A quantum condition** around gates is a mask column; gates and per-row statements inside it touch only its rows. A condition whose branches contain no gate is simply part of a per-row statement.
- **Liveness.** A column takes part in pairing only while it holds a variable. A use that is not a const lookup consumes the variable, as in the interpreter, and so do `forget` and the forgets the frontend records at scope boundaries; `forget` then fails with `bad forget` if two rows have become the same basis state.
- **`measure`** evaluates its argument per row, picks a row with probability |amplitude|², keeps the rows with the same value and renormalises.
- **Calls** between branch-mode functions pass columns for quantum arguments and return one value per row.

Not translated yet, and refused: quantum arrays and tuples as variables of a branch-mode function (bit vectors up to 64 bits are fine, and `x[i]:=H(x[i])` works on them), a gate or measurement in the middle of a larger expression (bind it to a variable first), `return` under a quantum condition, a classical variable that a quantum condition turns quantum, a classical vector that a component write turns quantum, the pattern-matching undo of a user-written `with` block, square-bracket calls of branch-mode functions, real-valued variables (angles may be constant expressions and classical integers), nested functions and `reverse`. Large states are processed on several threads: see below.

### Threads

Above 4,096 rows (`SLQ_PARALLEL_ROWS`) the work is split over a thread pool with one thread per CPU (`SLQ_THREADS`): per-row statements, hashing, `phase` and the gates that need no pairing run on consecutive pieces of the rows, and for the other gates the rows are spread over buckets by the top bits of their hash, so that partners share a bucket and each bucket is paired and updated on its own. New rows are appended in bucket order, so the result does not depend on timing. Compaction and growth go column by column in parallel. Spreading the rows over buckets, `measure` and the check after `forget` are still sequential, and every gate allocates its tables afresh.

The results are the same on any number of threads: the tests force every one of these paths on states of a few rows and run three programs with about a million rows each. Whether it is *faster* is not established. On the two-CPU virtual machine this was written on, those three programs take 0.78 to 0.81 s on one thread and 0.82 to 0.83 s on two; it has not been run on a machine with more cores.

## Behaviour copied from the interpreter

- `div` and `%` round toward negative infinity; fixed-width results wrap.
- `&&` and `||` evaluate both operands. An out-of-range index on the right is an error even when the left operand decides the result, so guard table reads with nested `if`s.
- An out-of-range index or bit position is an error. The interpreter prints `index out of bounds` but still exits with status 0; the emitted program throws and exits non-zero.

## Where it differs

- `ℕ` and `ℤ` are unbounded in Silq but are held in a 64-bit `long` here. Their arithmetic is overflow-checked: a result that does not fit stops the program with `overflow in unbounded integer arithmetic` rather than wrapping, and a literal that does not fit is refused.
- A measurement draws from D's default random generator, not from the interpreter's, so two runs of a program whose outcome is random agree only in distribution.
- Amplitudes are computed in a different order than in the interpreter, so a printed probability could in principle differ in its last digit. None does in the tests or the survey below.

## What the D target provides

- Arrays are garbage-collected D slices, so nothing leaks across a long run.
- `const` array parameters are `const` in the emitted D, so a write the emitter should not produce fails to compile.
- Locals are default-initialised, and D's own bounds checks remain as a backstop behind the explicit ones.

## Known limits

- Named entries must take no arguments; use `--run=EXPR` to pass some.
- An ordering comparison between `uint[64]` and a different type is rejected (two `uint[64]` operands are fine).
- See [Superposition](#superposition) for what branch mode refuses.

## Tests

```sh
make test
```

This builds the interpreter of the pinned checkout first, as the reference. `SILQ=/path/to/silq/silq` names another one.

`tests/test_probes.py` runs small entry points through both the interpreter and the emitted D and requires the printed lines to be identical, plus cases that must fault on both sides and overflow that must fail. For superposition, 33 programs whose result is deterministic (an unmeasured state, or a measurement with a certain outcome) must print exactly the interpreter's text, and six programs that branch mode cannot translate, each of which it once accepted and got wrong, must be refused. The tests skip if a tool is missing. `tests/differential.py` is the harness and can be loaded by other projects.

`tests/survey.py` runs a whole directory of `.slq` files through both tools. On Silq's own `test/` directory at commit `a62ddc1925565c7c5efc1d37f4562674a43f43b9` (4,017 files, about 2,600 of which give a stable interpreter result for `main()`):

| outcome | files |
|---|---:|
| accepted, output identical | 489 |
| accepted, output differs | 1 |
| accepted, but fails to compile or fails at run time | 0 |
| rejected | 2,101 |

The one difference is `lowerLoopSplit32.slq`, which measures a superposed bit and so has two possible outputs; both tools produce both, about equally often, and the survey happened to catch them apart. It only filters out programs whose interpreter output differed between its own two runs. The counts move by a few between runs for the same reason.

The largest groups of rejections are statements and call forms outside the subset (nested functions, lambdas, calls on the result of a call), gates and measurements inside larger expressions, and integer types whose width is not a literal.

## License

Not yet chosen; that is for the repository owner to decide. Silq itself is under the Boost Software License 1.0.
