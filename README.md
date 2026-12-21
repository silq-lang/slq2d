# slq2d

Translate type-checked, lifted [Silq](https://github.com/silq-lang/silq) functions into D.

The Silq interpreter is the semantic reference, but it is slow for large classical-reversible programs. slq2d is a second way to run the *same* source: it links Silq's own frontend, so parsing, type checking and lowering are Silq's, and it emits D from the lowered tree, treating every value as a computational-basis value. That is sound for lifted code. It is a reference executor, not a general Silq backend: gates, phases and measurement are rejected.

## Build and use

slq2d is compiled together with Silq's frontend, so it needs a Silq source checkout (with its `ast/` and `util/` submodules) and that checkout's LDC. The same LDC compiles the emitted code.

```sh
make SILQ_SRC=/path/to/silq
build/slq2d --run='f(3:int[8])' -o out.d FILE.slq     # like `silq --run=EXPR FILE.slq`
build/slq2d -o out.d FILE.slq ENTRY...                # or: named zero-argument functions
ldmd2 -O out.d -of=out && ./out
```

The generated `main` prints each result on its own line, formatted like `silq --run` (see below for the one exception). The Silq library directory of the checkout it was built against is compiled in; `--library=DIR` or `SILQ_LIBRARY` overrides it. `LDMD` defaults to the LDC version named in the checkout's `version-ldc.txt`, falling back to `ldmd2` on `PATH`. `DFLAGS=-O` gives a faster emitter at the cost of a build of several minutes instead of about half a minute.

## What is supported

`𝔹`, `int[n]`/`uint[n]` up to 64 bits, classical `ℕ`/`ℤ`, tuples, `𝔹^n` bit vectors up to 64 bits (packed in one word), arrays of scalars or bit vectors, array and tuple literals, array concatenation and `~=`, global classical tables and constants, quantum-indexed reads and writes, constant tuple indexing, `if`, `for`, `while`, `repeat`, templates with value parameters (`f[w,h](…)`), and the prelude's `dup`, `array` and `vector`.

Two operations on quantum values are accepted because they map basis values to basis values: `X` on a bit is a flip, and `measure` is the identity. Anything that can create a superposition or a phase (`H`, `phase`, rotations) is refused.

Anything else is a hard error naming the construct and source line, never a guess. A variable that one function uses at two different representations (say a tuple and then an array) is also refused.

slq2d does not check `lifted`/`qfree` annotations. It rejects by construct, so an unannotated function made only of supported operations is translated.

## Behaviour copied from the interpreter

- `div` and `%` round toward negative infinity; fixed-width results wrap.
- `&&` and `||` evaluate both operands. An out-of-range index on the right is an error even when the left operand decides the result, so guard table reads with nested `if`s.
- An out-of-range index or bit position is an error. The interpreter prints `index out of bounds` but still exits with status 0; the emitted program throws and exits non-zero.

## Where it differs

- `ℕ` and `ℤ` are unbounded in Silq but are held in a 64-bit `long` here. Their arithmetic is overflow-checked: a result that does not fit stops the program with `overflow in unbounded integer arithmetic` rather than wrapping, and a literal that does not fit is refused.
- **Unmeasured quantum results print differently.** For a result it holds as a quantum value, the interpreter prints a state, such as ` √1.0000000 · |5⟩`; slq2d prints `5`. Which form the interpreter uses depends on how the value was produced, not on its static type (`--run='main()'` and `--run='id(5:int[8])'` can differ for the same type), and that rule is not reproduced here. Measured results, and all classical ones, match exactly.

## What the D target provides

- Arrays are garbage-collected D slices, so nothing leaks across a long run.
- `const` array parameters are `const` in the emitted D, so a write the emitter should not produce fails to compile.
- Locals are default-initialised, and D's own bounds checks remain as a backstop behind the explicit ones.

## Known limits

- Named entries must take no arguments; use `--run=EXPR` to pass some.
- An ordering comparison between `uint[64]` and a different type is rejected (two `uint[64]` operands are fine).
- Every value is a single basis value: there is no superposition, so nothing here simulates quantum behaviour.

## Tests

```sh
make test SILQ=/path/to/silq/silq SILQ_SRC=/path/to/silq
```

`tests/test_probes.py` runs small entry points through both the interpreter and the emitted D and requires the printed lines to be identical, plus cases that must fault on both sides, overflow that must fail, and gates that must be refused. The tests skip if a tool is missing. `tests/differential.py` is the harness and can be loaded by other projects.

`tests/survey.py` runs a whole directory of `.slq` files through both tools. On Silq's own `test/` directory at commit `a62ddc1925565c7c5efc1d37f4562674a43f43b9` (4,017 files, about 2,600 of which give a stable interpreter result for `main()`):

| outcome | files |
|---|---:|
| accepted, output identical | 381 |
| accepted, output differs only in the state notation described above | 20 |
| accepted, but fails to compile or fails at run time | 0 |
| rejected | 2,210 |

About 700 of the rejections are `H`. The largest remaining groups are calls on the result of a call, nested functions and lambdas, and integer types whose width is not a literal. The counts move by a few between runs because the survey filters out programs whose interpreter output varies.

## License

Not yet chosen; that is for the repository owner to decide. Silq itself is under the Boost Software License 1.0.
