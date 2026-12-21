# slq2c

Translate type-checked, lifted [Silq](https://github.com/silq-lang/silq) functions into C.

The Silq interpreter is the semantic reference, but it is slow for large classical-reversible programs. slq2c is a second way to run the *same* source: it links Silq's own frontend, so parsing, type checking and lowering are Silq's, and it emits C from the lowered tree, treating every value as a computational-basis value. That is sound for lifted code. It is a reference executor, not a general Silq backend: gates, phases and measurement are rejected.

## Build and use

slq2c is compiled together with Silq's frontend, so it needs a Silq source checkout (with its `ast/` and `util/` submodules) and that checkout's LDC.

```sh
make SILQ_SRC=/path/to/silq
build/slq2c /path/to/silq/library FILE.slq ENTRY... > out.c
cc -O2 out.c -o out && ./out
```

Each `ENTRY` is a zero-argument function; the generated `main` prints its result, one line per entry. `LDMD` defaults to the LDC version named in the checkout's `version-ldc.txt`, falling back to `ldmd2` on `PATH`. `DFLAGS=-O` gives a faster emitter at the cost of a build of several minutes instead of about half a minute.

## What is supported

`𝔹`, `int[n]`/`uint[n]` up to 64 bits, classical `ℕ`/`ℤ`, tuples, `𝔹^n` bit vectors up to 64 bits (packed in one word), arrays of scalars, global classical tables, quantum-indexed reads and writes, `if`, range `for`, templates with value parameters (`f[w,h](…)`), and the prelude's `dup`, `array` and `vector`.

Anything else is a hard error naming the construct and source line, never a guess. That includes `X`, `H`, `phase` and `measure`.

slq2c does not check `lifted`/`qfree` annotations. It rejects by construct, so an unannotated function made only of supported operations is translated.

## Behaviour copied from the interpreter

- `div` and `%` round toward negative infinity; fixed-width results wrap.
- `&&` and `||` evaluate both operands. An out-of-range index on the right is an error even when the left operand decides the result, so guard table reads with nested `if`s.
- An out-of-range index or bit position aborts. The interpreter prints `index out of bounds` but still exits with status 0; the emitted C exits non-zero.

## Known limits

- Arrays are allocated with `malloc` and never freed: fine for one call, wrong for a long run.
- Entries must take no arguments.
- Ordering comparisons on `uint[64]` are rejected.

## Tests

```sh
make test SILQ=/path/to/silq/silq SILQ_SRC=/path/to/silq
```

`tests/test_probes.py` runs 24 small entry points through both the interpreter and the emitted C and requires equal results, plus 5 cases that must fault on both sides, and checks that gates are rejected. The tests skip if a tool is missing. `tests/differential.py` is the harness and can be loaded by other projects.

Checked against Silq commit `a62ddc1925565c7c5efc1d37f4562674a43f43b9`.

## License

Not yet chosen; that is for the repository owner to decide. Silq itself is under the Boost Software License 1.0.
