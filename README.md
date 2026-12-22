# slq2d

Run [Silq](https://github.com/silq-lang/silq) programs by translating them to D.

`slq2d` takes the command line of the Silq simulator. It links Silq's own frontend, so parsing, type checking and lowering are Silq's; from the lowered tree it writes a D program, builds it with the D compiler that Silq pins, and runs it. A function that only maps basis values to basis values, which is all of a lifted program, becomes plain D on machine words. A function that applies a gate works on a sparse list of basis states instead (see [Superposition](#superposition)). The simulator stays the reference: what slq2d runs must print what `silq` prints, and what it cannot translate yet it refuses by name.

## Build

```sh
git clone --recursive https://github.com/tgehr/slq2d && cd slq2d
make            # fetches the pinned Silq's D compiler on first use, then builds build/slq2d
make test       # builds the pinned interpreter as well and compares the two
```

The Silq frontend that slq2d is known to work with is the `silq` submodule. `make` checks it out if it is missing and lets Silq's own `dependencies-release.sh` download the LDC that Silq names in `version-ldc.txt`; that compiler builds slq2d and, later, the programs slq2d emits. To build against another checkout instead, pass `SILQ_SRC=/path/to/silq` (with its `ast/` and `util/` submodules); then nothing is fetched. `LDMD` and `SILQ` override the compiler and the interpreter used by the tests, and `DFLAGS=-O` gives a faster emitter for a build that takes minutes instead of about twenty seconds.

## Use

```sh
build/slq2d program.slq                    # run main, like `silq --run program.slq`
build/slq2d --run='f(3:int[8])' lib.slq    # run an expression; source files are optional
build/slq2d --run-on='(3,4)' program.slq   # main on an argument; --run-on-each=[a,b,…] for several
```

Only Silq source files are given without a leading `--`. The options of the simulator mean what they mean there:

| option | |
|---|---|
| `--run` | run the main function; this is what happens without it as well |
| `--run=exp` | run an expression in a scope that imports the files, if there are any |
| `--run-on=exp`, `--run-on-each=exp` | call the main function on an argument, or on each element of an array |
| `--repeat=n` | run `n` times |
| `--seed=n` | fix the random generator (see [Where it differs](#where-it-differs)) |
| `--inference-limit`, `--remove-loops`, `--split-components`, `--arithmetic-*`, `--unsafe-capture-const`, `--noboundscheck`, `--error-json` | passed to the frontend |

and slq2d adds its own:

| option | |
|---|---|
| `--main-function=name` | the function that `--run`, `--run-on` and `--run-on-each` call (default `main`) |
| `--and-run=exp` | one more expression in the same program; may be repeated |
| `--root=name` | also translate this function, without running it; may be repeated |
| `--emit-d[=file]` | print the D program, or write it to a file, instead of running it |
| `--exe=file` | build the program as `file` and do not run it |
| `--dc=cmd`, `--dflags=flags` | D compiler (default `$DC`, else the pinned one) and its flags. The default, `-O3 -mcpu=native`, is optimized for the processor of this machine and keeps bounds checks and assertions; a program that is to run on another machine wants `--dflags=-O3` |
| `--yolo` | build without those checks (`-O3 -release -boundscheck=off -mcpu=native`): a program that would have failed one of them does something undefined instead. On the benchmark below the difference stayed within what equal runs differ by, on both machines that it was timed on |
| `--no-cache` | build even if the same program was built before |
| `--clear-cache` | remove every build from the cache first, see below; alone, that is all it does |
| `--threads=n`, `--parallel-rows=n` | for large superpositions, see [Large states](#large-states) |
| `--library=dir` | Silq library directory (default: that of the checkout slq2d was built with) |

A program prints each result exactly as the simulator does: a classical value on one line, an unmeasured quantum value as a state with one term per line. Run-time errors go to standard error and give exit status 1, as there. Status 3 means that slq2d refused a construct or an option, 4 that the D compiler rejected what slq2d wrote, which is a bug in slq2d. `--trace`, `--summarize`, `--check`, `--compile`, `--project-forget`, `--lsp`, `--stdin`, `--print-format=json-stream`, `--top` and the compact and cartesian state formats are refused.

**How a program is built.** The Silq files are read and translated to a D program on every run. What every program needs, the runtime, is compiled once per slq2d, compiler and set of flags; the program is compiled against it, linked and started. With the default flags, on the machine this is written on, the first run after a build of slq2d takes about seven seconds for the runtime; after it a program that only computes takes 0.2 s from the command to its output and one that applies gates 1.7 s, as the passes over the state are compiled for the program (0.4 s with `--dflags=-O0`, for a program that is slower). `--emit-d` writes one self-contained D file, runtime included, for `ldmd2 -O file.d`; it uses `pragma(LDC_inline_ir)` for 128-bit arithmetic and so needs LDC.

**The cache.** Both are kept: in `$SLQ2D_CACHE`, else in `$XDG_CACHE_HOME/slq2d`, else in `~/.cache/slq2d` (`--help` ends with where that is here). A program is kept under a hash of the D program, the runtime, the flags and the compiler (its path, size and date, and for `-mcpu=native` the processor), and a run starts it from there, in a hundredth of a second, only if all of that is what it was: so what runs is always what the files say now, and an edit that is taken back finds the earlier build again. Nothing but that directory is written to, and `rm -r` on it or `--clear-cache` loses nothing but time. A build makes room there first:

- programs that were not run for 30 days go, and all but the 200 that were run last (about 0.5 MB each);
- runtimes that no program was built with for 30 days go, and all but the 4 used last (about 2 MB each), none of them within an hour of its last use, when a build may still be reading it;
- what an interrupted build left behind goes after an hour.

Only what slq2d names itself is ever removed, whatever else is in the directory: forty hexadecimal digits for a program, `rt-` before them for a runtime, the number of a process after them while it is built.

## What is supported

**Types.** `𝔹`; `int[n]` and `uint[n]`, as machine words for a literal width of at most 64 and as unbounded integers for any other; `ℕ` and `ℤ`, unbounded (a value of up to 62 bits is held in place, a larger one on the heap); `ℚ`, exact; `ℝ`, a float or, as in the simulator, still the exact number it was made from (see below); `ℤmod[n]` and `ℤstar[n]`; tuples; `𝔹^n` up to 64 bits, packed in one word; arrays and vectors of anything, nested too; union types as their members. `ℂ`, a complex number of two floats or, as in the simulator, still the real number it was made from. Functions: a lambda, a function defined inside another one with what it uses from around it, a function that is passed, returned or kept in a variable, and functions with parameters that are types (see [Functions as values](#functions-as-values)). A function as a component of a tuple or an array is not supported yet, nor is a type as a value.

**Expressions and statements.** Arithmetic, comparison and bit operations, `div`, `%`, `sub`, `^`, `/`; conversions with `as`, `coerce` and `:`; `gcd`, `floor`, `ceil` and the real and complex functions of the prelude; `π` and literals such as `0.5i`; array and tuple literals, comprehensions over a range or over the components of a value, indexing, slicing, concatenation and `~=`; assignment to a component of an array or a tuple; patterns that take tuples and arrays apart, including `head ~ tail`; `if`, `for` with or without a step, `while`, `do … while` with or without its block between rounds, `repeat`, `assert`, `forget`, `print`; global tables and constants; templates with value parameters (`f[w,h](…)`); a call whose arguments are the components of one tuple; `with … do …`; a function on the left of a definition (`f(c,y) := x`) and `reverse(f)` (see [Calls that run backwards](#calls-that-run-backwards)); `dup`, `array`, `vector`, `measure`, `X`, `H`, `Y`, `Z`, `phase`, `rotX`, `rotY`, `rotZ`.

Anything else is refused with the construct and the source line, never guessed: among the larger gaps are quantum arrays, tuples and integers of a computed width as variables of a function that works on a superposition, functions that hold quantum variables there, the type `⊥`, union types whose witness is not the length of an array, functions as components of tuples and arrays, and a `return` under a quantum condition in such a function.

### Functions as values

Which function a function value is, is known at every place where it is used, in the programs that slq2d accepts: a closure has a *shape*, the definition together with the function that made it, and a function is emitted once per *instance*, a shape together with what its parameters that are types or functions were given, much as a compiler emits a generic function once per use. `twice(adder(2))` calls an instance of `twice` for the lambda inside `adder`. What is left of a closure at run time is the values it captured, taken when it was made, as the simulator takes them. A function value whose function is not known where it is called (one of two lambdas picked by a condition that is not a constant, say) is refused. A function that is printed is printed as the simulator prints it, with its definition and what it captured.

A type that is given to a function can mention values of the caller (`same[uint[n]](x)`, `𝔹^(m+1)`): the function is handed those values beside its arguments, and so is every function that is defined inside it, so that it knows the width or the length wherever it converts to the type. (Before, such a call was refused, unless the function that was called happened to have a variable of the same name.)

slq2d does not check `lifted`, `qfree` or `mfree`: the frontend has done that.

### Calls that run backwards

`f(c,y) := x` defines `y` as what `f` has to be given beside `c` to give `x`, and `reverse(f)` is a function of the prelude that does just that; the end of a `with` block is made of such definitions. The frontend can turn a function around (`ast/reverse.d`: the statements in reverse, each one undone), and the simulator asks it to when such a definition runs, for the function that `f` is then. slq2d asks when it translates the definition, for the function that `f` is in the instance at hand, and translates what it gets like any other function. The steps around the call are the simulator's: which arguments the function leaves alone and which it consumes decides what the reversed function is given and what it gives back; a function that leaves all its arguments alone is not reversed at all, its value being forgotten as what the call gives (`dup(x) := y` is `forget(y=dup(x))`); a reversed function holds what the function holds, and the function itself if it calls it.

What the frontend cannot reverse (an early `return`, a `do`-`while` loop, a measurement) is an error when the program gets there, as in the simulator, with what the frontend says about it; the rest of the block is not translated, as it would use what was never defined.

## Superposition

A function that applies `H`, `Y`, `Z`, `phase`, `rotX`, `rotY` or `rotZ`, or that calls one that does, is emitted in *branch mode*; so is every function that measures, once some function reachable from an entry applies a gate. Everything else is plain D, and a program without gates never touches the machinery below.

In branch mode the state is a list of rows, each a basis state with a complex amplitude, and each quantum variable of the function is a column with one value per row. Classical variables stay ordinary D variables, since every row shares the classical control flow.

- **A statement without gates** is emitted as a nested D function that loops over a range of rows: the code a lifted function gets, with quantum variables read from and written to their columns. A call of a lifted function is part of that code. Classical operands are computed once, ahead of the rows.
- **A gate** on a bit pairs up the rows that agree on everything else and applies its 2×2 matrix to each pair; a row without a partner gets one if the gate gives its other value an amplitude. The rows are kept in order, so pairs are found by walking them (see [Large states](#large-states)). Rows whose amplitude is at most 1e-15 in magnitude are dropped, the simulator's threshold. `Z`, `Y` and `rotZ` need no pairing, and `phase` multiplies amplitudes.
- **Effects inside expressions.** A gate, a measurement or a call into a superposition in the middle of an expression is performed first, in evaluation order, into a temporary of its own: `q += measure(H(bit))/(2·y)` is a gate, a measurement, and then a classical statement. What the expression reads before such an effect is taken first. A tuple defined from a tuple is defined component by component, so `(bit,y) := (H(0),2^k)` is a gate and a classical definition.
- **A quantum condition** around gates is a mask column; gates and per-row statements inside it touch only its rows, and classical statements inside it run once, whatever the rows. A condition whose branches contain no gate is simply part of a per-row statement.
- **A classical value that turns quantum** at the start of a loop becomes a column there, and so does a classical vector of bits when one of its components is given a quantum value (`x[i] := H(x[i])`). A quantum `ℤmod[n]` or `ℤstar[n]` is a column of residues with its modulus kept once (below 2^62); `x ·= c` with a classical `c` is one pass over the rows with a multiplication that needs no division.
- **Liveness.** A column takes part in pairing only while it holds a variable. A use that is not a const lookup consumes the variable, as in the simulator, and so do `forget` and the forgets the frontend records at scope boundaries; `forget` then fails with `bad forget` if two rows have become the same basis state. What is forgotten can be a value that is made for it (`forget(H(x)=0)`): its gates are applied first, every row has to have the value that is named, and what was consumed on either side of the `=` is gone.
- **A variable that a function would consume a copy of** (a `const` parameter handed on to a function that takes its argument for good) is copied into a column of its own first: the function called works on the column it is given.
- **`measure`** evaluates its argument per row, picks a row with probability |amplitude|², keeps the rows with the same value and renormalises.
- **Calls** between branch-mode functions pass columns for quantum arguments and return one value per row.

Silq's own `test/shor_semiprime_kitaev.slq` (order finding with one control qubit, a residue in superposition, rational and real phases, continued fractions) runs as it is.

### Large states

The way a superposition is stored and worked on is that of the simulator [qblaze](https://qblaze.org), with a variable where qblaze has a qubit. `SLQ_PROFILE=1` makes a program print its largest state, where the time went, how much of it lay outside the loops that the threads share, how much of that the threads were at work, how many rows all passes over the state read and wrote, and how much of its memory the system gave in huge pages.

- **Rows.** A row is one record, its columns and then its amplitude, of 3, 4, 8, 16, … words; from 8 words on it is a number of cache lines. The rows are kept in two runs, each in the order of the live columns. After a gate on a qubit the runs are the rows where it is 0 and the rows where it is 1. That qubit then needs no place in the rows, which are a word shorter for it: the run says what it is. It gets a place when a statement writes it or the rows are dealt out by another qubit.
- **A gate with pairing** is a merge. If the rows are not dealt out by the gate's qubit, they are first: the two runs are walked together in order and every row is written to the run of its value. Then the runs are walked together again, and rows that agree on everything else meet. Each of these steps is two passes, one that counts what every piece will write and one that writes, so that the pieces can be written at once by as many threads; nothing is looked up by its value and nothing is sorted.
- **Statements per row** are loops over consecutive pieces of the rows. One that computes new values for a live column leaves the rows it touched out of order: the rows of the second run only, if it ran under `if bit { … }` for the qubit that the rows are dealt out by. They are sorted when the order is next needed. A statement that changes only one qubit is cheaper: the rows are dealt out by it beforehand, the statement leaves the order of everything else alone, and one merge deals them out by the new values.
- **Sorting.** By default the rows of a run are dealt into buckets by the leading bits of their key, which a sample of the rows sizes, and each bucket is sorted in a cache: three passes that read and two that write, every one of them on all threads. Rows of three words, a column and an amplitude, are sorted as they are, some bits of the key at a time between their place and a buffer of the thread; wider rows through pairs of key and position. A bucket is sorted by another thread than the ones that dealt its rows, and rows in the cache of another core are slower to get than rows in memory unless both cores share that cache; so a run that is larger than one last-level cache is dealt past the cache, with streaming stores, the rows of a bucket held back until they end on a cache line. `SLQ_SORT=quick` is the sort that qblaze has instead, the quicksort of Rust's standard library with the smaller side of each split handed to another thread; it works in place but makes a pass per level of splitting. Timings are below.
- **Memory.** Rows live in two blocks straight from the system, the state and the block that the next rewrite of it fills, which then change places. A block begins and ends on a 2 MiB boundary and asks for huge pages, grows by being mapped anew (page tables move, rows do not), and is kept when the state shrinks.
- **Threads.** One per CPU that the process may use (`--threads`, `SLQ_THREADS`), in a pool of the runtime's own. A state of up to 64 KiB is handled by one thread. A larger loop is cut into one share per thread, one behind the other, and thread k works on share k of every loop: so a thread mostly meets the rows that it wrote in the pass before, in its own cache and, on a machine with several memory nodes, in memory near it. A share is cut into pieces (sixteen at least, none beyond 16 MiB, and of a core's share of its second-level cache for a statement per row); its thread takes them from the front, and a thread that is done with its own takes pieces off the back of the others. Between loops the threads keep looking for the next one for a fifth of a millisecond before they sleep. `SLQ_PIN=1` ties each thread to a CPU of its own, spread over the cores in the order of package, cache and core; not by default, as two programs that did so at once would sit on the same CPUs. `SLQ_PIN=2` leaves the choice to the system: a thread stays on the CPU that it is on when it takes its first piece, if no other thread of the pool has that core. Sums are taken over fixed blocks of 4,096 rows, or in a sort over ranges of keys that depend on the number of rows alone, and rows move by counts over them, so a seed gives the same run on any number of threads and whatever the caches of the machine make of the buckets. The tests check that with every loop forced onto the pool (`--parallel-rows`, `SLQ_PARALLEL_ROWS`), with every state sorted through buckets (`SLQ_BUCKET_ROWS`) and with a cache of 4 KiB to a thread (`SLQ_CHUNK`).

Beyond that, some work is not done at all:

- **A gate on a fresh qubit** (`H(0)`) makes every row two, but the second run is not written: it is the first again with that qubit 1, until a statement changes it. `x ·= c` under `if bit { … }` does not write it either: the product is owed to the second run, and whatever needs its rows next writes them with the product in it.
- **Factors.** The amplitudes of a run are to be read times a factor that is kept once per run. A phase on all rows, or under the qubit that the rows are dealt out by, a diagonal gate on that qubit and making the norm one again after a measurement change the factor and touch no row.
- **A gate whose result is measured at once** (`measure(H(bit))`) never lets the state grow: of what each pair or single row becomes, only the row of the outcome is kept. If the second run was never written and is owed nothing, no row is read: the outcome follows from the two factors. If the rows are dealt out by the gate's qubit and the second run is out of order, or still owed its product, the gate is applied inside the sort of that run. The pass that makes the products counts what goes into each bucket, the next deals them into the other block, and the last sorts each bucket in a cache and walks it against the rows of the first run with keys of the same range, which are in order already: two rows that meet get their new amplitudes there, each in its own run, and the probabilities are summed on the way. If every row met its partner, either run is the state after the measurement as it lies, and no pass follows. A state that has stopped growing under what is done to it is in that case round after round (phase estimation, once the register holds a whole orbit), and then the second run is sorted where it was dealt, so that an outcome of 1 only makes the two blocks change places. Otherwise one more pass writes the rows of the outcome. Where none of this applies the gate is two passes over both runs, one for the probabilities and one that writes.
- **`measure`** is three passes (the probabilities; what the outcome leaves; the rows that stay), and one pass and at most a copy for the qubit that the rows are dealt out by, whose two runs are the two outcomes.
- **What sets the pace.** Whether it pays to move fewer rows at the price of more work per row depends on whether the threads wait for memory, and that depends on the machine and on how many threads there are. So in a loop over a state well beyond the caches, one piece is done before the other threads may start, and timed; then the rest side by side, each piece timed. If a piece done side by side takes more than one and a half times what it takes alone (the median of six loops), memory sets the pace, and from then on rows that a pass writes one after the other go past the cache, collected 4 KiB at a time and written with streaming stores, and the products of a multiplication are made twice, to be counted and to be dealt, instead of being written out in between. `SLQ_STREAM=n` and `SLQ_SORT=fused` ask for the two outright, the former from states of n MiB on; `SLQ_STREAM=0` and `SLQ_SORT=bucket` rule them out, and the former also keeps the sort from dealing past the cache. The profile says what was measured and what was decided.
- **A qubit is its own mask**: `if bit { … }` needs no column for its rows unless it is nested in another quantum condition.

What qblaze does and slq2d does not do yet: qblaze collects the gates on a qubit and multiplies them into one before it touches the state, moves them past the gates they commute with, and applies a run of permutation gates to one cache-sized piece of the state after the other. Here every statement is applied when it is reached, and a pass over the rows per statement; a Silq statement is compiled code where qblaze applies a gate at a time, so there is less to fuse, but consecutive statements could share a pass and do not.

`bench/order.slq` is one run of the order finding of Shor's algorithm with a single control qubit, the kernel of Silq's own `test/shor_semiprime_kitaev.slq`: the residue ends up in a superposition of as many values as the order of the base, and each of the 2m+1 rounds is a fresh `H`, a multiplication and a phase under a quantum condition, and an `H` that is measured. Of these only the multiplication and the measured `H` touch rows, and they share their passes: per round one pass reads the first run, makes the products and counts them, one deals them into buckets, and one sorts the buckets and applies the gate; a round that leaves rows without partner has a fourth, which writes the outcome. `bench/order.py N A` builds it for a modulus and a base with `--yolo` (`--plain`: with the default flags, which keep bounds checks) and prints time, peak memory and profile for each number of threads; `--sort bucket,fused,quick`, `--stream default,0,64` and `--env NAME=a,b` do so for each way of sorting, of writing and for any other setting, and `--list` names moduli up to an order of four billion with the work each is.

On an AMD EPYC 7702 (64 cores in one socket, sixteen last-level caches of 16 MiB), for `N=24324623`, `A=39` (a state of up to 12.2 million rows, 51 rounds, most of them on 3 million rows that are 6 million in between), built without bounds checks (the `--yolo` of today) unless it says otherwise, the fastest of three runs unless it says otherwise:

| threads | 1 | 2 | 4 | 8 | 16 | 32 | 64 |
|---|---:|---:|---:|---:|---:|---:|---:|
| hash join (default flags, one run each) | 9.63 s | 5.33 s | 2.71 s | 1.63 s | 1.19 s | 1.07 s | 1.13 s |
| rows in order, any thread on any piece (one run each) | 5.39 s | 2.34 s | 1.39 s | 0.93 s | 0.77 s | 0.79 s | 0.76 s |
| every thread on its share | 4.22 s | 2.22 s | 1.17 s | 0.71 s | 0.48 s | 0.44 s | 0.53 s |
| … told to stream and to fuse (`SLQ_STREAM=64`, `SLQ_SORT=fused`) | 4.75 s | 2.53 s | 1.31 s | 0.71 s | 0.41 s | 0.33 s | 0.39 s |
| the sort's last pass shared by rows, left to itself | 4.25 s | 2.22 s | 1.18 s | 0.70 s | 0.39 s | 0.36 s | 0.39 s |
| … threads tied to cores (`SLQ_PIN=1`) | | | | | | 0.34 s | 0.34 s |

With any thread on any piece nothing got faster beyond sixteen threads: most of what a pass read lay in the caches of other cores, which is slower to get than rows in memory. Giving every thread its share of every loop took a third off the time from sixteen threads on, and a fifth more went when the last pass of the sort was shared by rows too (a quarter of the buckets of this modulus are empty, and so were the shares of a quarter of the threads). Left to itself, the runtime measured that a thread side by side with the others got as much as alone on 2 to 8 threads, 0.85 of it on 16, 0.76 on 32 and 0.39 on 64, and changed to streaming and fusing on 64 only; whether that is the best choice on 16 to 64 has not been measured since the sort changed. 64 threads are slower than 32 unless they are tied to their cores, and no faster then: memory sets the pace. The threads were at work 82 to 84% of the time of their loops on 32 and 64, with four pieces to a share; there are sixteen now, which has not been measured there. `SLQ_SORT=quick`, the sort of qblaze, took 1.88 s on 64 threads before any of this, 1.5 s of it sorting.

The table is from before the measured gate moved into the sort and the multiplication began to wait for it, which has not been timed on the EPYC. What that changes is the number of passes (three per round where there were six, and four where rows are left without partner) and the number of instructions: about a fifth fewer on the default instance of the benchmark, as callgrind counts them.

The two-CPU virtual machine this is written on says little about many cores: its two CPUs share one cache of 480 MiB, which holds the whole state. There the program took 4.0 s and 2.1 s on one and two threads before that change and takes 3.0 s and 1.7 s with it (the fastest of five, where equal runs differ by a tenth; 2.9 s and 1.6 s with the default flags, which is within that). Rows are read 37 and written 34 times the largest state, where it was 66 and 32, with 0.56 GiB held at the peak and the threads at work 98% of the time of their loops. It does not change to streaming and fusing, as no loop there is over twice what the cache holds and so none is timed. Told to make the products twice instead of keeping them (`SLQ_SORT=fused`), it took 3.5 s and 1.8 s.

## Behaviour copied from the simulator

- **Numbers keep their kind.** Silq has no conversion node where an integer or a rational is used as a real, and the simulator leaves the value as it is: `x:!ℝ` can hold `7/2` exactly, arithmetic on exact values stays exact, and `floor` of such a value is exact however large it is. A value becomes a float where the simulator converts: at `as`, `coerce` and `:`, in an array literal whose elements have different types, where a function returns, at the end of a branch whose variables continue with a wider type, and for a literal. The same places convert here, so `(1:!ℝ)/3` prints `0.3333333333333333` and `b := sqrt(2); b = 7/2` prints `7/2` in both. The same holds for `ℂ`: `0` in a vector of complex numbers prints as `0` until something makes it `0i`.
- **An aggregate is converted when its own type is not the one asked for.** The simulator's values carry the type they were made with, and a vector or array is converted, component by component, where that type differs from the type of the variable: when an array is opened to write a component (`b[0] -= 1/4` for `b:!ℝ[]` makes every component a float), and at the end of a block or of a round of a loop for a variable that was changed in it. So after the first round of `for i in 0..n { p[i] ·= c; }` over a `p:!ℂ^n` that was passed as rationals all of `p` is complex, the first product having been exact and the later ones not; the interpreter's own `gqsp` tests print numbers that depend on this. A value that already has the type is left alone, whatever its components were given since. slq2d keeps one flag per such variable, whether its value has the variable's type; a parameter counts as not having it, which is wrong only for an aggregate that has the type and holds an exact number that was assigned to a component.
- Floats print in the shortest form that reads back as the same number (`1e2`, `0.1`), rationals as `n/d`.
- `div` and `%` round toward negative infinity; fixed-width results wrap; a conversion to an integer rounds half up; a conversion to `𝔹` asks whether the number is not zero; a conversion to `ℕ` fails on a negative value.
- `&&` and `||` stop at a classical left operand that decides the result; after a quantum one both sides are evaluated.
- A classical `assert` in a branch of a quantum condition is performed whether or not any basis state takes the branch.
- A `forget` that names a value fails with `bad forget` if the value is another one, also in a program without gates.
- **A tuple is printed with brackets if its components have the same type**, and with parentheses otherwise. Types can differ in a length that is computed (`!𝔹^3` and `!𝔹^n`), and then it depends on what the simulator prints by. The result of a run is printed by the type that the program states for it, in which `n` is not `3`; what `print` is given, and a result whose type depends on a value of its function (a union type `⋃[n:!ℕ]. …` to the frontend), by the type of the value, in which a length is a number if it is written with variables and arithmetic. So `print((xs,ys))` prints `[[0,0,0],[1,1,1]]` for those two types when `n` is 3. A length that is a `let` or a conditional stays an expression there and is the same only as itself.
- **The exit status after `--run=exp`, `--run-on` and `--run-on-each` is 0** even if the expression does not parse, does not type or fails when it runs: the simulator's driver does not pass on what became of an expression, only whether the files could be read. After `--run file` the status is 1 for an error. (Status 3, for what slq2d refuses, is its own.)

## Where it differs

- A measurement draws from D's default random generator, not from the simulator's: `--seed=n` makes a run repeatable, but its outcomes are not the ones `silq --seed=n` gives. Two runs of a random program agree only in distribution.
- A failing assertion, a bad forget and a function that cannot be reversed are reported with the simulator's text: place, source line and underline. Other run-time errors (`index out of bounds`, `division by zero`, …) carry the same message and exit status but no place yet, and no error has the simulator's `called from here` trace.
- A value that is forgotten as one of another length fails with `bad forget`, where the simulator says `inconsistent array lengths for forget`; and where a reversed call is given a quantum value for a result that the function makes classical, the simulator first checks that the value is the same in every basis state (`cannot convert quantum value to classical value when reversing a function call`), while here the reversed function finds out, with `bad forget`.
- After a `return` under a quantum condition the simulator goes on with the basis states that did not return, even if there are none, and a classical `assert` further down still fails. In a function without gates, which slq2d runs once per basis state, it returns; in branch mode such a `return` is refused. The same holds for a run-time error in a classical operand under a quantum condition that no basis state takes.
- `x div y` with a float among the operands is the float `3.0` in the simulator although its type is an integer; here it is the integer `3`.
- An exponent of type `ℚ` or `ℝ` that holds an integer (a variable that was given one) makes an exact power in the simulator and a float here.
- Amplitudes are computed in a different order than in the simulator, so a printed probability could in principle differ in its last digit. None does in the tests or the survey below.

## Tests

```sh
make test
```

`tests/test_probes.py` runs small programs through both the simulator and slq2d and requires the printed text to be identical: integers beyond 64 bits, rationals, reals, complex numbers, modular integers and their conversions; functions as values, comprehensions, loops with a step and writes to components; Silq's own two `gqsp` tests, which print complex numbers to the last digit; functions run backwards, forgets of values, types with values of the caller in them, and what is printed for a function that cannot be reversed; gates, measurements and calls inside expressions; 46 programs whose superposition is deterministic; cases that must fault on both sides; and programs that branch mode cannot translate, each of which it once accepted and got wrong, which must be refused. It runs the Shor example thirty times and expects a factor each time, and the order-finding benchmark with a fixed seed on one, two and five threads, expecting a multiple of the inverse of the order each time and the same outcomes on each number of threads and with each way of sorting. A program in which one row of a superposition divides by zero has to end with that error on any number of threads. `tests/test_cli.py` gives both tools the same command lines and compares output, messages and exit status, also for expressions that do not parse, do not type or fail. `tests/test_cache.py` checks that a file or an import that was edited is built again while one that was not is not, and what a build removes from a cache that the test filled, down to which program of 205 stays. The tests skip if a tool is missing. `tests/differential.py` is the harness and can be loaded by other projects.

`tests/survey.py` runs a whole directory of `.slq` files through both tools, each file with the options its `// args:` line asks for (or only the files that are named after the directory, the records and the number of jobs). On Silq's own `test/` directory at the pinned commit (4,047 files, of which 2,754 run something):

| outcome | files |
|---|---:|
| same output and exit status | 1,503 |
| … of which a failing program with the same message but no place | 45 |
| different output or exit status | 3 |
| the generated D does not compile, or runs too long | 0 |
| random: both tools vary and overlap, or the simulator varies | 35 |
| refused by slq2d | 1,213 |

The three differences are `returnUnderQuantumControlNoDependency1.slq`, `zeroAmplitude3.slq` and `lowerLoopQReturn13.slq`: each expects an assertion to fail in code that follows a `return` under a quantum condition (see [Where it differs](#where-it-differs)). Where the tools disagree, both are run six more times, and a program whose outputs vary is counted as random; a random program whose first runs happen to agree counts as the same, so these two counts move by a few between runs. What slq2d refuses is counted as refused whatever the program would print.

The largest groups of refusals are quantum arrays, tuples and integers of a computed width in branch mode, as variables (136) and as results (140), the type `⊥` (98), union types with witnesses (64), functions that hold quantum variables in branch mode (48), and blocks with gates that are used as values (47).

## License

Not yet chosen; that is for the repository owner to decide. Silq itself is under the Boost Software License 1.0.
