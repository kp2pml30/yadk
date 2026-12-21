# ya-lisp

This directory started as the [Owl Lisp](https://gitlab.com/owl-lisp/owl)
source tree, tests and bootstrap image at `7ec11329b87c44834f6099ef2ba00a7e7f597ec4`.
The [MIT notice](../../licenses/owl.txt) applies to the upstream code. It is our
language now: threads, mailboxes, the IO multiplexer, the REPL, the Lisp-to-C
backend, VM extensions, `include` and the libraries an elaborator does not need
are deleted, `#` is the only line comment, and the reader has raw strings.

`ya-lisp FILE ARG ...` loads FILE and calls its `main` with a `sys` value, the
program's only way to files, stdout, stderr and the process (`ya/sys.scm`);
`debug-print` writes to stderr. Effectful and compiler libraries cannot be
imported; other libraries load from the program's directory. User code can take
apart and build pairs, tuples, records and numbers; it can read procedures and
code but not build or change them, as `raw` and `listuple` are hidden from it
(`ol.scm`), the compiler refuses `mkt` of their types and `set` returns `#false`
on them. The runtime (`owl/runtime.scm`) runs the program under the VM, interns
symbols and ends the process on errors.

The binary is the C VM (`c/ovm.c`) and its 1 extension, the term store
(`c/store.c`, declared C functions of `c/ext.h`, reached through `(ya store)`), with an image embedded through `#embed`;
without `-DYA_IMAGE` the same source builds `bin/vm`, which loads the image
named by its first argument. Build with `nix build .#ya-lisp` from the
repository root: the seed `fasl/init.fasl` compiles `ol.scm` with
`--bootstrap`, which loads every library from the source next to it, and the
result is embedded. `bin/fixpoint.sh fasl/init.fasl fasl/ol.fasl` recompiles until an
image compiles itself byte for byte; the committed seed is that fixed point.
`make` does the same locally. Run `bootstrap/lisp/check.sh` from the repository root
for the reader, entry, fixed point, upstream and project tool tests.
`tests/run` runs `tests/*.scm` as toplevel code with `print` bound to
`debug-print` and the random number library `tests/lib/random.scm`.

## Profiling

`YA_PROF=FILE ya-lisp PROGRAM ...` (or `ya-elab`) writes a profile to FILE when
the process ends, its first `%p` the process id, `-` for stderr; `YA_PROF_TOP`
rows per table, 30 by default. Under `YA_PROF` only (else SIGUSR1 ends the
process), `kill -USR1 PID` writes it so far, of the VM that
samples next: the main one's with the `par-map` jobs that ended, or a running
job's alone while the main one waits on it. A timer samples every millisecond of each VM
thread's CPU time (`c/prof.c`): self is the definition whose code runs, total
the definitions running or waiting in a continuation, both in percent and
samples, by self and by total; collections, allocation, declared C functions
(`NAME (C)`) and `par-map` jobs are counted too. `# heap:` has the largest heap
and its live words by type at the peak after a full collection (a walk each time
that grows by an eighth); the term store's C memory is not in it. Lambdas and continuations count
as the definition they are in: while profiling, the code compiled for a
definition ends with its label, `name (library)` (`owl/load.scm`), so the
libraries load from their sources or from `profile/` of the library cache, never
preloaded. Code of the image's libraries is named by what they export, `#<code N
bytes shared by ...>` code several of them reach. Total follows a continuation to
the first closed value that takes 1 argument, so it may stop early, and tail
calls leave no frame. `--bootstrap` and `--preload` ignore `YA_PROF`. Off, the
cost is a thread-local load and a branch per call and return: 1.9% more
instructions for `(fib 32)`, little but calls and returns.
