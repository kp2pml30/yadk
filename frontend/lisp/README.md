# The compiled Lisp

The language of `docs/spec/lisp`, compiled to machine code. A program goes through

1. `expand/`: source to core text, the `#` forms and calls. Not verified; its output is a text that a person can read. `push/` doesn't
   know `#let` yet, so for it the expander writes called lambdas instead (`--called-lambdas`)
2. `push/`: core text to the blocks of `dialect/`, verified against the meaning in `source/`
3. `lower/`: these blocks to YAIR, verified, and the verified collector and backend from there

`compiler/` puts 2 and 3 together: what the ELF or the WASM file does, the meaning of the core text allows. That is
`lm_amd64CollectedCorrect` in `collected.mm0` and `lm_wasmCollectedCorrect` in `wasmcollected.mm0`. A run may always give up or stop, and
one that goes on in silence forever is not excluded

`self/` is the compiler from core text on, 2 and 3 with the collector, as a program of this language, for Linux and WASM

Trusted without a proof: the expander, and that the compiler which runs is the verified one. `cmd/lispc.sh` normally runs the compiler that
compiled itself, and no theorem links the text of `self/` to the verified SX functions. Only tests compare the two

```sh
cmd/lispc.sh PROGRAM.scm PROGRAM.wasm && wasmtime PROGRAM.wasm
cmd/lispc.sh PROGRAM.scm PROGRAM --target amd64 && ./PROGRAM
```

What a program has in use at once may take almost 2 GiB on WASM and 64 GiB on amd64; with more it ends with status 2. On amd64 it takes
128 GiB of addresses at its start, so limit its memory with a cgroup (`systemd-run -p MemoryMax=`), not with `ulimit -v`.

Programs to start from are in `example/lisp/`. The head comment of `lispc.sh` says how to have the compiler that compiled itself do it.
Its steps, one by one and without the collector:

```sh
ya-lisp -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/list.scm frontend/lisp/library/io.scm PROGRAM.scm >PROGRAM.core
ya-elab -I elab -I . frontend/lisp/tests/core-elf.scm PROGRAM.core PROGRAM
```

`main` is an action:

```scheme
(define main
	(do
		(<- input read-all)
		(print "octets: " (length input))))
```

`tests/programs/` has larger ones. `check.sh` runs all tests but the fixpoint of the compiler (`tests/fixpoint.sh`). The proofs
have no gate any more, so nothing says that they still hold for the code as it is. `source/runs` proves of the short cases of `tests/cases.scm` that the evaluator of the
tests, `source/eval.scm`, does what the meaning says.

## The expander

| File | What |
|---|---|
| `read.scm` | octets to datums, each list and symbol with its file and line |
| `scope.scm` | names, scopes, and what a name means |
| `rules.scm` | `syntax-rules` |
| `forms.scm` | the forms of the prelude, each to core expressions directly |
| `program.scm` | files to the definitions of 1 program |
| `print.scm` | definitions to core text |

Each file on the command line is a scope inside of those before it. It sees their definitions and macros and may hide them. The
library is just the first files, and what the last file doesn't need of the others is left out.

A name that a macro puts in is an alias: a name, the number of scopes around the macro, and a number that tells the uses of macros
apart. It means what it is bound to itself, else what its name means in the scopes around the macro. In the output a variable keeps
its name, unless a primitive or a variable around it has it; then it is `x~1`, `x~2` and so on. Only a local variable of 1 file may have the name of a top definition of a later file, which it can't mean.

## Where the specification is open

What the expander does today:

- `if`, `cond` and `case` without an else, `when` and `unless` give `#f` when nothing is taken. As that is no action, a step of `do`
  that may give such a `#f`, or another constant, is an error. The expander looks through `begin`, `let`, `and`, `or` and the like, but
  not into procedures. The library has `when-do`. It is a macro, as a procedure would make the action also where the test fails
- `case` takes constants that `eqv?` can be true of, so a text or a list among them is an error
- `eqv?` is a procedure of the library, made of `eq?`, `integer?` and `=`. The core text also has a primitive `eqv?`, another name of its `eq?`,
  which no program gets: the expander writes the library's as `eqv?~1`
- A name in front of a form of a body or a file can't be defined behind it there: it would mean 2 things in 1 scope
- `()` needs no quote
- `letrec` binds lambdas only
- `letrec*`, and definitions in a body, follow the rule of the top level: in the order of the text, lambdas side by side see each
  other, and a use of a later name is an error
- Definitions in a body stand before its first expression
- 2 definitions of a name in 1 scope are an error
- A record is `(typed 'NAME (list FIELD ...))`, and its procedures test the name. So 2 files that define a record of the same name
  define the same type. The name of the type is not bound
- `do` makes `(typed 'bind (cons A F))` itself and doesn't need `bind` of the library
- A name that a macro defines out of its own template is not seen outside. For a macro to define `main`, it has to be given the name
- An error of the expander ends the program with `error: FILE:LINE: REASON`; the errors are not results
- A text with `"`, `\` or octets outside of ASCII is written as `(typed (#quote utf8) (#quote #u8(...)))`

## Differences to R7RS

Besides those of the specification:

- `+`, `-`, `*`, `=` and `<` take 2 arguments, `error` 1, and `apply` a procedure and 1 list. The expander takes other numbers of
  arguments; the program then ends with `error: wrong count`, without a place
- `map` and `for-each` take 1 list
- There is no `let-values`, `define-values` or `let-syntax`
- A value is not seen by its own procedures: in `(define f (let ((k 1)) (lambda (n) (f n))))` the inner `f` is used before its
  definition. `(define f (let ((k 1)) (letrec ((f (lambda (n) (f n)))) f)))` works

## Differences to the Lisp in C

A script of `ya-elab` runs on both; `bootstrap/lisp` differs in these:

- `>>` of a negative integer rounds towards 0 there: `(>> -7 1)` is -3, here -4
- `>>` of a small integer by a count of more than 1 word is wrong there; here it is 0 or -1
- `band`, `bior` and `bxor` of a negative integer are errors there
- `(<< 0 n)` with a negative `n` is 0 there, and an error here as every negative count is
- `expt` with a negative exponent gives a rational there

## What integers cost

An integer outside of 30 bits is an object of 8 octets and 8 more for each digit of 32 bits. Steps are those of the YAIR of the runtime,
from the block named to `return` or to giving up, for operands of `n` and `m` digits, 1 or more. Octets are those asked for on the way;
each object also has its header.

| | Steps | Octets | Proof |
|---|---|---|---|
| `+`, `-` | 96 max(n, m) + 116 | 8 (max(n, m) + 2) + 8 | `lz_plusPaid`, `lz_minusPaid`, from `strings` |
| `=`, for 2 numbers of n digits | 32 n + 26 | 0 | `lz_samePaid`, from `same-digits` |
| `<` | 32 n + 28 | 0 | `lz_belowPaid`, from `below` |
| `*` | 32 ((n + 1) m + 2 (n + m)) + 78 | 8 (n + m + 1) + 8 | `lz_timesPaid`, from `operate` |

They are in `lower/proof/{measured,matched,grid}.mm0`, and hold for any run, whatever is in the digits. So a sum has room for at most
1 digit more than its longer operand. Proved per block only, no theorem joins them to a whole program. Not in them:

- What comes before these blocks: finding the primitive, and for `+ - *` 16 octets for the digit of each small operand
- For `*`, the copies of negative operands: `magnitude` makes one with 1 digit more, which `n` and `m` then count
- `quotient` and `remainder`, which are only measured: 2n by n bits takes 0.35 s, 1.38 s and 5.62 s for 10 times 50,000, 100,000 and
  200,000 bits as ELF, so 4 times as long for twice the length. That a digit of the quotient needs few tries follows from its estimate, and isn't proved
- The collector's work

A remainder keeps the space of its dividend, however short it is.

## Missing

- `define-library` and `import`
- The expander can't compile itself yet: besides those 2 it needs `string->symbol` and `symbol->string`
- The reader of `push/` refuses names with dots or octets outside of ASCII, which the expander lets through
