# YADK

Foundation for proven software development: a verified compiler from WASM to native code, checked by MM0

[![license](https://img.shields.io/badge/license-GPL--3.0-blue.svg)](LICENSE)

## Background

Every proof is an MM0 theorem checked by the small trusted `mm0-c` checker; there is no own logic and no LEAN runtime to trust. Frontends compile into 1 IR, YAIR, whose programs carry proof slots; backends compile it into machine code. The specification is in [docs/spec/](docs/spec/index.yamd), written in [YAMD](https://git.kp2pml30.moe/ya/yamd)

## Install

Prerequisites: [Nix](https://nixos.org) with flakes enabled

```sh
nix develop
```

## Layout

| Path | Holds |
| --- | --- |
| `logic/` | ZF set theory, natural numbers, words, bytes, sequences, [algebra](logic/algebra/README.md), [rationals](logic/rat/README.md) and [relations](logic/relation/README.md) |
| `model/` | What programs mean: `wasm`, `yair`, `amd64`, `elf`, `linux`. `wasm/extended` and `yair/any` are variants with more instructions, which the compiler does not take. [`memory`](model/memory/README.md) has the memory models of concurrent runs, [`concurrent`](model/concurrent/README.md) linearizability and the progress guarantees of concurrent objects |
| `frontend/wasm/` | WASM → YAIR and its simulation proof |
| [`frontend/wasmcc/`](frontend/wasmcc/README.md) | WASM 1.0 with tail calls → an ELF, in M-YAIR and by the baseline compiler. Not proved, unlike `cmd/wasmcc.sh` |
| `frontend/sx/` | SX → YAIR with the dialect `sx` (`model/yair/sx.scm`), not proved yet |
| `backend/amd64/` | YAIR → an x86-64 Linux ELF and its proof |
| `backend/amd64-baseline/` | The bottom subset of YAIR → an x86-64 Linux ELF, the names of a program in registers, in SX, and its proof (`elab/corpus/check.sh --test amd64-baseline`) |
| `backend/amd64-bootstrap/` | What `amd64-baseline` takes from an older backend: the ELF header, instructions, and a part of the proof |
| `backend/object/` | YAIR with objects (`model/yair/object`) → its bottom subset, in SX, objects in an arena without a collector, and its proof (`elab/corpus/check.sh --test object-lower`). Its [README](backend/object/README.md) says what it refuses and what the proof leaves open |
| `backend/wasm/` | The bottom subset of YAIR → a WASM module for WASIp1, in SX, and its proof (`elab/corpus/check.sh --test wasm-backend`) |
| `link/` | Libs: a program in YAIR, its `.mm0` and its proofs in 1 file, an MMB with 2 more parts in its index, which `mm0-c` reads as it is. `cmd/lib.scm` packs and unpacks them, `cmd/lib-check.sh` checks one |
| `libs/yair/` | Libraries in [M-YAIR](frontend/myair/README.md), tested and not proved: `yart` (the [collector](libs/yair/yart/heap_v01/README.md) and [pages](libs/yair/yart/pages/README.md) for each platform, [copies](libs/yair/yart/copy/README.md), [files](libs/yair/yart/files/README.md)), [`bigint`](libs/yair/bigint/README.md), [`freelist`](libs/yair/freelist/README.md) (raw memory), [`hash`](libs/yair/hash/README.md) (SHA-2, SHA-3, Keccak, BLAKE3, FNV-1a), [`symbols`](libs/yair/symbols/README.md) |
| `e2e/` | Both composed: WASM → ELF |
| `bootstrap/lisp/` | `ya-lisp`, the Scheme that all tools run on |
| `bootstrap/sx/` | SX, the language of compilers written as MM0 definitions: its evaluator and libraries |
| `bootstrap/arena/` | The dialect `sx` → plain YAIR, trees in an arena without a collector, not proved yet |
| `bootstrap/sx-compiler/` | The WASM → ELF compiler in SX, and its proof against `e2e/`; `src/sx/` composes the SX → ELF compiler |
| `cmd/` | Certified commands (`wasmcc.sh`, `yaircc.sh`), `sxv.sh` (SX → ELF), the untrusted `sxcc.sh` and `cmd/driver/`, which `ya-prove sx` runs |
| `example/` | Compiled programs with their proofs: `sum`, `hello`, `octet`; and `link`, YAIR modules and their clients, proved apart and linked, also a library with its own import first (`elab/corpus/check.sh --test yair-link` and `yair-link-below`) |
| `elab/` | The elaborator, `ya-prove` and the regression gates |

A unit is 2 files side by side: `NAME.mm0` states, `NAME.scm` proves. Of `logic`, `model`, `frontend` and `backend`, `e2e`, `bootstrap/sx-compiler`, `cmd`, each imports only those before it (`frontend` and `backend` not each other), and `bootstrap/sx` only the first 2. There are 2 exceptions: `backend/amd64/layout/{refFrame,refMem}` import heap lemmas of `frontend/wasm/instr/{mem,memFacts}`, and `backend/{amd64-bootstrap,amd64-baseline,object}/proof`, about passes written in SX, import `bootstrap/sx` and of `bootstrap/sx-compiler` the exported `export/base` and the lemmas of `decode`. A file of SX code has no `.mm0` and also imports the language, `bootstrap/sx/lang`, and the types and helpers of `bootstrap/sx-compiler/src`: so far `model/yair/sx`, `model/yair/bottom/syntax`, `model/yair/object/syntax`, `frontend/sx`, `backend/amd64-bootstrap`, `backend/amd64-baseline`, `backend/object/lower` and `bootstrap/arena`

### Trusted files

The main theorem is `r34_e2e` in [e2e/r34.mm0](e2e/r34.mm0): for a valid module with typed arguments, a call budget and tables that have room, and an image that ends below 2^31, a run of the emitted ELF that exits writes nothing, and exits with 0 only when the WASM module returns and with 1 only when it traps. `sxc_e2e` in [cmd/e2e.mm0](cmd/e2e.mm0) says the same of the octets that the SX compiler returns. Believing one rests on

- **the joined `.mm0`** that `mm0-c` reads: the axioms, the theorem's statement and the definitions it reaches. The other theorems in it need no reading, nor does any `.scm`. The definitions that build the ELF need not be right: with a mistake there the theorem holds of other octets than intended, or its premises do
- **the axioms**: all are in [logic/zf/set.mm0](logic/zf/set.mm0), and the gates compare them with `elab/hello/primitives.allow`
- **the models**: `model/wasm` (validity and runs, not `model/wasm/wasm32`), `model/amd64` (the CPU and the loaded process), `model/elf` and `model/linux`, and the definitions of `logic/` that all use: numerals, `paLT`, pairs, bytes, sequences and words. A few word constants come from `model/yair/word.mm0`
- **definitions outside `model/`** that the statement uses: the run of the ELF `p4c_run` with its byte and `mmap` instructions (`backend/amd64/step/defs.mm0`, `backend/amd64/layout/{isa,sys,wr8}.mm0`, `bk_ten` in `backend/amd64/block/defs.mm0`), the WASM outcomes `fe_wRet` and `fe_wTrap` (`frontend/wasm/instr/sim.mm0`), the function `fe_fn` (`frontend/wasm/instr/defs.mm0`), the limits `fg_room` and `fg_stk` (`frontend/wasm/module/defs.mm0`) and `r34_depth` (`e2e/deep.mm0`). For `sxc_e2e` also the decoders `sxb_mod` and `sxb_nats` (`bootstrap/sx-compiler/bridge/wasm.mm0`), `sxb_bytes` (`bootstrap/sx-compiler/decode/bytes.mm0`) and `natv` (`bootstrap/sx/enc/natv.mm0`), and the types `sx_isc_Module` and `sx_isc_Seq` (`bootstrap/sx-compiler/export/fe/wasm.mm0`) and `sx_isNat` (`bootstrap/sx/enc/types.mm0`), the wrapper `sx_ok` of a result (`bootstrap/sx-compiler/export/yair.mm0`), with what these are built from in the same directories
- **`mm0-c`**, the checker, pinned by the flake

The elaborator, its tactics, the result cache and the MMB they write are not trusted. The theorem is about a module's term and octets, not files. For the certified commands these are trusted too: `cmd/driver/sx.sh` and `prem.sh`, which run `mm0-c`; `extract.scm`, which writes the file from the checked theorem, and `prem-check.scm` and `cmd/bkprem-check.scm`, which read the premises proved, with `trust.scm`, the roots it reads in `elab/roots`, the parser `elab/mm0` and the `ya-lisp` runtime; and `cmd/wasmcc.sh` and `cmd/yaircc.sh`, which check that the theorems of 1 compile are about the same input. That the term `term.in` is the module of the `.wasm` file is not proved: `cmd/wasmcc.sh` says to audit it

`abl_lowBackend` in [backend/amd64-baseline/proof/correct.mm0](backend/amd64-baseline/proof/correct.mm0) is about the backend that the SX compiler from text and the YAIR compiler use: for each program of the bottom subset that it accepts, every history of events of a run of its ELF is one of the program, in a layout where the word of each block is not 0 and below `C`, for every `C` from 0x80000000 up. Histories are finite, so an ELF that runs on forever in silence is allowed too, also where the program would go on to an event. `abl_everyStarts` in `backend.mm0` there says that each of its ELFs starts, and `abl_halts` in `correct.mm0` that one whose program comes to its end does so too, instead of running on in silence. It rests on its joined `.mm0`, the axioms and `mm0-c` as above, and on

- **the models**: `model/trace.mm0` (runs and `refines`), `model/yair/bottom` (the program, and `yb_lowBackend`), `model/linux/{elf,regs}.mm0` (the loaded process and the calls of Linux) and `model/amd64` (the CPU), with the definitions of `logic/` that they use. What is proved of an ELF on the machine of `model/linux/elf.mm0` holds on that of `regs.mm0` too, by `abl_oldTraces` (`backend/amd64-baseline/proof/old.mm0`)
- **the relation `abl_B`** of a program to its ELF (`backend/amd64-baseline/proof/rel.mm0`), with the decoders `sxd_prog` and `sxd_bytes` (`backend/amd64-bootstrap/proof/sx/dec.mm0`), which say what program and what octets SX data stands for. The backend itself, `bl_image`, need not be right. That it is the one of `backend/amd64-baseline/image.scm` is not proved: `elab/tests/sx-export.sh` compares them. It may refuse any program; `abj_exB` in `example.mm0` there says that it does not refuse all

`sxv_correct` in [bootstrap/sx-compiler/top/verified.mm0](bootstrap/sx-compiler/top/verified.mm0) is about the compiler from the text of an SX program: when `sx_isList abs_byte I` and `sxv_main I = sx_ok O`, every history of events of the ELF `O` is one that the program in the text `I` allows. Its comment says what that promises and what not. `cmd/sxv.sh` makes the theorem for 1 text, `sxv_elf`, without premises. Its size is limited by `mm0-c`, whose table for the names of terms has 65,536 places: the compiler's own text of 91,324 octets needs about 27,000, estimated from 2 smaller programs. [cmd/README.md](cmd/README.md) says how to run it for a large program. The theorem rests on its joined `.mm0`, the axioms, `mm0-c`, `model/linux` (the process of `regs.mm0`), `model/amd64`, `model/trace.mm0` and `sxd_bytes` as above, and on

- **what a text means**: the grammar of datums `sxt_text` ([frontend/sx/text/grammar.mm0](frontend/sx/text/grammar.mm0)); `ex_program` ([frontend/sx/text/export/program.mm0](frontend/sx/text/export/program.mm0)), the compiler's own pass from datums to a program, which is part of the definition, so that a mistake in it is one in what the text means; `srd_prog` ([frontend/sx/source/dec.mm0](frontend/sx/source/dec.mm0)), which says what program that SX data stands for; and the machine that runs it, `sxm_traces` ([frontend/sx/source/machine.mm0](frontend/sx/source/machine.mm0))
- **what a program may do**: `io_traces` in [model/linux/io.mm0](model/linux/io.mm0), for a program that computes a function of its stdin

The other passes need not be right, nor the models of YAIR: they are in the proof only

The [Wasm32 examples](model/wasm/wasm32/example/all.mm0) are separate from these compiler theorems. To interpret their statements, trust the example terms and the definitions they reach in `model/wasm/wasm32` ([decoded Wasm32](model/wasm/wasm32/CROSSWALK.md) and the [WASI Preview 1 subset](model/wasm/wasm32/WASI.md)), and their dependencies, including `model/trace.mm0` for histories and `model/yair/bottom/linux_amd64.mm0` for I/O events. The examples prove particular histories or refusals, not that a decoder or a host implements these models

## Usage

Build the pinned proof toolchain once (rebuild after changing the elaborator), then rerun only the second command after a proof edit:

```sh
nix build .#ya-prove -o .local/prove
.local/prove/bin/ya-prove example/sum/model.scm example/sum/model.mm0 --allow elab/hello/primitives.allow
```

`ya-prove` takes a proof program or a unit exporting `F` in one of the directories that `elab/roots` lists. The unit has the name of its path from the repository's root: `(example sum model)` is `example/sum/model.scm`. It joins the independent `.mm0` with its imports, checks the proof, written as MMB, with `mm0-c`, and optionally checks the primitives against `--allow`. Result-cache entries are written as the proofs are elaborated, before the checks; the output of every run is checked, so no verdict rests on an entry. A unit's entry is made again after an edit of its source, of what its imports show it (declarations, tactics, exported values, options and their order, but not proofs), of a helper library it uses, directly or not, or of what makes results: the elaborator, the code of the jobs (`elab/core/job.scm`) and what the `ya-elab` binary is built of. An edit of a proof leaves the entries of the units importing it, one of the command line, the cache or the linker (`elab/core/main.scm`, `cache.scm`, `thm-jobs.scm`, `elab/out/link.scm`) leaves all; `elab/core/cache.scm` says what a key covers. Set `YA_ELAB_CACHE` to override `${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab`

`YA_MMB` says how the MMB is made, in `ya-prove` and in the gates (`elab/proof-gate.sh`):

- `direct`, the default: ya-elab writes it from the proofs in memory
- `ours`: ya-elab writes MMU, which its own converter (`elab/mmu-mmb.scm`) reads
- `mm0-rs`: ya-elab writes MMU, which `mm0-rs compile` reads

All 3 give the same bytes but for the index, which holds names and is the same for `direct` and `ours`. The gates pin the MMB without its index and, for those 2, with it

`YA_PROF=FILE` profiles any `ya-lisp` or `ya-elab` run, `ya-prove` and the gates too, into FILE (`%p` the process id, `-` stderr): CPU time per Lisp definition, self and total, collections and declared C functions; `kill -USR1 PID` writes it so far; [bootstrap/lisp/README.md](bootstrap/lisp/README.md#profiling) says how. For example `YA_PROF=/tmp/p.%p.txt elab/corpus/check.sh --cold sum`

In the YADK checkout, both modes read the working copies of **tracked proof libraries**. Add new `.scm` files to the Git index before importing them; uncommitted edits to tracked files need no staging. Standalone `ya-prove` trees need not be Git repositories. For speed, the default reads model/data imports in place; the corpus regression gate instead snapshots the tracked data of those directories for reproducibility. An untracked model dependency is therefore not evidence the regression gate will pass

By default each gate checks the selected proof against **the `.mm0` currently in the tree**, including the primitive allowlist. For example, `elab/corpus/check.sh wasm-extended` does not detect an intentional weakening of the model if the proof still satisfies it

Run `elab/r111/check.sh --test`, `elab/hello/check.sh --test`, and `elab/corpus/check.sh --test --all` for the full regression gates. Without `--all` the last one leaves out the tasks that `elab/corpus/tasks.txt` marks `all`, such as `amd64-baseline`, `object-example` and `object-lower`. Only `--test` checks the verdict and MMB pins (`verdict.sha256` in `elab/r111` and `elab/hello`, `elab/corpus/TASK.sha256`), expected counts (`expect.txt` and `TASK.expect`), and `example/sum/audit.py`. It also runs the applicable reference-store, transpiler, MM1 statement, explicit/frozen proof, ELF byte/execution and negative controls, including cache tampering and per-task proof and model mutations

`elab/corpus/check.sh --stale` runs no proof: it lists the tasks that are old, whose inputs or pins aren't those of their last passing run, and those that are unknown, with no `elab/corpus/TASK.key`. `--test --update --cold` and `--test --key` write that file when the task passes. Tasks that ran with another gate or `ya-elab` are counted on a line of their own. The exit status is 1 if a task is old or unknown, with `--tools` also if one ran with other tools

### Proofs in steps

A theorem's proof is a quoted refine term, or a flat list of steps and the term for the conclusion:

```scheme
(theorem F twice ((a b c wff) (h1 #"a") (h2 #"a -> b") (h3 #"a -> b -> c")) #"c /\ b"
	(proof
		(h4 #"b" (ax_mp h2 h1))
		(h5 (ax_mp h3 h1))
		(h6 #"c" (by search :cert (h3 h1 h2 h1)))
		(ax_an h6 h4)))
```

`(NAME #"T" TERM)` checks `TERM` against `T`, and `(NAME TERM)` takes the statement the term proves; `NAME` is then a hypothesis of the items after it, and may not be the name of anything else. Every step that fails is reported by its name, and those after it are still checked. An error has the file and the line of the step, in a unit too

- No goal is left to a later step. `_` for a term argument is found by unification within its step; `_` or `?` for a proof fails the build and prints the goal. `(by TACTIC ARG ...)` closes a goal that is stated in full, and never turns it into another one
- A tactic that searches finds a certificate, which the source has after `:cert`, so that a build checks and does not search. A certificate that is missing or stale fails the build, which names the command that [writes it](#letting-fix-write); the build itself never changes a source
- `(tactic F NAME PROCEDURE)` names a tactic for its unit and the units importing it. `elab/core/steps.scm` says what a procedure takes and returns, `elab/tests/steps/logic.scm` has 3. An error in the procedure itself ends the build without the theorem's name

#### Letting `fix` write

`ya-prove fix PROOF.scm...` writes into programs and units what it can compute for their `(proof ...)` forms. It needs no model

```scheme
(proof
	(h4 _ (ax_mp h2 h1))
	(h5 #"b /\ a" (ax_an h4 _))
	(by search))
```

becomes

```scheme
(proof
	(h4 #"b" (ax_mp h2 h1))
	(h3 #"a" ?)
	(h5 #"b /\ a" (ax_an h4 h3))
	(by search :cert (h1)))
```

- The statement of `(NAME TERM)`, or of `(NAME _ TERM)` and `(NAME ? TERM)`, which a build refuses
- `:cert C` for a tactic that has none or a stale one; one that the tactic does not need is removed
- A step `(hN #"T" ?)` for a hole `_` or `?` inside a step's term, when the hole's goal is known. The build still fails until it is proved

Nothing else in the file changes, and no errors are written into it. Each edit is elaborated before the file is replaced, and is dropped when its text is not read back as the same statement or certificate, or when a step of the proof that was proved is so no more. A step with no statement counts as proved here, so a tactic that looks at the hypotheses can fail once the statement is written. What is left is printed as a build prints errors. A statement or certificate of more than 400 characters, or than `--limit N`, is not written: state a smaller step. Only a theorem written out as `(theorem F NAME ... (proof ...))` at the top of the program or library, with the `F` that it proves or exports, is edited. Where the file defines `F` again after the theorem, or declares the name twice, the theorem is left as it is, not one that a macro, a quasiquote or `generate` makes. A tactic procedure that ends the build with an error ends `fix` too, with nothing written

`--check` writes nothing and prints what it would write. The exit status is 0 when nothing is left, or with `--check` nothing to write either, 1 when something is, 2 for a wrong command line. Give a file after those it imports. A file with more than 1 hard link is refused, as the new file that takes its place would have none of the others

#### Simplifying both sides of a relation

Use `(by simplify ...)` to close an equality or biconditional by rewriting both sides to the same term. Each unit chooses which relations, congruences and rules its tactic uses. For example:

```scheme
(define-library (example)
	(import (owl toplevel) (core file)
		(only (core simplify) make-simplify)
		(prefix (only (logic zf logic) F) logic:))
	(export F)
	(begin
		(define F (unit "example"))
		(import-unit F logic:F)
		(define-values (check-simplify run-simplify)
			(make-simplify
				'((wb Lbiid bicom bitr) (weq eqid eqcomi eqtr))
				'((wb wn noteqi wb) (wb wa aneq wb wb) (wb weq eqeq weq weq))
				'(anidm oridm (rev notnot) (unfold wb wa))
				32))
		(generate F check-simplify)
		(tactic F simplify run-simplify)
		(theorem F simplify_example ((a wff)) #"~ (a /\ a) <-> ~ (a \/ a)"
			(proof (by simplify :cert ((left (1) anidm) (right (1) oridm)))))
		(theorem F simplify_unfold ((a b wff)) #"~((a /\ a) /\ b) <-> ~~(a -> ~b)"
			(proof (by simplify :cert ((left (1 1) anidm) (left (1) (unfold wb wa))))))))
```

Each relation entry names its head, reflexivity, symmetry and transitivity proofs. Each congruence entry names the output relation, term head, proof and one relation per argument. For example, `noteqi` lifts `wb` through `wn`, and `eqeq` lifts two `weq` proofs to a `wb` proof. The imported logic's `extra-args` option lets the tactic apply helpers such as `bitr` whose premises are written as implications. `(generate F check-simplify)` checks the configuration against the declarations in scope there even if no theorem calls the tactic; the check returns `'()` on success or an error string.

The rule list is ordinary Scheme data: export it and use `append` to extend it in another unit. Configured theorem rules are unconditional first-order rewrites inferred from the named statements. After orientation, the left side cannot be a bare variable and must determine every binder. Rules and congruences do not support bound or dependent binders or term constructors that take binders.

A configured entry `(unfold REL HEAD)` expands one application of `HEAD` under `REL`, substituting the actual arguments into the definition body. `REL` must be configured on the definition's return sort. The definition must be transparent in this unit, with no dummies and only first-order arguments and body. Its body must be an application (possibly nullary), not a bare parameter. For a projection such as `fst a b := a`, register a rewrite theorem instead. Unfolding is forward-only and cannot be passed as a tactic argument. Each step uses the relation's checked reflexivity proof by definitional equality; unfolding underneath another term still needs a configured congruence. The example uses `anidm` under two congruences before unfolding `wa` under one.

Tactic arguments can name global theorems, local hypotheses or earlier proof steps. A name uses its stated direction; `(rev NAME)` reverses it, in both the configuration and the tactic arguments. Local facts match literally, while global theorems match as patterns. Argument rules follow the configured rules in argument order. A local fact cannot shadow any configured proof name or `ax_mp`, which the logic library's `refine-extra-args` hook uses to apply curried proofs.

To discover a certificate, omit `:cert`. Search normalizes the left side, then the right, bottom-up and left-to-right, descending only through registered congruences. At each node it takes the first rule that changes the term and normalizes the replacement again. The two sides share a limit on the number of rewrites (`32` here), not on term or proof size. Avoid rules that expand terms. If successful search rewrites anything, `error[uncertified]` has the certificate, which `ya-prove fix` writes into the proof; no certificate is needed when there are no rewrites.

Each certificate entry names the side, the one-based argument path (`()` is the root), and the exact rule label (`NAME`, `(rev NAME)`, or `(unfold REL HEAD)`). Replay applies just those steps and checks that the resulting sides are equal, without searching or requiring the current rule priorities. A failed replay reports a stale certificate. The tactic builds an ordinary proof; `mm0-c` is unchanged. See [the simplify tests](elab/tests/simplify/) for more examples.

### Naming dummies

A refine term may need bound variables that the statement does not have. Name them in the source

- An argument of a lemma written in the term: give it there. `(!! LEMMA x ...)` takes the bound arguments first, `(! LEMMA x ...)` all term arguments, `_` for one to be found. A name that is no variable is a new dummy
- A dummy that no argument stands for, as when unification unfolds a definition, or a term that a procedure makes: `(with-dummies (aux1 aux2) TERM)`, from `(core mm1)`. It refines `TERM`, then every metavariable that the proof so far leaves, those of earlier refines and open `have`s too, becomes a dummy with one of these names, in the order they were made, which is the order in which the error for a wrong list shows them. The list is data as in a quasiquote, so a procedure can take the names as a parameter: `(with-dummies ,names TERM)`. For a term that a tactic gives: `(mm1-proof (mm1-with-dummies (aux1 aux2) TACTIC))`

```scheme
(theorem F unfolded ((a wff) (h #"impz a") (k #"allp")) #"a"
	(with-dummies (aux1) '(ax_mp h k)))
```

`with-dummies` is a tactic, so it does not work in the steps of a `(proof ...)`: write `(!! ...)` or `(! ...)` there

It is an error when the number of names is not the number of metavariables left, when a sort has no dummies, or when a name is a variable already. The message says which arguments are left: one that could have a real value is a forgotten argument, not a dummy. Write `(with-dummies () TERM)` to see them. A dummy that the source never mentions can still show up as `auxN`, also under `(with-dummies () TERM)`: when a goal and the statement that proves it are equal only after unfolding a definition with a dummy of its own, and no argument mentions that dummy, the elaborator names it. The definition fixes it, so no argument was forgotten

### Specification

Render the specification to HTML, 1 page per document:

```sh
nix build
xdg-open result/index.html
```

## Contributing

See [docs/contributing/](docs/contributing/README.md)

## License

GPL-3.0 © 2026 kp2pml30, with the [runtime exception](licenses/runtime-exception.md): programs that you compile with YADK may have any
license, also with its runtime in them
