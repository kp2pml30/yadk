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

## Usage

Build the pinned proof toolchain once (rebuild after changing the elaborator), then rerun only the second command after a proof edit:

```sh
nix build .#ya-prove -o .local/prove
.local/prove/bin/ya-prove work/R1.1.1/model.scm work/R1.1.1/model.mm0 --allow ya-elab/hello/primitives.allow
```

`ya-prove` takes a proof program or a `work/` unit exporting `F`. It joins the independent `.mm0` with its imports, checks the proof, written as MMB, with `mm0-c`, and optionally checks the primitives against `--allow`. Result-cache entries are written as the proofs are elaborated, before the checks; the output of every run is checked, so no verdict rests on an entry. A unit's entry is made again after an edit of its source, of what its imports show it (declarations, tactics, exported values, options and their order, but not proofs), of a helper library it uses, directly or not, or of what makes results: the elaborator, the code of the jobs (`ya-elab/core/job.scm`) and what the `ya-elab` binary is built of. An edit of a proof leaves the entries of the units importing it, one of the command line, the cache or the linker (`ya-elab/core/main.scm`, `cache.scm`, `ya-elab/out/link.scm`) leaves all; `ya-elab/core/cache.scm` says what a key covers. Set `YA_ELAB_CACHE` to override `${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab`

`YA_MMB` says how the MMB is made, in `ya-prove` and in the gates (`ya-elab/proof-gate.sh`):

- `direct`, the default: ya-elab writes it from the proofs in memory
- `ours`: ya-elab writes MMU, which its own converter (`ya-elab/mmu-mmb.scm`) reads
- `mm0-rs`: ya-elab writes MMU, which `mm0-rs compile` reads

All 3 give the same bytes but for the index, which holds names and is the same for `direct` and `ours`. The gates pin the MMB without its index and, for those 2, with it

In the YADK checkout, both modes read the working copies of **tracked proof libraries**. Add new `.scm` files to the Git index before importing them; uncommitted edits to tracked files need no staging. Standalone `ya-prove` trees need not be Git repositories. For speed, the default reads model/data imports in place; the corpus regression gate instead snapshots tracked `work/` data for reproducibility. An untracked model dependency is therefore not evidence the regression gate will pass

By default each gate checks the selected proof against **the `.mm0` currently in the tree**, including the primitive allowlist. For example, `ya-elab/corpus/check.sh R2.2-zf.1b` does not detect an intentional weakening of the model if the proof still satisfies it

Run `ya-elab/r111/check.sh --test`, `ya-elab/hello/check.sh --test`, and `ya-elab/corpus/check.sh --test` for the full regression gates. Only `--test` checks the verdict and MMB pins (`r111/verdict.sha256`, hello pins, `corpus/TASK.sha256`), expected counts (`expect.txt` and `TASK.expect`), and R1.1.1's `audit.py`. It also runs the applicable reference-store, transpiler, MM1 statement, explicit/frozen proof, ELF byte/execution and negative controls, including cache tampering and per-task proof and model mutations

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

`(NAME #"T" TERM)` checks `TERM` against `T`, and `(NAME TERM)` takes the statement the term proves; `NAME` is then a hypothesis of the items after it, and may not be the name of anything else. Every step that fails is reported by its name, and those after it are still checked. An error has the step's line when the theorem is in the proof program itself; for one in a unit it has the unit's name and line 0

- No goal is left to a later step. `_` for a term argument is found by unification within its step; `_` or `?` for a proof fails the build and prints the goal. `(by TACTIC ARG ...)` closes a goal that is stated in full, and never turns it into another one
- A tactic that searches finds a certificate, which the source has after `:cert`, so that a build checks and does not search. A certificate that is missing or stale fails the build with a message to run `ya-elab fix`, which is not there yet. Until then: when it is missing, the error ends with `:cert C`, to be copied to the end of the `(by ...)`; one longer than 400 characters is printed only with `ya-prove ... --errors sexp`, as the error's `cert`. When it is stale, take `:cert C` out and build again for the new one
- `(tactic F NAME PROCEDURE)` names a tactic for its unit and the units importing it. `ya-elab/core/steps.scm` says what a procedure takes and returns, `ya-elab/tests/steps/logic.scm` has 3. An error in the procedure itself ends the build without the theorem's name

### Specification

Render the specification to HTML, 1 page per document:

```sh
nix build
xdg-open result/index.html
```

## Contributing

See [docs/contributing/](docs/contributing/README.md)

## License

GPL-3.0 © 2026 kp2pml30
