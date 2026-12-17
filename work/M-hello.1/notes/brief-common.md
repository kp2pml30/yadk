# Common brief for M-hello.1 proof agents

Repo root `/home/kp2pml30/work/personal/ya/yadk`; work dir `W = .local/work/M-hello.1/` (absolute:
`/home/kp2pml30/work/personal/ya/yadk/.local/work/M-hello.1`). The only trusted checker is MM0 (`mm0-c`); proofs are
MM1 compiled by `.local/tools/bin/mm0-rs`. Basis: `set.mm0` minus `ax_ac`. **No new axioms, no `sorry`.**

## Task

M-hello.1 joins R3.2.1 (lowering + simulation, `.local/work/R3.2.1/lower/`) with R3.3.1 (ELF writer,
`.local/work/R3.3.1/writer/`) into `cp_compile` and proves the headline theorems. Read `W/PROGRESS.md` and all of
`W/compose/*.mm1` except the generated `images.mm1` (skim it). Every definition and statement is final; unproved ones
are `axiom` stubs. Turn the stubs of **your module only** into `theorem`s (or `pub theorem` where your task says),
**without changing any statement or definition**. If a statement is false or unprovable as written, stop and report
precisely why; do not weaken it. You may use stubs of other modules (proved in parallel with the same statement);
never a stub of your own module.

## Rules

- Write only inside `W/dev<X>/` (your dev dir) and, to install, your module file in `W/compose/`. Never edit other
  files, other tasks' directories, anything under `$HOME` or bare `/tmp`, nothing under `.claude/`; no sudo, no
  system changes, no git commands that change anything. If something would need a permission prompt, skip it and say
  so in your reply. Scratch files go in `W/dev<X>/`.
- Start with `mkdir -p W/dev<X> && cp W/compose/*.mm1 W/dev<X>/`. Compile with
  `cd W && COMPOSE=dev<X> ./mc.sh <module>` (strict `-W`, private copy of the staged tree, a second or so; the full
  log of a failure is `W/build/last-fail.<module>.log`, `grep -v '^elab'` it). Refresh other modules from `compose/`
  whenever you like.
- When your module compiles with `-W` and contains no `axiom`: `cp W/dev<X>/<module>.mm1 W/compose/<module>.mm1.new
  && mv W/compose/<module>.mm1.new W/compose/<module>.mm1`, then check `cd W && ./mc.sh m1` still compiles.
- Helper lemma names use your prefix (given in your task), e.g. `cpC_atM`. Keep each statement name exactly.
- Keep doc comments to one line (`--| ...`), at most one per public statement; no comment noise.

## Library

- `W/build/catalog.txt`: every theorem statement in the import closure, `file: name :: binders: statement`. grep it.
  Sources are under `W/build/stage/` (the staged tree; read-only for you).
- Logic: `R0.2b/library/logic.mm1` (`Lsyl Lmpd iand anl anr anll anlr ... sylc mpbid mpbird mpbir eor eori orl orr
  exp imp ibid bitrd exeqd aleqd aneqd aneq1d aneq2d oreqd imeqd noteqd eex eximd iex`), class equality
  `Teqtr Teqcom Teqeq1 Teqeq2 mEqTrd mEqId mAbsCond mBeta mSetEq tagElt`, set/class bridges `opsUse opsUseNat
  quote_use2..8`, pairs `quote_pair quote_pairEq quote_pairInjC lwL_pairInjS quote_pairIsSet quote_setIsSet
  quote_natIsSet`. Good examples: `R3.2.1/lower/*.mm1`, `R3.3.1/hello/lemmas.mm1`, `R2.5.1/quote/*.mm1`,
  `R2.1.1/loader/span.mm1`.
- Idioms: `'(f a b)` applies `f`; `@` right-nests: `(f a @ g b)` = `(f a (g b))`; `(! thm args)` all arguments,
  `(!! thm x y)` only bound set variables; `(with-dummies (aux1 ...) '(...))` names leftover dummies (when a proof introduces
  bound variables). Deduction style `G -> goal` is the norm. Definitions unfold by conversion automatically.
- mm0-rs gotchas (from R3.2.1/R2.5.1): the DV check rejects eliminating a variable that occurs even bound in the
  context; wrap existential conclusions in `local def`s or keep goals folded; `foldZero`/`foldSucc` take bound
  variables only; `x_movPreserves`/`x_writePreserves` are closed-hypothesis only.

## Reply

Under 20 lines: proved statements, helper count, compile time, anything unprovable (with reason), anything you think
is wrong in the design.
