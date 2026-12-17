# Common brief for R3.3.1 proof agents

Repo root `/home/kp2pml30/work/personal/ya/yadk`. All paths below are relative to `.local/work/` unless absolute.
The only trusted checker is MM0 (`mm0-c`); proofs are MM1 compiled by `.local/tools/bin/mm0-rs`.
Basis: `set.mm0` minus `ax_ac` (ZF without choice). You prove theorems in MM1; **no new axioms, no `sorry`**.

## The task you are part of

R3.3.1 builds, in logic, a function from an amd64 instruction list plus data octets to the octets of a static ELF
(`R3.3.1/writer/`). The skeleton is complete: every definition and every theorem statement is final and compiles,
with unproved statements written as `axiom` stubs. Your job is to turn the stubs of **your module only** into
proved `theorem`s (or `pub theorem` where noted), **without changing any statement or definition**.
Module chain (each `.mm1` imports the previous): `divmod -> le -> list -> code -> image -> writer`.
Read `R3.3.1/PROGRESS.md` and all of `R3.3.1/writer/*.mm1` first (small files) to see the whole design.

If a statement of your module is false or unprovable as written, stop and report precisely why; do not weaken it.
You may use any stub axiom of *earlier* modules (they will be proved by other agents with the same statement).
Never use a stub of your own module to prove itself.

## Isolation (other agents work in parallel)

- Work in your own dev directory `R3.3.1/dev<X>/` (X given in your task), a sibling of `writer/` so that relative
  imports like `../../R2.1.1/...` resolve. Start with `cp R3.3.1/writer/*.mm1 R3.3.1/dev<X>/`.
- Edit only your module file there. Compile with
  `cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.3.1 && ../../tools/bin/mm0-rs compile -W dev<X>/<module>.mm1 dev<X>/out.mmb 2>&1 | grep -v '^elab'`
  (whole chain elaborates in well under a second; `-W` makes warnings errors and must pass).
- Other modules in `writer/` may switch from stubs to proofs while you work; statements stay identical, so refresh
  your copies of *other* modules from `writer/` whenever you like.
- When your module compiles with `-W` and contains no `axiom`, install it: `cp dev<X>/<module>.mm1 writer/<module>.mm1.new && mv writer/<module>.mm1.new writer/<module>.mm1`,
  then check `../../tools/bin/mm0-rs compile -W writer/writer.mm1 dev<X>/all.mmb` still passes (other stubs
  are fine; the `-W` failure "contains sorry" does not apply to axioms). Do not edit any other file in `writer/`.
- Never edit other tasks' directories; never run git commands that change anything.
- Name your internal helper lemmas with your module prefix (given in your task), e.g. `wrLe_hiStep`. Keep each
  public statement name exactly as in the stub. Mark the theorem `pub theorem` exactly when your task says so;
  all others are plain `theorem`.

## Library: where to find lemmas

- `R3.3.1/notes/catalog.txt`: every theorem statement (with file) in the import closure, one per line,
  `file: name :: binders: statement`. grep it. Proofs of the cited files are good style examples.
- Propositional/quantifier logic: `R0.2b/library/logic.mm1` (Lsyl, Lmpd, iand, anl/anr/anll..., sylc, mpbid,
  mpbird, eor/eori/eord, orl/orr/orld/orrd, exp/imp, ibid, bitrd, aleqd/exeqd, eex, eximd, ...).
- Classes / naturals: `pNat A` is "A is a natural"; arithmetic `pAdd pMul ms mz`, order `paLT`; numerals `Tb0 Tb1`,
  `u1 u2 u4 u8 u10 ... u10000000000000000` (hex powers of two, `R1.1.1/widths.mm1`, with `tuXXX: pNat uXXX`,
  `gd0/gd1` for `Tb0/Tb1` naturality). Ring lemmas `R0.2c/transport/ring.mm1` in closed form `Taddcom` and
  deduction form `Daddcom (G) ...`. Equality: `Teqtr Teqcom mEqTrd opsSym Taddeq1 Taddeq2 Taddeqd Tmuleq2d pAddEq
  pMulEq Tsuceq bNatCong word_ltCongL ordLtCongR`. Order: `R1.1.1/order/order.mm1`, `R1.1.1/arith/rem.mm1`
  (`word_ltI`, `word_compare`, `word_le` is a local def `E. k (finiteNat k /\ pAdd A k = B)`), `arith/laws.mm1`
  (`word_cancel`, `word_noUp`, `word_canonW`, `word_remUnique`, `word_remSmall`, `word_remTotal`).
  Class induction over naturals: `interpInd` / `interpIndD` (`R0.2c/logic/ind.mm1`).
  Set/class bridges: `opsUseNat` (get a set `x` with `finiteNat x /\ x = A` from `pNat A`), `opsUse`, `opsElim`,
  `indNatCv`, `bNatCv`, `mSetEq`, `mBeta`, `mAbsCond`, `pTheid` (with `pEqs ... (pAb x (x = A))`).
- Byte vectors: `R1.2.1/bytes/*.mm1` (`bytes_seq`, `bytes_at`, `bytes_cat`, `bytes_one`, `bytes_catSeq`,
  `bytes_catAt`, `bytes_catLeftAt`, `bytes_catRightAt`, `bytes_oneSeqC`), literal helpers `R1.2.1/literals/helpers.mm1`
  (`lit_hit` local def, `lit_hitOne lit_left lit_right lit_seqLen lit_readAt`), `relationAt`/`relationBit`
  (`R0.2b/library/invariant.mm1`) for membership in `relationClass`.
- R2.1.1 machine/loader: `R2.1.1/{sequence,address,shared}.mm1` (`x_len x_seq x_at x_atRead x_seqLength x_atCong
  x_addr x_byte x_rx x_atMapped x_mapped`), `R2.1.1/loader/loader.mm1` (`x_elf`, `x_elfRecognize`,
  `x_startMapped`), `R2.1.1/cpu/decode.mm1` (`x_decode`, `x_movPrefix`, `x_sysPrefix`, `x_digit`, `x_le64`,
  `x_decodeMov`, `x_decodeSys`, `x_literalMov`), `R2.1.1/fixture/{generate.py,helpers.mm1,run.mm1}` (a closed
  evaluation of the loader predicates on a concrete 122-octet image, generated by python; good template for numeric
  evaluation of header fields).

## MM1 proof idioms used in this code base

- `theorem name (A B: class) (h: $ hyp $): $ goal $ = '(proof term);` — `'(f a b)` applies theorem `f`;
  `@` is right-nested application: `(f a @ g b)` = `(f a (g b))`.
- `(! thm args...)` gives all arguments explicitly; `(!! thm x y)` gives only the bound set variables.
- `(with-dummies (aux1 ...) '(...))` (`ya-elab/core/mm1.scm`) refines and names leftover dummy set variables; use it when a
  proof introduces bound variables via `!!` or existential elimination.
- Deduction style is the norm: prove `G -> goal` with `Lsyl`, `sylc`, `iand`, `anwl`, etc.
- Definitions unfold by conversion automatically when the statement matches definitionally.
- Look at `R2.1.1/sequence.mm1`, `R2.1.1/cpu/decode.mm1`, `R2.1.1/cpu/immword.mm1`, `R1.2.1/bytes/closure.mm1`,
  `R1.1.1/arith/laws.mm1` for real examples before writing your own.

## Deliverable

Your module file installed in `writer/` with no `axiom`, compiling with `-W` in the full chain. Reply with: proved
statements, helper lemma count, any statement you could not prove (with reason), compile time of your module, and
anything you think is wrong in the design. Keep the reply under 25 lines.
