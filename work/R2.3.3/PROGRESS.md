# R2.3.3 Progress

Brief: `.local/roadmap/tasks/R2.3.3.md`. Started as a copy of the R2.3.2b sources (`yair lib stage controls`, scripts);
baseline `check.sh` printed `OK` before any change (`logs/baseline.log`).
Source: the committed `.scm` files, transpiled once from the `.mm1` at `2e9842bb916d` (the `.mm1` are deleted); `lib/`,
`stage/` and `yair/base` copies are those of the base, R1.1.1 and R2.3.2 (`canon.txt`); the other `stage/R1.1.1` files
import this task's yair and are its own. Gate: `ya-elab/corpus/check.sh --test R2.3.3`, with the spec controls of the old
`controls.py` in `ya-elab/corpus/R2.3.3.controls`.

## R2.3.2b (the core this task extends)

2026-12-17: the directory of R2.3.2b is deleted, all it proved is proved by committed units. Its headline is
`../R3.1.1/stage/R2.3.2b/yair/verified` (with `sumDen`, `sumTransfer`, `irReject`, `irNegative`, `irTables`); `irDefs`,
`irData`, `irWalk`, `irSem`, `irTsem`, `irTyping`, `irCat`, `sumProg` and `sumValid` are in
`../R3.2.2/stage/R2.3.2b/yair`, the rest in `yair/` here. Gate: `ya-elab/corpus/check.sh --test R3.1.1`.

Design notes that the comments of the `.mm0` files do not give:

- The argument list starts with the world and arguments are pushed in order onto it, so a jump builds `x1 .. xn st` from
  arguments listed last first, and the world is the last cell of an entry
- `yBad` counts *no outcome* as UB, so `yChecksL` also asks for an outcome, and `yLink`/`state_link` for `b1 b2`: a run of
  a module is a run of the union
- `sum_den` (the term runs as the shallow program) needs its `yHas` guard: it is false for a configuration that is no pair
  (`den_cex` in `sumDen`)
- Modules: `irData`/`irWalk` pairs, setness, walks, lookups, typed lists; `irSem`/`irTsem` value and type machine;
  `irTyping` jump typing; `sumProg` the `sum` term, its ill-typed variants and the table programs; `sumDefs`/`sumLaws`
  split out of `sum`

## Design (frozen interface)

New catalog entries in `yair/irDefs.mm1`, appended as the **last** disjuncts of `ir_opTy`, `ir_opG`, `ir_opR` (so the
generic case-split tables in `irCat.mm1` only grow by two rows, `n` 11 -> 13 for opTy, 9 -> 11 for opG/opR):

- `def ir_fLtu64: class = $ ir_pair ir_n11 cz $;` args `a b` (list `ir_l3 b a w`), result `(bv 1)`
  - opTy: `q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1`
  - opG (total): `E. b E. a E. w (f = ir_fLtu64 /\ q = ir_l3 b a w /\ (wW V c64 a /\ wW V c64 b))`
  - opR: `E. b E. a E. w (f = ir_fLtu64 /\ q = ir_l3 b a w /\ (wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x))`
- `def ir_fTrunc8: class = $ ir_pair ir_n12 cz $;` arg `a` (list `ir_l2 a w`), result `(bv 8)`, low octet
  - opTy: `q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w8`
  - opG (total): `E. a E. w (f = ir_fTrunc8 /\ q = ir_l2 a w /\ wW V c64 a)`
  - opR: `E. a E. w (f = ir_fTrunc8 /\ q = ir_l2 a w /\ E. k (wNum V c64 cz k /\ wByte V c64 a k x))` (octet 0)

Public lemmas planned (names frozen):
- `irCat`: `ir_tyLtu64`, `ir_tyTrunc8`, `ir_semLtu64`, `ir_semTrunc8`, `ir_gateLtu64`, `ir_gateTrunc8` (same shape as the
  existing `ir_tyEq64` / `ir_semEq64` / `ir_gateEq64` etc.)
- `irCmp` (generic `V`, laws as hypotheses): `ir_ltuWord`, `ir_ltuTotal`, `ir_ltuOne`, `ir_truncWord`
- `wordCmp` (R1.1.1 `word_V`): `word_ltuVal`, `word_ltuW`, `word_ltuTotal`, `word_truncVal`, `word_truncW`, `word_truncTotal`
- example `cmpProg` / `cmpEval`: a closed block using `trunc8` and `ltu64`, `cmp_valid` and its evaluation in `word_V`

Example (frozen): `cmpProg.mm1` `cmp_lit = Tb1 u80` (257), `cmp_body` = `x = 257; t = trunc8 x; y = zext8 t;
c = ltu64 y x; exit c`, `cmp_prog a = {b | b = ir_block a cz cmp_body}`; theorems `cmp_valid`, `word_cmpExit`
(every typed entry: outcome is exactly exit with 1-bit 1), `word_cmpSafe`, `word_cmpNonvac`.

## Status

- [x] irDefs catalog extension
- [x] irCat proofs adapted (catS11/12, table rows, `nSem`), `irTsem` `ir_tsOpTyC` got 2 more cases
- [x] whole old build green again (`logs/step2.log`, all 10 old controls rejected, `OK`)
- [x] new `pub` lemmas in irCat: `ir_tyLtu64/Trunc8`, `ir_semLtu64/Trunc8`, `ir_gateLtu64/Trunc8`
- [x] `irCmp.mm1` generic value lemmas (lead): `ir_ltuWord`, `ir_ltuTotal`, `ir_ltuOne`, `ir_ltuZero`, `ir_truncWord`
  (result var `x` bound, like `eqRelNe`, since law instantiation needs bound vars); imported by `verified.mm1`
- [x] `controls.py`: 8 new controls (3 def mutations of `ir_opR`/`ir_opTy`, sem/gate/ltuOne) all rejected (`logs/step3.log`)
- [x] `wordCmp.mm1` word-model lemmas (sub-agent A done): `word_ltuVal/W/Total`, `word_truncVal/W/Total`,
  `word_trunc257`; imported by `verified.mm1`, 3 controls added, `logs/step4.log` OK
- [x] `cmpProg/cmpValid/cmpDen/cmpEval.mm1` example (sub-agent B done)
- [x] integrated into `verified.mm1`; 25 controls rejected; `replay.log` OK; `iface.diff` = OLD vs NEW joined spec
- [x] report drafted `.local/roadmap/reports/R2.3.3.md` (REVIEW_PLACEHOLDER to fill)
- [x] independent review: no weakening, basis exact (in report)

**Complete.**
