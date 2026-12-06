# T2 plan: bk_stepOp, then bk_stepCtl

State: bk/stepMem.mm1 done (0 axioms). bk/stepK.mm1 has the shared slot lemmas (`bkK_ld`, `bkK_st`, `bkK_movI`,
`bkK_jrcxz`, `bkK_jmpDead`, `bkK_shr`, `bkK_ldx`, `bkK_stx`, `bkK_movO`, `bkK_argW`, `bkK_argT`, `bkK_xaLt`, `bkK_caLt`,
`bkK_31w`, `bkK_al2ex*`). Compile: `MC_CPU=11 OVERLAY=wip/T2 TMO=900 ./mc.sh bk/stepOp`.

Patterns that work (copy from bk/stepMem.mm1):
- one lemma per phase with hypotheses ok cfg state mem p= k= R5 R6 shape here looks, then the phase facts;
- the main theorem unpacks the phase def with `bkP2-ex` (`bkK_al2ex` + `iald`, no ∃ in the context, otherwise
  mm0-rs reports DV violations) and splits the phase disjunction with `eord`;
- the next slot: `bkP2-NX` / `bkP2_next` (same node), `bkP2_fin` (last phase -> next node via `bk_idxNext`,
  `bk_enterPh`); `bkP2_fin` is hard-wired to q = 8, size = 9: make a general copy (q = C, pAdd C u1 = size).

## bk_stepImm (phases: Q0 `movI rax V`, Q1 `st rax (ca en)`)
- stepOp.mm1 must also import "stepK.mm1" (and stepMem.mm1 if the bkP2 helpers are reused).
- Q0: ins from `bk_ins` disjuncts 1-3 (const / addr / table, by `bk_immV`); `bkK_movI` needs `x_word V`:
  const: `bkS_fokS1`/`bkS_fokS64` -> `bkS_fk1`/`bk_fk2` -> `word_below word_mod1/mod64 l` (tails equal by
  `bkS_fhdEq`, as in flow's `sImmWord`); addr: `bk_cv L v` < 2^31 (find lemma near `bkS_fimmA`/`sImmPtr`);
  table: `bk_ta` = `bk_ca` of a cell < ncells -> `bkK_caLt` + `bkK_31w`.
  The phase after: `Q = u1 /\ rax = V` (movEffect anl).
- Q1: `bkK_st` with `bkK_caLt` (en < fs from `bkS_fokE`), `bkP2_caNlt`, then `bk_advImm` + general fin.
## bk_stepBin (Q0 ld rax x, Q1 ld rcx y, Q2 add/sub, Q3 st | eq: mov/jrcxz/mov/st)
- needs new stepK lemmas for `bk_eAdd x_rcx x_rax`, `bk_eSub x_rcx x_rax`, `bk_eSub x_rax x_rcx` (a64 arith
  semantics in a64/sem.mm1, see `bkK_stArith`, `bkK_shr` for the template), then `bk_advBin`.
## bk_stepCtl (6 axioms): not looked at yet.
