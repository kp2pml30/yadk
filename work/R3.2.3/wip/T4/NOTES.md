# T4 notes: bk_stepBr, bk_stepEntry done (integrated); bk_stepJmp open

Compile: `wip/T4/tools/c.sh bk/stepCtl` (~10 s; errors only in `wip/T4/tools/err.txt`, full log
`logs/last.T4.bk_stepCtl.log`). Paren balance per statement: `python3 -I wip/T4/tools/bal.py wip/T4/bk/stepCtl.mm1`.
Overlay `wip/T4/bk` = stepK/stepMem/stepOp/stepCtl; integrate by copying stepCtl to `bk/` and `MC_CPU=11 ./mc.sh bk/main`.

Reusable (stepCtl, `bkP4_`):
- `bkP4_phLt` (slot in a phase < `bk_total`), `bkP4_addrW` (`bk_addr K` a word), `bkP4_jmp` (`JMP RCX` with
  `rcx = bk_addr K` and `bk_ph K r m` -> `bk_next`): use it for the last jump phase with `bk_enterJmp` + `bk_enterPh`.
- `bkP4-wrap th vars body` (nested `!! eximd` / `eximi`), `bkP4_z0*` (phase 0 for any bank), `bkP4_jz`.
- `bkP4_mkBr`/`bkP4_insBr` (3 `put`s for the `bk_ins` witnesses), `bkP4_nextBr`/`bkP4_plusBr` from `bkP3-next`/`bkP3-plus`.
- Explicit instantiation where a set var is free only in the conclusion: `(bkS_nApp (list '! th args...) hyps)`.

Pitfalls: no `foldr` in mm1 Lisp (write a recursive def); declared-but-unused bound vars are fatal under `-W`;
a theorem whose statement unfolds defs with dummies (e.g. `cz`) needs `fresh`.

Jmp plan (phases of `bk_phJmp`, n = `bk_len a`, size 4n+2):
- 0 `LD rcx, [xa en x]` -> rcx = `bk_enc (ir_tCode S) v` = `bk_cv L v` (first `wr_ite` true); next phase 1 is
  first family i=0 (n>0) or second family i=0 (n=0).
- 2i+1 `LD rax, [xa en (at a i)]`; 2i+2 `ST rax, [ca (en+i)]` (bkK_st; frame by `bkS_frameWr`, world by `bk_worldWr`,
  old copies by `bkS_fkeepLo`/`Hi`, new by `bk_wrRd`; `jarg` functional needed); then first family i+1 or second i=0.
- 2(n+i)+1 `LD rax, [ca (en+i)]`; 2(n+i)+2 `ST rax, [ca i]`; at i = n the phase is 4n+1 = JMP: `bkP4_jmp` with
  `bk_enterJmp` (needs `E. m0 frame` eliminated) and `bk_enterPh` at (j2, 0, 0, 0).
- Arg facts from `bkS_jQS` (local def `bkS_jQ`: list, `~ paLT fs (en + len S)`, per-arg types), `bkS_jArgF`.
