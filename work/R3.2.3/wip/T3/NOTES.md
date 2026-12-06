# T3 notes: bk_stepOp done; bk_stepCtl: Dead, Pad, Exit done; Br, Entry, Jmp open

Compile: `wip/T3/tools/c.sh bk/stepCtl` (errors only, in `wip/T3/tools/err.txt`; `-W` makes unused binder dummies fatal:
never declare dummies that are only named by `!!` in the proof). Overlay `wip/T3/bk` holds only stepK/stepMem/stepOp/stepCtl
(defs/table/flow come from `bk/`). `bk/defs.mm1` was strengthened (en bound at `exit` / `br`, see PROGRESS 2026-12-06).

Reusable:
- stepOp (`bkP3_`): `bkP3-phI` (phase intro generator; congruences via `(bkLc-cong 'bk_phX 3..6)`; injection into
  `bk_ph`'s `((Imm \/ Bin) \/ (Mem \/ (Exit \/ (Jmp \/ Br))))`, e.g. Br is `orr (orr (orr (orr p)))`), `bkP3-next`,
  `bkP3-plus`, `bkP3_fin`, `bkP3_jrcxz` (+18), `bkP3-ar`, `bkP2-ex` (stepMem) to unpack a phase, `bkP2-or` paths.
- stepCtl (`bkP4_`): `bkP4_nextE` (bk_next when an exit is possible), `bkP4_insX` pattern (`put x8` + congruence to build
  `bk_ins` when the slot mentions the node's argument), `bkP4_xEnd` (exit arg type + en bound from `bk_kind`),
  `bkP4_argW1`, `bkP4_nopAt` (`get` to instantiate a statement-level `A. i`), `bkP4_insP`, `bkP4_emitP`.

Pitfalls:
- `put` puts the new equation on the LEFT: `y8 =s _ /\ (x8 =s _ /\ G)`.
- A def's dummies must not occur in class arguments: build `bk_ins` disjuncts mentioning the argument via `put x8`.
- Instantiating a statement-level `A. i` at a set var: `get`, not `opsUseNat`/`iald` (bound `i` counts for DV).
- `!` instantiations of `bk_deadNo` / `bk_nopNoSys` / `bk_exSys`: the dummies must match the goal's `E.` names and differ
  from the class args (`bit`, `N S m2`).
- Moving a set var through a source fact: `ir_lookCong` (`bkLc-cong 'bk_exits` fails on `yExit`).

Plans:
- Br (6 phases): 0 `LD rcx, [xa en x]` (en bound: `bk_kind` middle disjunct gives `T = mz` and the br node; the bound is in
  `bk_grpOk`'s branch disjunct, get it like `bkL_grpBr` / `bkL_blkGrp` in table.mm1, add a sibling lemma `bkP4_brFs`), arg
  type `w1` -> `bkP4_argW1`; 1 `JRCXZ +28` = `bkK_jrcxz` (rcx = c, `c = c1` -> phase 2 (`c = c1`), `c = cz` (rcx 0) ->
  phase 4 = k+3, with k+3 < total from `bkP3_plusB`-style `bk_idxPlus`/`bk_idxLt`; bits are 0/1 by `ir_val` w1); 2 `MOV
  rcx, then-addr` (`bkK_movI`, address word via `bkK_ripLt`), 3 `JMP rcx` (`bk_exJmp`: rip = rcx = `bk_addr (bk_idx j M
  1 0)`) then `bk_brThen` + `bk_enterPh` + `bkK_posSlot`; 4/5 the same with `bk_brElse` and `bk_idx j (ms M) 0 0`;
  positions from `bk_idxBr`. Need `bkP4_mkBr`, `bkP4_phBrI`, `bkP4_nextBr`, `bkP4_insBr` (put x8 for phase 0).
- Entry: `bk_entryIns` (`mov rax, 0`, rip -> `bk_base = bk_addr 0`), `bk_entryNoSys`; `bk_ph mz r m -> bk_ph mz r2 m`:
  `mz = bk_idx j M T q` forces `q = 0` (sum of naturals is 0); rebuild each phase kind at `Q = mz` with the new bank from
  the unpacked witnesses (Jmp: the non-first branches have `Q = 2i+1`, `2i+2`, nonzero; the first gives `bk_frame m`).
- Jmp: phase 0 `LD rcx` (en bound from `bk_endOk` jump disjunct), then 2 phases per argument (load, store to `en + t`),
  then 2 per argument (load `en + t`, store `t`), then `JMP rcx` and `bk_enterJmp`; the loop index `i` makes this an
  induction-free but index-generic proof (phases `2i+1`, `2i+2`, `2(len+i)+1`, `2(len+i)+2`).
