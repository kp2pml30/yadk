# T3 notes: bk_stepOp done, bk_stepCtl in progress

Compile: `wip/T3/tools/c.sh bk/stepCtl` (errors only, in `wip/T3/tools/err.txt`; `-W` makes unused binder dummies fatal:
never declare dummies that are only named by `!!` in the proof). Integrated: `bk/stepOp.mm1` (0 axioms),
`bk/stepCtl.mm1` `bk_stepDead`, `bk_stepPad`. Open: `bk_stepExit`, `bk_stepBr`, `bk_stepEntry`, `bk_stepJmp`.

Reusable (stepOp, prefix `bkP3_`): phase intros `bkP3_phImmI/phBinI` from the generator `bkP3-phI` (copy for Exit/Br/Jmp:
congruences `(bkLc-cong 'bk_phExit 3..6)`, injection path `orr (orr (orr (orl ..)))` etc. into `bk_ph`'s disjunction);
`bkP3-next` / `bkP3-plus` generators (next slot / slot `N` later at phase `C1`); `bkP3_fin` (last phase of a straight
node); `bkP3_jzZ`, `bkP3_jrcxz` (JRCXZ +18; `bkK_jrcxz` is the +28 one used by `br`); `bkP3_arO`; the 3-octet slot
generator `bkP3-ar`; `bkP2-ex` (stepMem) to unpack a phase def; `bkP2-or` for or-paths (outermost first).

Pitfalls met:
- `put` puts the new equation on the LEFT: context `y8 =s _ /\ (x8 =s _ /\ G)`.
- A def's dummies must not occur in class arguments: instantiate a def's inner `E. x` via `!! put x8` and rewrite, not
  `iex x` with `x` occurring in a class argument (see `bkP3_insB`).
- Instantiating a statement-level `A. i` at a set var `j`: `get` (`sets.mm1`), not `opsUseNat`/`iald` (the bound `i`
  of the hypothesis counts as an occurrence for DV).
- Set-var arguments (not `{}` bound) cannot be bound by `iex`/`opsUse`; helper statements use `{f a ..}`.
- `bk_deadNo` / `bk_nopNoSys` instantiated with `!`: their dummies must match the goal's `E.` names and differ from the
  `bit` argument (see `DN` in `bk_stepDead`).

BLOCKER (Exit, Br): phase 0 loads the argument by `bk_eLd G (bk_xa L en x)`; `bkK_ld` needs the address `< 2^31`, via
`bkK_xaLt`, which needs `~ paLT bk_fs (bk_en L J M T)`. Nothing in `bk_src` bounds `en` at `exit` / `br` nodes (only op
nodes, table `set`, jumps; non-entry blocks may have more than 64 parameters, and bounding by reachability would need an
induction over reachable blocks). Proposed frozen-def fix (needs the coordinator): add `~ paLT bk_fs (bk_en L J M T)` to
the `exit` disjunct of `bk_endOk` and to the branch disjunct of `bk_grpOk`; X1's closed `bk_src` for `fe_xProg` must then
check it. Exit helpers already in `bk/stepCtl.mm1`: `bkP4_xEnd` (arg type from `bk_kind`), `bkP4_encW1`, `bkP4_argW1`.
For the source bit in phase 2 use `ir_lookCong` (`irData`) to move the look to the `bit` of `bk_next`, then
`bk_exitSrc` at that bit (no `bk_exits` congruence needed; `bkLc-cong 'bk_exits` fails on `yExit`).

Plans:
- Exit (phases `LD rdi`, `MOV rax 60`, `SYSCALL`): arg type `w1` from `bk_kind` -> `bk_endOk` (exclude op/eff/br by
  head tags as in `bkS_fopOk`), `bk_enc (ir_tWord ir_w1) X = X` (copy `bkK_encW` with `ir_w1`), phase 2 by hand:
  `bk_slotAt` + `bk_EAt` give the slot, `bk_exSys` excludes successors and writes, `bk_cfgInj` + `x_exitStep` give
  `rdi = bit`, then `bk_exitSrc`.
- Br: phases `LD rcx x`, `JRCXZ +28` (`bkK_jrcxz`), `MOV rcx then`, `JMP` (`bk_exJmp`), `MOV rcx else`, `JMP`; entering
  the target node via `bk_brThen` / `bk_brElse` + `bk_enterPh`; addresses from `bk_idxBr`.
- Entry: `bk_entryIns` (`mov rax, 0`, rip -> `bk_base = bk_addr 0`), `bk_entryNoSys`; `bk_ph mz r m -> bk_ph mz r2 m`:
  `mz = bk_idx j M T q` forces `q = 0`; rebuild each phase kind at `Q = mz` with the new bank (Jmp: other branches have
  `Q = 2i+1`, `2i+2`, nonzero).
- Jmp: argument copy loop (2 phases per argument, twice), then `JMP rcx` and `bk_enterJmp`.
