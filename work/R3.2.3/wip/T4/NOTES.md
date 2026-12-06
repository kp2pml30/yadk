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

Jmp status (integrated in bk/, bk/main compiles, `bk_stepJmp` still an axiom): `bk/stepJA.mm1` (arithmetic of the
phase numbers, all proved; stepCtl must import it FIRST, else "too many bound variables (max 55)" in congruence lemmas),
in stepCtl: `bkP4_mkJ` (phase from its parts; the phase `Q` must not mention the node's `a`: use `pAdd q u1` as the next
phase, prove `q + 1 = <family form>` from hyp 15 + stepJA), `bkP4_jA`/`bkP4_jB` (family disjuncts at a class index,
hidden in local defs `bkP4_fA`/`bkP4_fB` so `E. i` is not in a goal), `bkP4_insJ`, `bkP4_jc` (a `bk_jcode` slot),
`bkP4_argC`, `bkP4_jXa` (cell of argument `i` below 2^31), `bkP4_jArgX` (value read there is its `bk_jarg`),
phase lemma `bkP4_j0` (phase 0). Lisp: `bkP4-JN` (next phase), `bkP4-JM` (mkJ), `bkP4-JI` (insJ), `bkP4-JQ`, `bkP4-JFS`.
DV pitfall: mm0-rs treats a bound name occurring anywhere in the context/goal as a dependency: never `exeqd`/`aleqd`/
`opsUseNat` a name that occurs (even bound) in the context or goal; put such steps in small standalone lemmas
(`bkP4_jxC`, `bkP4_jtA`, `bkP4_jtB`) or hide the binder in a def. Remaining: phases 2i+1 (`bkK_ld` rax, `bkP4_jXa`,
`bkP4_jArgX`, next = family A `QB(i)`), 2i+2 (`bkK_st` to `ca (en+i)`, frame by `bkS_frameWr`, world `bk_worldWr`,
old copies `bkS_fkeepLo`, new `bk_wrRd` + `jarg` functional; next = A `i+1` or B `0`), 2(n+i)+1, 2(n+i)+2, 4n+1
(`bkP4_jmp` + `bk_enterJmp` + `bk_enterPh`), then `bk_stepJmp` (unpack with `bkP2-ex '(x a S g w9 s v)`, the
families' `E. i` with `bkK_al2ex`).

Next steps for Jmp, in order (each a standalone lemma unless noted; hyps of phase lemmas as in `bkP4_j0`, extras after 15):
1. `bkP4_j1` (q = 2i+1; extras: `word_below (bk_len a) i`, `bk_frame .. g m`, `A. t9 A. X9 (word_below i t9 -> ..)`,
   `x_reg r x_rcx = bk_cv L v`; declare `{x a S g w s v m0 i t9 X9}`): `bkK_ld` rax (low `(iani (bkM-nat 0) (bkM-lt 0 8))`),
   address `bkP4_jXa`, slot `bkP4-JI` path `(orl orr)` leaf `bkP4_jc` path `(orl orl orl)`; after the load
   `bkP4_jArgX` gives `bk_jarg i x2`, rcx kept by `bkK_movO`; next = `bkP4_jA` with I = i, disjunct `orr`
   (`q+1 = 2i+2` by `bkP4_jsA`, witness `(!! iex x2)`), size `bkP4_jqB`.
2. `bkP4_jargFun`: `bk_jarg L D S a g I X -> bk_jarg L D S a g I Y -> X = Y` (`bkS_nthFun`, `ir_lookFun`, cancel
   `k + I + 1 = len S`). Needed for the stores.
3. Binder clash (see DV pitfall): phJmp uses ONE dummy `.X` for both `E. X` and `A. t A. X`, so in a phase lemma both
   carry the same name. Before eliminating the `E. X` hyp, rename it with a standalone lemma
   `E. X P(X) -> E. X8 P(X8)` (`eex X` + `put X8` + `bkP4_k_bk_jarg_5`-style congruence in X), then
   `Lmpd .. (Lsyl (!! bkK_al2ex X8) (!! iald X8 ..))`. Transform the `A. t A. X` hyps only inside standalone lemmas
   whose LAST antecedent is that hyp, via `(!! alimd t (!! alimd X ..))` (pattern of `bkS_frameWr`).
4. `bkP4_jstA` (store of family A): from old `A. t A. X (t < i -> rd m (ca (en+t)) X)`, `a64_wr m (ca (en+i)) X0 m2`,
   `jarg i X0` get the same for `t < i+1` in m2 (`bkS_fkeepLo`, `bk_wrRd`, `bkP4_jargFun`, `bkS_TltSucc`); also the
   B-family start (`i+1 = n`: `A. t (t < n -> (t < 0 -> ..) /\ (~ t < 0 -> rd m2 (ca (en+t)) X))`).
   `bkP4_j2` (q = 2i+2): `bkK_st` (cell `ca (en+i)`: `bkP4_jcell` + `bkK_caLt` (`bk_ncells` >= fs: `wrW_ltAddR`),
   `bkP2_caNlt`), frame kept `bkS_frameWr`, world `bk_worldWr`, rcx kept (store keeps the bank); next: A at
   `ms i` (`bkP4_jsB`, `bkP4_jqA`) if `i+1 < n`, else B at 0 (`q+1 = 2(n+0)+1` via `bkP4_jsB` + `bkP4_jsN`, `bkP4_jqC`).
5. `bkP4_j3` (q = 2(n+i)+1, i < n): `bkK_ld` rax from `ca (en+i)` (value from the B-family A. hyp, `~ i < i`; the
   witness `X` needs existence of `jarg i _`: from `bkS_jQS` + `bkS_jArgF` as in `bkP4_jArgX`); next B `orr` disjunct
   (`bkP4_jsA`, `bkP4_jqD`).
6. `bkP4_jstB` + `bkP4_j4` (q = 2(n+i)+2): `bkK_st` to `ca i` (`bkP4_jcell` second part); next B at `ms i`
   (`bkP4_jsC`, `bkP4_jqC`); keep `t < i` cells (`bkS_fkeepLo`/`Hi`: `ca i` vs `ca t`), `~ t < i+1` cells (`ca (en+t)`, t > i).
7. `bkP4_j5` (q = 4n+1, i.e. B with i = n, `bkP4_jsE`): `bkP4-JI` path `(orr)`; `bkP4_jmp` with `bk_enterJmp`
   (`E. m0` hyp: rename/eliminate as in 3) and `bk_enterPh` at `(j2, 0, 0)` (`bk_idxBlock`).
8. `bk_stepJmp`: `bkP2-ex '(x a S g w9 s v)` (as `bk_stepExit`), split `(Q = mz /\ frame) \/ (rcx /\ (EA \/ EB))`;
   eliminate `E. i` of EA / EB with `bkK_al2ex` after renaming if needed; inside EA split `q = 2i+1 \/ (q = 2i+2 /\ E.X ..)`,
   inside EB `q = 2(n+i)+1` with `i = n` (j5) or `i < n` (j3) by `bkS_Ttri`, or the `2(n+i)+2` disjunct (j4).

Jmp plan (phases of `bk_phJmp`, n = `bk_len a`, size 4n+2):
- 0 `LD rcx, [xa en x]` -> rcx = `bk_enc (ir_tCode S) v` = `bk_cv L v` (first `wr_ite` true); next phase 1 is
  first family i=0 (n>0) or second family i=0 (n=0).
- 2i+1 `LD rax, [xa en (at a i)]`; 2i+2 `ST rax, [ca (en+i)]` (bkK_st; frame by `bkS_frameWr`, world by `bk_worldWr`,
  old copies by `bkS_fkeepLo`/`Hi`, new by `bk_wrRd`; `jarg` functional needed); then first family i+1 or second i=0.
- 2(n+i)+1 `LD rax, [ca (en+i)]`; 2(n+i)+2 `ST rax, [ca i]`; at i = n the phase is 4n+1 = JMP: `bkP4_jmp` with
  `bk_enterJmp` (needs `E. m0 frame` eliminated) and `bk_enterPh` at (j2, 0, 0, 0).
- Arg facts from `bkS_jQS` (local def `bkS_jQ`: list, `~ paLT fs (en + len S)`, per-arg types), `bkS_jArgF`.
