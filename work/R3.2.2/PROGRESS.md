# R3.2.2 Progress

Brief: `.local/roadmap/tasks/R3.2.2.md` (common rules `M-hello-common.md` 1-8). amd64 backend for the general core
(R2.3.2b `ir_*`): blocks with word params, direct jumps with args, branches, `add`/`sub`/`eq` at 64 bits, `exit`.

## Staging

`stage/` is one tree: R2.3.2b yair (core), R1.1.1 (`word_V`), R2.1.1 (amd64/ELF), R3.3.1 (writer), R1.2.1,
R2.4.1, R0.2c, one R0.2b. R1.1.1's yair is R2.3.2b's (`word.mm1`, `sum` -> `sumDefs`); R1.1.1/model is reduced to its
imports (its 3 theorems are about R1.1.1's own sum; R2.3.2b proves `word_lawLtZero` itself). It is the output of the
former `stage.py` (deleted); `canon.txt` lists its copies of other tasks' files.

Source: the committed `.scm` files, transpiled once from the `.mm1` at `eb542aff0297`; `stage/` copies are those of
the base, R1.1.1, R1.2.1, R2.3.2, R2.3.3 and R2.4.1 (`canon.txt`), its other files are this task's own. `sum/elf` and
`sum/image` are no longer generated (`sum/gen/`, `genelf.py` and the reference emitter `emit.py` deleted); `sum/image`'s
congruence table is one ordered list, `sxic-cong` reading the entries before its definition's. The `.mm1` of `bk/` and
`a64/` stay, their bytes before the switch (importing work/'s originals, as staging read them), while
R3.1.3's `stagebe.py` stages them; `extract.py` while R3.2.3's
`check.sh` runs it. Gate: `ya-elab/corpus/check.sh --test R3.2.2`, with the old `controls.json` and `alter.py`
endpoints as spec controls and `sx_elf` run (exit 1) in `ya-elab/corpus/R3.2.2.controls`.

## Design (frozen)

- **Input**: a block list `L` (`zOp` chain). Program `bk_prog L`. Block `j` = `ir_block v S B`; body = chain of `ir_op`
  ending in `ir_exit x`, `ir_jmp x A` (direct: `x` names an `addr` result of the block), or `ir_br x (ir_jmp ..) (ir_jmp ..)`.
  Ops: `const1/64`, `eq64`, `add64`, `sub64`, `addr`. Word params only, jumps <= 4 args, `K + n (+ args) <= 11` slots.
  Distinct code values, block 0 takes no params, `ir_valid`. `bk_src L` (all in `bk/defs.mm1`).
- **No ltu**: R2.3.2b's catalog has no `ltu`; it needs a core change (report it).
- **Registers**: slot `s` = GPR `5 + s` (rbp, rsi, rdi, r8..r15); index `X` at node `M` with `K` params is slot
  `K + M - 1 - X` (bottom-up, so results are pushed at slot `K + M`). Scratch rcx. rax/rdi at `exit`.
- **Slots**: every micro-op is a 10-octet slot (instruction + NOPs). Node `(j, m)` = `bk_size` consecutive slots at
  `bk_idx L j m q = bs(j) + no(j, m) + q`, prefix sums `bk_sum`. Codes: const `[movI d, l]`; add/sub `[mov rcx,a; add/sub
  rcx,b; mov d,rcx]`; eq `[mov rcx,a; sub rcx,b; movI d,1; jrcxz +2 slots; movI d,0]`; addr `[nop]`; exit `[mov rdi,x; movI
  rax,60; syscall]`; jump `k` args `[k movs to temps D+t; k movs temps->slot t; movI rcx, addr(bs target); jmp rcx]`; br
  `[mov rcx,x; jrcxz else; then-jump; else-jump]`. Ops fall through to the next node.
- **Image**: R3.3.1 `wr_image` with one `mov rax, 0` at the entry and the code as its data; slot `k` at
  `bk_addr k = base + 10 k`, base = entry + 10.
- **Target model** (`a64/model.mm1`, trusted, SDM-cited): `mov r64,imm64`, `mov r/m64,r64`, `add`, `sub` (mod 11),
  `jrcxz rel8`, `jmp rcx`, `nop`; R2.1.1 write step and terminal exit. `a64_step`, `a64_reach`, `a64_run`.
- **Simulation**: invariant at slot starts (phase predicates per node kind), NOP pad positions carry the next phase.
  Source: `ir_out` equivalences per node (`bk/src.mm1`), so the same lemmas give the closed source evaluation.

## Modules

| Module | Content | Status |
|---|---|---|
| `a64/model` | trusted model | done (defs) |
| `a64/sem` | per-instruction step characterizations, wrap arithmetic | stub, agent A (`wip/A`) |
| `bk/defs` | compiler, acceptance, compile | done (defs) |
| `bk/src` | lists, numerals, source node lemmas | stub, agent S (`wip/S`) |
| `bk/table` | prefix sums, sizes, slot table | stub, agent B1 (`wip/B1`) |
| `bk/enc` | slot octets, image, addresses | stub, agent B2 (`wip/B2`) |
| `bk/inv`, `bk/phase`, `bk/main` | invariant, phase lemmas, headline | to do |
| `sum/` | the example, validity, closed compile, source evaluation | done (0 axioms; main waits on bk stubs) |

## Status log

- All stubs written; 11 agents (A, S, B1, B2, P0, P1, P2, R, CS, CV, CI) each own one wip/<X>/ copy; state snapshots in
  `logs/state*.log`. After an API usage-limit interruption all were resumed. Done so far: bk/stepOp (P1), bk/main (R),
  sum/valid (CV). Integration: copy wip/X/<file> over the shared file once it compiles with no axioms.
- Remaining after the agents: install, generate .mm0 interfaces, controls.json, `check.sh`, report, independent review.

## Incidents

See `notes/incidents.md`.
- 2026-12-04T16:24:31Z lead (2026-12-05 resume) integrated wip/R/bk/facts.mm1 (0 axioms)
- 2026-12-04T16:38:35Z B1 (2026-12-05 resume) integrated wip/B1/bk/table.mm1 (0 axioms; fixed the half-edited slot-form sethood proofs, proved bk_EAt); bk/main, sum/main compile
- 2026-12-04T16:40:20Z CI: stub `sx_image` is FALSE as stated (work stopped on it). Counterexample: `bk_ins` (bk/defs.mm1:177,
  copied at bk/table.mm1:813) gives a branch's `jrcxz` displacement `10 * len(a1) + 28` (`Tb0 (Tb1 (Tb0 u1))` = 10); the
  emitter and `sx_elf` use `20 * len(a1) + 28` (8 pad octets + then-jump of `2k + 2` slots of 10). In `sx_L`, block 1
  node 4 (`ir_br`, then-jump 1 arg), phase 1 = slot 18, file octet 311: `bk_image sx_L` has 38, `sx_elf` has 48. The
  emitter is right: with 10k + 28 the taken branch lands on the then-jump's `jmp rcx` with rcx = 0, so `bk_stepBr` (P2)
  is false too. Fix: `Tb0 (Tb0 (Tb1 (Tb0 u1)))` (20) in bk/defs.mm1 (+ .mm0) and bk/table.mm1; design change, lead's
  call. `sx_wrOk` should be true but needs the same closed evaluation. CI state: compiles, 0 sorry, 2 axioms (stubs);
  new `wip/CI/gen/lib3.in` (`sxI_*` per-kind `bk_ins` lemmas), plan in `wip/CI/notes/plan.txt`
- later: lead applied the fix (20 * len(a1) + 28) to bk/defs.mm1/.mm0 and bk/table.mm1; CI resumed on both stubs
- 2026-12-04T16:46:33Z lead integrated wip/CS/sum/src.mm1 (1 -> 0 axioms; `sx_srcExit` proved by a 9-configuration
  reachability invariant; now also imports accept.mm1); sum/src, sum/main compile. Independent review: statement
  unchanged, no axiom/term/sorry, no smuggled assumption; its import closure has no bk stub axioms
- 2026-12-04T17:02:39Z lead integrated wip/CI/sum/image.mm1 (2 -> 0 axioms; `sx_wrOk`, `sx_image` now `pub theorem`,
  statements unchanged; generated by `sum/gen/gen.py` from lib1-3.in + prog.py, installed from wip/CI/gen, names
  `sxi*`); sum/image (3.0 s, 1.5 GiB), sum/main (3.6 s, 2.2 GiB) compile. check.sh now checks image.mm1 reproduces.
  Remaining axioms: bk/flow 18 (P0), bk/stepCtl 5 (P2). Independent review: statements unchanged, 55 conservative
  `local def`s, no axiom/term/sorry/add-decl tricks, import closure free of bk stubs, `sx_wrOk` non-trivial
- 2026-12-04T16:40:20Z controls.json: `refines-any-start` matched 0 times (statement breaks the line after `->`), fixed to
  `bk_init L c0 w ->`; all 12 controls now match once in the mkmm0 interfaces of bk/main, sum/main
- 2026-12-04T16:41:20Z lead: fixed bk_ins branch jrcxz displacement 10k+28 -> 20k+28 in bk/defs.mm1/.mm0, bk/table.mm1 (CI counterexample; emitter was right)
- 2026-12-04T16:43:06Z P0: stub `bk_advance` (bk/flow.mm1) is FALSE as stated; root cause `bk_addrEnv` (bk/inv.mm1:24) has
  no finiteness guard on `i`. For infinite `i`, `zPlus`'s `foldVal` has no value, so `pAdd n i = mz` and the premise
  `pAdd (pAdd n i) u1 = M` becomes `u1 = M`. If node 0 of block `j` is `addr v s`, then at `M = u1` the premise holds for
  `n = 0` and every infinite `i`, while `bk_nth g i v` needs a finite index: `bk_addrEnv L j u1 g` is unsatisfiable,
  hence so is every `bk_env` / `bk_ph` at node 1 of such a block. `bk_advance` with `m = 0`, node 0 = `addr` (block 0,
  `K = 0`, `x = v`, addrEnv at 0 vacuous) has satisfiable hypotheses and a false conclusion. Fix (lead's call, shared
  inv.mm1): guard the index, e.g. `A. i A. n A. v A. s A. k (pNat i -> pAdd (pAdd n i) u1 = M -> ...)`; then re-prove
  bk_advance. P0 keeps the axiom meanwhile
- P0: stub `bk_slotSeq` is FALSE under `bk_src L` (no size bound): ~2^62 blocks (block 0 `addr v_last; jmp`, the rest
  `const1; exit`) put `bk_addr (bk_bs L tgt) >= 2^64`; the jump's `movI rcx` slot then has octet 8 of `wr_le64 X` >= 256,
  so `bytes_seq` fails. Statement changed: first hypothesis `bk_src L` -> `bk_ok L` (bk_ok = bk_src /\ wr_ok of the
  code). Only consumer is bk/stepCtl (P2), whose stubs all have `bk_ok L`
- 2026-12-04T16:46:13Z S (2026-12-05 resume) integrated wip/S/bk/src.mm1 (0 axioms; bk_srcJmp, bk_argvLen proved); wip/S/bk/cat.mm1 not integrated: verbatim copy of R2.3.2b yair/irCat.mm1, which src now imports directly (the copy clashed with sum/valid); helper bkN_val renamed bks_numVal (clashed with bk/table); bk/main, sum/main compile
- 2026-12-04T16:51:56Z P1 (2026-12-05 resume) integrated wip/P1/bk/stepOp.mm1 (0 axioms; bk_stepOp proved, statement unchanged; now also imports facts.mm1; uses flow stubs bk_advance, bk_regOfSlot, bk_subUniq); bk/main, sum/main compile
- 2026-12-04T17:17:08Z P0 (2026-12-05 resume) integrated wip/P0/bk/flow.mm1 (5 -> 1 stub axiom: bk_regOfSlot, bk_subUniq, bk_enterBlock, bk_slotSeq proved; bk_slotSeq now takes bk_ok L, see above; bk_advance kept, false until bk_addrEnv gets a pNat i guard, fwA_advance proves it against the guarded form, notes wip/P0/notes/advance-false.txt); bk/facts, stepOp, stepCtl, main, sum/src, sum/main compile
- 2026-12-04T17:23:53Z P2 (2026-12-05 resume) integrated wip/P2/bk/stepCtl.mm1 (0 axioms; bk_stepExit, bk_stepJmp, bk_stepBr proved, statements unchanged; does not use bk_advance directly); bk/main, sum/main compile
- 2026-12-04T17:28:09Z lead (resume, approved by coordinator): bk/inv.mm1 bk_addrEnv gained the `pNat i ->` guard; bk/flow.mm1 bk_advance proved from fwA_advance + fw_enterT (fwA_addrG removed, fwC_addrEnv and fwB_core adapted); 0 axioms in bk/flow. Exposed: bk_addrOf / bk_jmpOk (defs) also range over infinite n (bk_num n = bk_num 0, n + i + 1 = 1), harmless only because ops form a prefix of the body; stepCtl's bkK_addrOfV must use that, P2 reworking
- 2026-12-04T20:52:09Z lead: with the guarded addrEnv, bk_stepJmp's infinite-index case of bk_addrOf (m = 1) needs node m not to be an op (ops are a prefix of the body), and the stub only links node m to its kind via bk_ins octets (~200 lines of encoding distinctness). Decision: bk_stepJmp gains hypothesis `~ bk_isOp (bk_node L j m)` after bk_jmpOk; both callers in bk/run.mm1 hold node m = ir_jmp / ir_br and pass it. P2 reworking stepCtl + run
- 2026-12-04T20:56:04Z lead integrated wip/P2/bk/stepCtl.mm1 (bk_stepJmp + `~ bk_isOp (bk_node L j m)`, prefix lemma bkK_opLt, bkK_addrLook) and wip/P2/bk/run.mm1 (passes it at both call sites); 0 axioms / sorry in a64, bk, sum; bk/main, sum/main compile
- 2026-12-04T20:57:05Z lead: generated the .mm0 interfaces of all a64/bk/sum modules and r322.mm0 (mkmm0; model/defs/elf/prog.mm0 unchanged); alter.py now flips bit 0 of the last literal octet of sx_elf (it assumed a trailing literal 0x90, but sx_elf now ends in sx_pad8); `bash check.sh` runs end to end and prints OK (14 negatives rejected by mm0-c in both flavors, sum = reference emitter, exits 1). check.sh lacks the executable bit
- 2026-12-04T20:59:23Z lead: review found alter.py's first rewrite dropped a ')' (payload-sum.mm0 failed to parse, so its rejection was vacuous); fixed (exact-arity numeral match) and check.sh now asserts the altered payload extracts and differs from sum.ref in exactly 1 octet before the byte gate; mm0-c now rejects it at a proof step (URef to octet 5). check.sh prints OK
- 2026-12-04T21:00:51Z DONE: report .local/roadmap/reports/R3.2.2.md written; bash check.sh prints OK; 0 axioms / sorry in a64, bk, sum, r322
