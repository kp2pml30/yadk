# R3.2.3 Progress

Brief: `.local/roadmap/tasks/R3.2.3.md` (common rules `M-hello-common.md` 1-8). Extend R3.2.2's backend with tables,
table `get`/`set` of code values, handles, `jump-indirect`, everything `fe_xProg` (R3.1.1) uses; compile `fe_xProg`
to written-out ELF bytes; compose with `fe_xOut8`/`fe_xOut7`.

## Tools

- `stage.py OUT [--pin]`: one import tree (R3.2.2's set + R3.1.1 / R2.2-zf.1b), pinned in `stage.sha256`
- `./mc.sh bk/defs` compiles one module strictly in a private copy, pinned to CPU 0 (`taskset -c 0`, mm0-rs races),
  under `timeout` (`TMO=secs`, default 900), fails on panic; log `logs/last.<overlay>.<module>.log`.
  `OVERLAY=wip/X ./mc.sh ...` lays agent X's working copy over the shared files
- `gen/xprog.py`: `fe_xProg` parsed from R3.1.1 sources as Python data; `gen/emit.py OUT8 OUT7`: untrusted reference
  emitter of the layout below. Its images run: budget 8 exits 0, budget 7 exits 1 (14,534 octets, 1,274 slots)
- Base compile of R3.1.1 + R3.2.2 imports together: ~53 s. `a64`/`bk` modules do not import R3.1.1 (fast)

## Design (frozen 2026-12-05)

- **Trusted model** `a64/model.mm1`: R3.2.2's instructions; memory is the loaded image with the writes so far (one RWX
  segment; fetches read memory). Config `<p, <r, <m, t>>>` (`a64_cfg p r m t c`). New instructions (SDM cited):
  `MOV r64, [disp32]` / `MOV [disp32], r64` (`48 8B|89 (04+8r) 25 d32`, r < 8, disp32 < 2^31), `MOV RAX, [RDX+8RCX]`
  / `MOV [RDX+8RCX], RAX` (`48 8B|89 04 CA`), `SHR RCX, imm8` (`48 C1 E9 ib`, ib < 64, `a64_pow2`). Loader
  `a64_elf` = R2.1.1 `x_elf` with `p_flags = 7`. `a64_start`, `a64_reach Y ...`, `a64_run Y p r tr bit`
- **Input** `bk_compile L D`: block list `L` (as R3.2.2) and data `D = <K, <P, Tb>>`: tables of `2^K` cells, entry
  values `P` of block 0, table declarations `<handle, <elem type, cells>>`
- **Fragment** (`bk_src`): bodies are a *spine* of ops / effects / branches ending in `jmp`/`exit`; a spine branch's
  then-arm is a chain of ops / effects ending in `jmp`/`exit` (no nested branch there), its else-arm continues the
  spine. Nodes addressed `(J, M, T)`: group `M` = spine node `M` (`T = 0`) and its then-arm (`T >= 1`), `bk_node`.
  Ops: `const1/64`, `add/sub/eq64`, `addr`, table handle `ir_fTable h e` (declared), `get e`; effect `set e`;
  `exit` (bit), `jmp x A` through any code-typed `x` (direct or indirect alike). Params and table elements: word1,
  word64, code. Explicit arg typing via `bk_ty`/`bk_arg`. Env size `bk_en L J M T` (params + op results on the path);
  frame bound `bk_fs = 64` cells
- **Machine values** (`bk_enc L D Y X`): word = itself; code value = address of its block's first slot (`bk_cv`);
  handle = address of its table (`bk_ta`)
- **Memory layout**: code slots (10 octets each, instruction + NOPs) at `bk_addr k = base + 10 k`; then data cells of
  8 octets at `bk_ca L C`: frame cells `0..63` (index `X` at env size `N` in cell `N - 1 - X`; initial: block 0 entry),
  then table `r` cell `i` at cell `64 + r 2^K + i` (initial: declared cells). All in the file (filesz = memsz)
- **Node code** (slots; `[x]` = frame cell of index x, `[d]` = cell `en`):
  imm (const/addr/handle) `movI rax,V; st [d],rax` (2); add/sub `ld rax,[x]; ld rcx,[y]; add|sub rax,rcx; st` (4);
  eq `ld rax,[x]; ld rcx,[y]; sub rcx,rax; movI rax,1; jrcxz +18; movI rax,0; st` (7);
  get/set prefix `ld rcx,[y]; shr rcx,K; jrcxz +28; movI rcx,0; jmp rcx; ld rcx,[y]; ld rdx,[x]` then get
  `ldx; st` / set `ld rax,[z]; stx` (9) -- out-of-range index jumps to address 0 (faults; no model step);
  exit `ld rdi,[x]; movI rax,60; syscall` (3); jmp k args `ld rcx,[x]; (ld rax,[a_t]; st [en+t],rax)*;
  (ld rax,[en+t]; st [t],rax)*; jmp rcx` (4k+2); br `ld rcx,[x]; jrcxz +28; movI rcx,THEN; jmp rcx; movI rcx,ELSE;
  jmp rcx` (6). Slot index `bk_idx L J M T Q = bs J + gs J M + ns J M T + Q`
- **Image** `bk_image = bk_patch (wr_image T0 Z0 Z0 1 (bk_code L D))` (R3.3.1 writer, flags octet 0x44 := 7).
  `bk_ok` = `bk_src` + `wr_ok` + data below 2^31
- **Theorem shape**: `bk_refines`: `bk_compile L D = bk_okv Y -> bk_init L D c0 w -> a64_start Y p -> x_state Y p r ->
  a64_run Y p r tr bit -> zEmpty tr /\ E. c E. o (yReach c0 c /\ yRun c o) /\ yExit word_V o bit` (source machine
  `ir_machine word_V (bk_prog L)`). `bk_init` = block 0, entry `P`, world tables holding the declared cells
- **End to end**: `xL` = `fe_xProg` as a list (block 0 = `fe_aEntry`), `D8`/`D7`: K = 4, P = (1,0,0,0), 9 tables in
  handle order: OS (cell 0 = 2^32), K N B F U zero, C1 C2 = code `mz` (end block), BT = `i < B`. These are the
  cells of R3.1.1's `fe_xWorld` witness, so its world satisfies `bk_init` and `fe_world`/`fe_entry` at once. The host
  provides nothing at run time: the budget bits are compiled into the image's data

## Frozen interface (2026-12-05)

Definitions: `a64/model.mm1` (trusted), `bk/defs.mm1` (compiler), `bk/inv.mm1` (invariant: `bk_here` = source
position + frame + world; phases `bk_phImm/Bin/Mem/Exit/Jmp/Br`; `bk_ph`, `bk_inv`, `bk_next`). Stubs (`axiom`, each
becomes a `pub theorem` with the same statement; consumers import the module):

| Module | Owner | Exports |
|---|---|---|
| `bk/exec.mm1` | M | `bk_stepCases`, `bk_noSys`, `bk_deadNo`, `bk_ex*` (MovI MovR Add Sub Jrcxz Jmp Ld St Ldx Stx Shr Sys Nop), `bk_nopNoSys`, memory `bk_rdFun/rdWord/wrRd/wrSeq/wrOther/wrMem`, `bk_ns*`, `bk_pad*` |
| `bk/image.mm1` | M | `bk_slotAt`, `bk_imageElf`, `bk_imageMem`, `bk_imageCell`, `bk_entryIns`, `bk_entryNoSys` |
| `bk/table.mm1` | L | `bk_EAt`, `bk_idxLt/Plus/Next/Block/Br`, `bk_kind`, `bk_size*`, `bk_addr*`, `bk_ca*`, `bk_xaCell` |
| `bk/flow.mm1` | S | `bk_hereInit`, `bk_enterPh`, `bk_hereArg`, `bk_hereWr`, `bk_worldWr`, `bk_adv{Imm,Bin,Get,Set}`, `bk_br{Then,Else}`, `bk_enterJmp`, `bk_exitSrc` |
| `bk/stepOp.mm1` | P1 | `bk_stepImm`, `bk_stepBin` |
| `bk/stepMem.mm1` | P2 | `bk_stepMem` |
| `bk/stepCtl.mm1` | P3 | `bk_stepExit/Jmp/Br/Entry/Pad/Dead` |
| `bk/main.mm1` | lead | `bk_okIff`, `bk_errorIff`, `bk_compileTotal`, `bk_elf`, `bk_refines` (via `bk/run.mm1`) |
| `x/*` | C | `xL`, `D8`/`D7`, `bk_ok`, closed image, end to end |

Agents work in `wip/<X>/` (overlay copies), compile with `OVERLAY=wip/X ./mc.sh <module>`, internal lemma names carry
their own prefix (`bkM_`, `bkS_`, `bkL_`, `bkP1_` ...). A false stub is reported, not changed.

## Status

- [x] staging, model, `bk/defs.mm1`, `bk/inv.mm1`, all stubs compile
- [x] `bk/run.mm1`, `bk/main.mm1` proved by the lead on top of the stubs (0 axioms in these two files):
  `bk_invNext`, `bk_invInit`, `bk_invReach`, `bk_invCfg`, `bk_okIff`, `bk_errorIff`, `bk_compileTotal`, `bk_elf`,
  `bk_refines`
- x/ stubs: `x/prog.mm1` (defs `xc_L`, `xc_D8`, `xc_D7`, final), `x/elf.mm1` (placeholder, C2 generates),
  `x/accept.mm1` (C1: `xc_prog`, `xc_src8/7`), `x/image.mm1` (C2: `xc_wr8/7`, `xc_image8/7`),
  `x/main.mm1` (C1: `xc_compile8/7`, `xc_e2e8/7`)
- Agents (2026-12-05): running C2 (closed image), S (flow), M1 (exec; 2 stubs `bk_cfgInj`, `bk_cfgExists` added by
  message). Queued: M2 (`bk/image.mm1`), L (`bk/table.mm1`, `bk_bsZero` added, `bk_idxBlock` takes a class `j`),
  C1 (x accept + e2e), P1, P2, P3 (steps)
- [x] `r323.mm1`, draft `check.sh` (fails at the axiom grep while stubs remain), `controls.json` (12 controls)
- 2026-12-05 after the usage reset: S, M1, C2 resumed by message (budget tight: weekly 74% of an ~88% cap).
  Not started: M2 (`bk/image.mm1`), L (`bk/table.mm1`), C1 (`x/accept.mm1`, `x/main.mm1`), P1-P3 (steps)
- [ ] report
- 2026-12-05 statement change (S found `bk_enterJmp` false: `bk_srcAt` does not type `g`; counterexample in
  `wip/S/notes/false.txt`): `bk_enterJmp` gains hypothesis `bk_frame L D J M T g m0` (new set binder `m0` after `m`),
  and `bk_phJmp` carries `E. m0 bk_frame L D J M T g m0` in every phase (it holds at phase 0 with `m0 = m`)
- C2 step 1 integrated: `x/elf.mm1` generated by `gen/genelf.py` (written-out octets of both images, equal to
  `gen/emit.py`, extracted with R3.2.2 `extract.py`); compiles in 33 s / 2.9 GB
- 2026-12-05 statement change (internal, requested by S): `bk_exitSrc` takes `(c0 J: set)` and the hypothesis
  `word_below (bk_nb L) J` after `bk_ok L D`; its consumer `bk_stepExit` has the bound from `bk_ph`

## State at the usage stop (2026-12-05, resume here)

- Integrated and proved (0 axioms): `a64/model.mm1` (trusted), `a64/sem.mm1` + `bk/encM.mm1` + `bk/exec.mm1` (M1, all
  40 exports), `bk/run.mm1`, `bk/main.mm1` (headlines, on top of stubs), `x/elf.mm1` (generated, C2). Defs only:
  `bk/defs.mm1`, `bk/inv.mm1`, `x/prog.mm1`. The frozen stub of exec is kept in `notes/exec.stub.mm1.txt`
- Open stubs (axioms) in shared files: `bk/table.mm1` (L, not started), `bk/image.mm1` (M2, not started),
  `bk/flow.mm1` (S: proved in wip/S so far `bk_worldWr`, `bk_hereWr`, `bk_hereArg`; see wip/S/NOTES.md),
  `bk/stepOp/stepMem/stepCtl.mm1` (P1-P3, not started), `x/accept.mm1`, `x/main.mm1` (C1, not started),
  `x/image.mm1` (C2: lib in wip/C2/x/xiLib.mm1, see wip/C2/NOTES.md)
- Next: resume S and C2 (SendMessage, ids in the lead transcript) or restart from their NOTES.md; then M2, L, C1,
  P1-P3 (<= 3 at a time; briefs: notes/agent-rules.md plus the per-module goals in "Frozen interface");
  `check.sh` then runs end to end (it stops at the axiom grep until all stubs are proved)
- Unverified: whether the steps P1-P3 go through against the stubs (statements were reviewed by hand only); no
  independent review of stub statements yet
- C2 checkpoint: `wip/C2/x/xiLib.mm1` (82 KB, compiles ~2 s, 0 sorry: lists, sums, `bk_num`, node folds, kinds,
  `bk_n`/`bk_gl` uniqueness, `xi_EAt`); `x/image.mm1` still a stub, no `gen.py` yet; ordered next steps in
  `wip/C2/NOTES.md`
- S checkpoint: `wip/S/bk/flow.mm1` compiles; proved `bk_worldWr`, `bk_hereWr`, `bk_hereArg`, `bk_exitSrc`,
  `bk_brThen`, `bk_brElse`, but on temporary axioms in `wip/S/bk/sAx.mm1` (node/en/ty lemmas, table source steps)
  to be discharged by `wip/S/bk/sNode.mm1` (helper, mid-edit, does NOT compile) and `sTab.mm1` (cells done,
  srcTable/Get/Set TODO). Open: hereInit, enterPh, adv{Imm,Bin,Get,Set}, enterJmp. Details in `wip/S/NOTES.md`.
  S's helper agent a6353bd4ae7e08cd7 may still be running: the lead could not stop it; the coordinator must
- Last full compile of `r323` (stubs in place, 3 agents loading the machine) failed with mm0-rs's elaboration
  `timeout` inside staged R3.1.1 `fe/runA.mm1:102` (a `fer-by` walk), not in R3.2.3 code; `x/prog.mm1`, which imports
  all of R3.1.1, compiled earlier on an idle machine (28 s). Rerun `./mc.sh r323` on an idle machine first; if it
  repeats, raise the elaboration timeout (`set-timeout`) in the importing file rather than editing R3.1.1
- S addendum: the helper finished (no agent left running); `wip/S/bk/sNode.mm1` compiles with all 23 node/en/ty
  lemmas proved (3.3 s, 0.86 GB). Temporary axioms left in `wip/S/bk/sAx.mm1`: only the table source steps
  srcTable/srcGet/srcSet (to be proved in `sTab.mm1`)
- S stopped. Before switching `wip/S/bk/flow.mm1` to import `sNode.mm1`, delete the 23 node-lemma axioms still in
  `wip/S/bk/sAx.mm1` (same names, clash); keep only srcTable/srcGet/srcSet there until `sTab.mm1` proves them

## Final state at the stop (2026-12-05)

- Integrated S's work: `bk/flow.mm1` (6 of 13 exports proved: `bk_hereArg`, `bk_hereWr`, `bk_worldWr`, `bk_brThen`,
  `bk_brElse`, `bk_exitSrc`; statements checked equal to the frozen stub, kept in `notes/flow.stub.mm1.txt`),
  `bk/sSrc.mm1`, `bk/sNode.mm1` (23 node/en/ty lemmas), `bk/sTab.mm1` (table cells), `bk/sAx.mm1` (now only the 3
  temporary source-step stubs `bkS_srcTable`, `bkS_srcGet`, `bkS_srcSet`; its 23 duplicate node axioms deleted).
  `bk/main` compiles strictly with everything integrated
- Axioms per file (all others 0): `bk/table.mm1` 24, `bk/flow.mm1` 7 (`bk_hereInit`, `bk_enterPh`, `bk_advImm`,
  `bk_advBin`, `bk_advGet`, `bk_advSet`, `bk_enterJmp`), `bk/image.mm1` 6, `bk/stepCtl.mm1` 6, `x/image.mm1` 4,
  `x/main.mm1` 4, `bk/sAx.mm1` 3, `x/accept.mm1` 3, `bk/stepOp.mm1` 2, `bk/stepMem.mm1` 1. Total 60
- Proved with 0 axioms: `a64/sem`, `bk/encM`, `bk/exec`, `bk/run`, `bk/main`, `bk/sSrc`, `bk/sNode`, `bk/sTab`,
  `x/elf` (generated); C2's `wip/C2/x/xiLib.mm1` compiles but is not integrated
- No agents running. Next: prove `bkS_src*` in `bk/sTab.mm1`, the 7 flow exports (plan in `wip/S/NOTES.md`), then
  L, M2, P1-P3, C1, C2 step 2 (see "Status")
- Continued after 81%: agent T (former S helper) proves `bkS_srcTable/Get/Set` in `wip/T/bk/sTab.mm1`; agent S
  proves the 7 remaining `bk/flow.mm1` exports in `wip/S`. Integrate on report: copy files, drop the 3 axioms from
  `bk/sAx.mm1`, recompile `bk/main`
- T done and integrated: `bkS_srcTable/Get/Set` proved in `bk/sTab.mm1` (1.5 s, 0.85 GB); `bk/sAx.mm1` is now only
  the two imports (0 axioms). Total stub axioms left: 57
- Agent T now on `bk/table.mm1` (24 stubs) in `wip/T`; S on the 7 flow exports
- T partial integrated: `bk/table.mm1` 18/24 proved; open bk_idxBlock, bk_idxBr, bk_idxNext, bk_kind, bk_idxLt, bk_EAt. Total stub axioms left: 51
- S partial integrated: `bk/flow.mm1` 8/13 (advImm, advBin added); open advGet, advSet, enterPh, hereInit, enterJmp. Total stub axioms left: 49
- STOP at usage cap: bk/main compiles; stub axioms per file: bk/stepMem.mm1:1 bk/image.mm1:6 bk/stepCtl.mm1:6 x/accept.mm1:3 x/image.mm1:4 x/main.mm1:4 bk/flow.mm1:5 bk/stepOp.mm1:2 bk/table.mm1:6 ; total 37. S and T were sent STOP (lead cannot TaskStop them); their wip copies may be newer than shared
- T stopped: `wip/T/bk/table.mm1` does NOT compile (unfinished structural layer); shared `bk/table.mm1` is the last good one (18/24)
- T's unfinished layer (not in its NOTES): congruence proofs of `bk_blockOk`/`bk_grpOk` exceed mm0-rs's 55 bound
  variables; fix by proving and registering congruences of the inner defs (`bk_ty`, `bk_arg`, `bk_opOk`, `bk_effOk`,
  `bk_midOk`, `bk_endOk`) first. Also a wrong argument order in `bkL_glenEx` calling `bkL_brLt`.
  `wip/T/bk/bkLcong.mm1` (C2's congruence generator, renamed) compiles
- S stopped: shared `bk/flow.mm1` (8/13) is its last good copy; `wip/S/bk/flow.mm1` adds an uncompiled `bkS_fencCongX` for advGet. No agents running
- 2026-12-06 S2: `bk_advGet` proved and integrated; `bk/flow.mm1` 9/13 (open advSet, enterPh, hereInit, enterJmp); bk/main compiles. Total stub axioms left: 36
- 2026-12-06 T2: `bk/table.mm1` 21/24 (bk_idxBlock, bk_idxBr, bk_kind proved; congruences of the supported-fragment defs added to new `bk/bkLcong.mm1`, imported by table); open bk_idxLt, bk_idxNext, bk_EAt; bk/main compiles. Total stub axioms left: 33
- 2026-12-06 T2: `bk/table.mm1` 23/24 (bk_idxLt, bk_idxNext proved; statements checked equal to the frozen stubs); open bk_EAt; bk/main compiles. Total stub axioms left: 31
- 2026-12-06 S2: `bk_enterPh` proved and integrated (new `bk/bkScong.mm1`: congruence generator copy with prefix `bkSc`, J- and set-congruences of `bk_here`); `bk/flow.mm1` 10/13 (open advSet, hereInit, enterJmp); bk/main compiles. Total stub axioms left: 30. `bk_hereInit` is FALSE when block 0 has more than 64 parameters (see wip/S2/NOTES.md); proposed fix: `~ paLT bk_fs (bk_k L mz)` in `bk_dataOk`
- 2026-12-06 S2: `bk_advSet` proved and integrated (en <= bk_fs at a table-typed node by induction over spine and then-arm, world update with cell-index injectivity); `bk/flow.mm1` 11/13 (open hereInit [false, see above], enterJmp); flow uses internal `bkL_srcBlk`, `bkL_glEx`, `bkL_endNot`, `bkL_isEffI`, `bkL_addLe`, `bkL_caCong` of bk/table.mm1; bk/main compiles. Total stub axioms left: 29
- 2026-12-06 S2: `xc_compile8`, `xc_compile7` proved in `x/main.mm1` (from the x/accept and x/image stubs); x/main compiles (33 s). Total stub axioms left: 27. Stopped before `bk_enterJmp` (large: needs a frame-only hereArg, jump outcome existence, ir_typed construction of the entry by induction, block lookup of `v`, start state, frame of the target from the jarg reads) and the remaining x/ stubs (closed bk_src / writer bounds of the 14-block program, e2e via bk_init of fe_xWorld)
- 2026-12-06 S2: FROZEN DEFINITION STRENGTHENED (approved by the coordinator): `bk_dataOk` in `bk/defs.mm1` gains `~ paLT bk_fs (bk_k L mz)` (block 0 has at most 64 parameters), conjoined with `bk_list (bk_dp D) (bk_k L mz)`. Reason: without it `bk_hereInit` is false (frame index 0 of block 0 lives in data cell k0-1, a table cell or past the image when k0 > 64). bk/main and T2 table still compile
- 2026-12-06 T2: `bk/table.mm1` 24/24, 0 axioms (bk_EAt proved: slot encodings are sets, `bk_idx` injective, `bk_ins` functional by a generated case split; `bk/table.mm1` now imports `encM.mm1`); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: new `bk/stepK.mm1` (shared step lemmas: `bkK_next` closes `bk_next` from a silent instruction that keeps the invariant; fetch/`exit` congruences); compiles, bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `x_state` after a move, an arithmetic write, an unchanged bank (`bkK_stMov`, `bkK_stArith`, `bkK_stSame`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_invPad` (rip in a slot's NOP padding with the next slot's phase keeps the invariant); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_seq` (a slot instruction of fewer than 10 octets that lands in its padding with the next slot's phase gives `bk_next`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_seq` (a slot instruction of fewer than 10 octets that lands in its padding with the next slot's phase gives `bk_next`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_step` (any slot instruction reaching an invariant position), position lemmas `bkK_invI`, `bkK_posDead`, `bkK_posSlot`; compiles. Total stub axioms left: 26
- 2026-12-06 S2: `bk_hereInit` proved against the strengthened `bk_dataOk` and integrated (typed-entry builder by induction, initial data cell values via `bk_imageCell`, frame and world of the image); `bk/flow.mm1` 12/13 (open `bk_enterJmp`); bk/main and x/main compile. Total stub axioms left: 25
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_posPad` (padding position); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_xaLt`, `bkK_caLt` (frame and data cell addresses are naturals below `2^31`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + memory congruences of the invariant (`bk_mem`, `bk_frame`, `bk_world`, `bk_here`, every phase, `bk_ph`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_ripLt`, `bkK_31w` (rips inside the code are words below `2^31`); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_ld` (a load slot `MOV G, [A]` reaching the next phase for the loaded value), `bkK_ldSt`; compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + node-position congruences of `bk_srcAt`, `bk_frame`, `bk_here`, `bk_phMem`; compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_phMemI` (a table-access phase at a node position is a phase of its slot); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` helpers (`bkP2_insG`, `bkP2_insS`, `bkP2_next`), stub still an axiom; bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_movI` (an immediate slot reaching the next slot), `bkK_ripTen`; compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_jmpDead` (`JMP RCX` to address 0); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + register-bank congruences of every phase and `bk_ph`; compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_jrcxz` (the table bounds check `JRCXZ +28`, both outcomes: `bkK_jzZ`, `bkK_jzN`); compiles. Total stub axioms left: 26
- 2026-12-06 S3: `bk_enterJmp` proved and integrated (helpers `bkS_j*` at the end of `bk/flow.mm1`: jump support from `bk_kind`/`bk_endOk`, frame-only `bk_hereArg`, target block from the `code` value and `bk_blk` uniqueness, source jump step and run of the current block, typed entry and target frame from the `bk_jarg` reads); `bk/flow.mm1` 13/13, 0 axioms, statements equal to `notes/flow.stub.mm1.txt`; bk/main and x/main compile. Total stub axioms left: 24
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_shrSt` (state after `SHR RCX`), `bkK_qLe`, `bkK_wLe`; compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_shr` (`SHR RCX, K` slot); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_ldx`, `bkK_st`, `bkK_stx` (indexed load, stores); compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_getA` (argument types of a `get` node); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_encW`, `bkK_argW` (word arguments are read from their frame cells); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1`: `bkK_xaLt` now needs only `en <= fs`; + `bkK_ltNle`, `bkK_asym`; bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_insM`, `bkP2_size`, `bkP2_args`; bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_mk` (a table-access phase from its parts); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 S3: `bk/image.mm1` 3/6: `bk_imageMem`, `bk_entryIns`, `bk_entryNoSys` proved (`bkI_*`: patched-octet lemmas, `bytes_seq` of `bk_patch`, writer bytes transferred to a memory that keeps the code (`bkI_mByte`), entry slot `bk_eMovI x_rax 0` via `wr_fetch`, then `bk_exMovI` / `bk_noSys`); image.mm1 now imports encM and exec; open `bk_slotAt`, `bk_imageElf`, `bk_imageCell`; bk/main and x/main compile. Total stub axioms left: 21
- 2026-12-06 T2: `bk/stepMem.mm1` + phase 0 `bkP2_q0` (load of the index); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + phase 1 `bkP2_q1` (shift into quotient/remainder); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 S3: `bk_imageElf` proved (writer's `x_elf` field by field: a Lisp generator rewrites every header field read away from octet `0x44` by `bkI_pX` with numeral-evaluated `~ I = 0x44`; the flags word from the patched octet and the writer's zero octets `0x45..0x47`); `bk/image.mm1` 4/6 (open `bk_slotAt`, `bk_imageCell`); bk/main and x/main compile. Total stub axioms left: 20
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_plus`, `bkP2_vi`, phase 2 `bkP2_q2` (range check jump); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepK.mm1` + `bkK_encT`, `bkK_argT` (table arguments read as table addresses), `bkK_movO` (moves keep other registers); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + phases 3-6 `bkP2_q3`..`bkP2_q6` (out-of-range path, index and table loads); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 S4: new `bk/dcell.mm1` (imports table, bkScong; imported by image): data-cell lemmas `bkS_fdvFr`, `bkS_fdvTb`, `bkS_fdvAt`, `bkS_fencSet`, `bkS_fcellInj`, `bkS_fcellLt`, `bkS_jCan`, `bkS_jBlk`, `bkS_jBlkEq` and their helpers moved out of `bk/flow.mm1` (flow 13/13, statements unchanged); bk/flow, bk/main and x/main compile. Total stub axioms left: 20
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_cellRd` (a declared cell is in memory), `bkP2_cellAddr` (indexed address = cell address); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + phase 7 of `get` `bkP2_q7g` (indexed load of the cell); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_argE`, phase 7 of `set` `bkP2_q7s` (load of the stored value); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_fin` (end of a table node enters the next node), `bkP2_caNlt`, `bkP2_l23`, `bkP2_gs`; bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + phase 8 of `get` `bkP2_q8g` (store of the result, next node); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + phase 8 of `set` `bkP2_q8s` (indexed store, next node); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk/stepMem.mm1` + `bkP2_sshape`, dispatchers `bkP2_q7`, `bkP2_q8` (phases 7, 8 by node shape); bk/main compiles. Total stub axioms left: 26
- 2026-12-06 T2: `bk_stepMem` proved (`bk/stepMem.mm1` 0 axioms): phMem unpacked by `bkK_al2ex`, phases `bkP2_q0`..`bkP2_q8`; bk/main compiles. Total stub axioms left (recounted over tracked .mm1): 19 (bk/stepCtl 6, bk/stepOp 2, bk/image 2, x/image 4, x/accept 3, x/main 2)
- 2026-12-06 S4: `bk_imageCell` proved and integrated (`bk/image.mm1` 5/6, open `bk_slotAt`): value side in `bk/dcell.mm1` (`bkS_dcW` every `bk_dcell` value is a word: words via `bkS_encW1/64`, code values below `2^31` via the new monotone prefix sum `bkS_sumLe`/`bkS_bsLe`/`bkS_addrW`; `bkS_dcFun` the cell relation is functional; `bkS_dvW` hence `x_at (bk_DV L D) C` is a word, `mz` when no cell value), byte side in image (`bkI_codeAt`, `bkI_cellByte` via `wr_data` and the patched image, `bkI_le64Rd`); `bkS_fsig0VT`, `bkS_fvalTyCong` also moved to dcell; bk/flow, bk/main, x/main compile. Total stub axioms left: 18
- 2026-12-06 S4: `bk/dcell.mm1` + `bkS_sumSplit` (an index below a prefix sum is a term index plus an offset, by induction) and `bkS_idxCases` (every slot number below `bk_total L` is `bk_idx L j m t q` with the four `bk_E` bounds): step 1 of `bk_slotAt`; bk/main and x/main compile. Total stub axioms left: 18
- 2026-12-06 S4: `bk/image.mm1` + `bkI_padSeq` and 10-octet `bytes_seq` lemmas for every slot shape (`bkI_e2Seq`, `bkI_e3Seq`, `bkI_e4Seq`, `bkI_absSeq`, `bkI_movISeq`, from the Lisp tree generator `iSeq`): part of step 2 of `bk_slotAt`; bk/main and x/main compile. Total stub axioms left: 18
- 2026-12-06 T3: `bk_stepImm` proved and integrated (`bk/stepOp.mm1`, helpers `bkP3_*`: word values of constants / code addresses / table addresses `bkP3_immW`, phase intros and next-slot lemmas for `bk_phImm` / `bk_phBin`, general last-phase `bkP3_fin`; stepOp now imports stepK and stepMem); bk/main compiles. Total stub axioms left: 17 (bk/stepCtl 6, bk/stepOp 1, bk/image 1, x/image 4, x/accept 3, x/main 2)
- 2026-12-06 X1: `xc_prog` proved (x/accept.mm1 1/3); new `x/xiLib.mm1` (C2 lib), `x/xsLib.mm1` (intro lemmas for the fragment, Lisp `xs-pf`), `x/xsGen.mm1` (generated by `wip/X1/tools/gen.py x/xsGen.mm1`: `bk_blockOk` of all 14 blocks for `xs_D BT`, distinct code values, `bk_prog xs_L = fe_xProg`, `xs_srcI` reducing `bk_src` to `bk_dataOk`; `xs_L` copies `xc_L` definitionally). Open: `bk_dataOk` for D8/D7 (needs `a64_pow2 u4 = 16`), then `xc_src8/7`; x/main compiles. Total stub axioms left: 16
- 2026-12-06 T3: `bk_stepBin` proved and integrated: `bk/stepOp.mm1` 0 axioms (helpers `bkP3_*`: `ADD` / `SUB` slot lemmas `bkP3_slAdd`, `bkP3_slSub`, `JRCXZ +18` `bkP3_jrcxz`, `bkP3_arO`, phases `bkP3_b0`..`bkP3_b6`; `eq` inequality by uniqueness of the source subtraction `bkS_fRsub`); bk/main and x/main compile. Total stub axioms left: 15 (bk/stepCtl 6, bk/image 1, x/image 4, x/accept 2, x/main 2)
- 2026-12-06 T3: `bk_stepDead` proved and integrated (`bk/stepCtl.mm1` now imports stepOp; `bk_deadNo` with congruences `bkP4_insP`, `bkP4_emitP`); bk/main compiles. Total stub axioms left: 14 (bk/stepCtl 5, bk/image 1, x/image 4, x/accept 2, x/main 2)
- 2026-12-06 X1: x/accept.mm1 3/3, 0 axioms: `xc_src8`, `xc_src7` proved (`bk_dataOk` of `xs_D8`/`xs_D7` generated in `x/xsGen.mm1`: `a64_pow2 u4 = 16` by `xs_pwV`/`xs_pwS` in `x/xsLib.mm1`, typed entries and cells, distinct handles; `ir_valid` from `fe_xValid` via `xs_prog`). Regenerate with `python3 -I wip/X1/tools/gen.py x/xsGen.mm1`; xsGen compiles in ~10 s, x/accept ~45 s; x/main compiles. Total stub axioms left: 12
- 2026-12-06 X1: `x/xsGen.mm1` + layout facts for x/image (`xs_gl{j}_{m}` = `bk_gl`, `xs_nsp{j}` = `bk_n`, `xs_glen*`); x/image.mm1 not started, plan in wip/X1/NOTES.md; x/main compiles. Total stub axioms left: 12
- 2026-12-06 T3: `bk_stepPad` proved and integrated (`bk_exNop`, padding lemmas `bkP4_nopAt`, `bkP4_nopSh`; next offset in the padding or the next slot's start); bk/main compiles. Total stub axioms left: 13 (bk/stepCtl 4, bk/image 1, x/image 4, x/accept 2, x/main 2)
- 2026-12-06 T3: `bk/stepCtl.mm1` + exit helpers `bkP4_xEnd` (an `exit` argument is a `w1` bit, from `bk_kind`), `bkP4_encW1`, `bkP4_argW1`; bk/main and x/main compile. FROZEN STATEMENT GAP: `bk_stepExit` and `bk_stepBr` load their argument with `MOV r, [xa en x]` (disp32), which needs `~ paLT bk_fs (bk_en L J M T)` at the node (`bkK_xaLt`); `bk_src` gives it at op nodes (`bk_opOk`), table `set` (`bkS_fenTab`) and jumps (`bk_endOk`), not at `exit` / `br` nodes (a non-entry block may have more than 64 parameters). Proposed fix: add `~ paLT bk_fs (bk_en L J M T)` to the `exit` disjunct of `bk_endOk` and to the branch disjunct of `bk_grpOk` (a static check, as for jumps). Total stub axioms left: 11 (bk/stepCtl 4, bk/image 1, x/image 4, x/main 2)
- 2026-12-06 T3: FROZEN DEFINITION STRENGTHENED (approved by the coordinator): `bk/defs.mm1` `bk_endOk` exit disjunct is now `node = ir_exit x /\ (bk_arg x w1 /\ ~ paLT bk_fs (bk_en L J M T))`, `bk_grpOk` branch disjunct is now `(node = ir_br x b c /\ bk_arg x w1) /\ (~ paLT bk_fs (bk_en L J M mz) /\ E. g ...)`. Reason: the `exit` and `br` slots load their argument with a disp32 `MOV r, [xa en x]`, which needs the frame cell below `2^31` (`bkK_xaLt`); nothing bounded `en` at these nodes (non-entry blocks may have more than 64 parameters). Follow-up edits: `bk/table.mm1` `bkL_grpBr` (statement unchanged, proof drops the new conjunct) and `bkL_glenEx` (projection `anr` -> `anrr`); `bk/flow.mm1` `bkS_fgEnd` (one projection, `anr anr` -> `anl (anr anr)`); `bk/stepCtl.mm1` `bkP4_xEnd` now also gives the bound. bk/table, bk/flow, bk/main compile; x/main FAILS in `x/xsLib.mm1:114` (X2's closed `bk_src` check must add the bound). Total stub axioms left: 11 (bk/stepCtl 4, bk/image 1, x/image 4, x/main 2)
- 2026-12-06 X2: x/accept follows T3's `bk_endOk`/`bk_grpOk` frame check: `xs_endExit`/`xs_grpBr` take `~ paLT bk_fs (bk_en ..)` (`xs_nfs1`), generator moved to `wip/X2/tools/gen.py` (`python3 -I wip/X2/tools/gen.py x/xsGen.mm1`); x/accept 0 axioms, x/main compiles
- 2026-12-06 T3: `bk_stepExit` proved and integrated (phases `bkP4_x0`..`bkP4_x2`; `SYSCALL` phase via `bkP4_nextE` (bk_next where an exit is possible), `bk_exSys`, `bk_cfgInj`, the bit moved by `ir_lookCong`, then `bk_exitSrc`); bk/main compiles (x/main waits for X2's closed check). Total stub axioms left: 10 (bk/stepCtl 3, bk/image 1, x/image 4, x/main 2)
- 2026-12-06 S5: `bk_slotAt` proved and integrated (`bk/image.mm1` 6/6, 0 axioms, statements equal to `wip/S3/notes/image.stub.txt`): `bkS_idxCases` gives the node phase, `bkI_insEx` an encoding `e` with `bk_ins` and `bytes_seq e bk_ten` at every phase (`bk_kind` cases, op nodes by the six `bk_opOk` disjuncts; shape lemmas `bkI_wImm/wAdd/wSub/wEq/wGet/wSet/wExit/wBr/wJmp`; intro lemmas `bkI_insXY/insS/insX/insJ/insBr/insI0/insI1/jcI` over local defs mirroring the `bk_ins` bodies; octet lemmas `bkI_s*`; branch targets below the total by `bkI_idxLe`; jump phases by parity `bkI_par`/`bkI_pred`/`bkI_jCases`), `bk_EAt`, then `bkI_slotOct` (slot octets via `wr_data` + `bkI_mByte`); `bkS_fopOk`, `bkS_fk1..6`, `bkS_fokC/fokT/fokE`, `bkS_ftixP/ftix` moved from flow to dcell (flow statements unchanged); bk/main and x/main compile. Total stub axioms left: 9 (bk/stepCtl 3, x/image 4, x/main 2)
- 2026-12-06 T4: `bk_stepBr` proved and integrated (`bk/stepCtl.mm1`, phases `bkP4_b0`..`bkP4_b5`; helpers `bkP4_brK` (a branch node is a group head `T = 0` with a `w1` argument and `en` below `bk_fs`, via `bk_kind` and `bkP4_grpFs`), `bkP4_bit`/`bkP4_bitArg` (a `w1` value is `cz` or `c1`), `bkP4_thenPh`/`bkP4_elsePh` (`bk_brThen`/`bk_brElse` + `bk_enterPh`), `bkP4_phLt` (a slot in a phase is below `bk_total`), `bkP4_addrW`, `bkP4_jmp` (`JMP RCX` into a slot in a phase), `bkP4_insBr`, `bkP4_mkBr`, `bkP4_nextBr`, `bkP4_plusBr`); bk/main compiles. Total stub axioms left: 8 (bk/stepCtl 2, x/image 4, x/main 2)
- 2026-12-06 T4: `bk_stepEntry` proved and integrated (`bk/stepCtl.mm1`: `bk_entryIns` / `bk_entryNoSys`, then `bkP4_ph0`: slot 0 is phase 0 of its node (`bkP4_add0` on the `bk_idx` sum), and phase 0 of every node kind holds for every bank (`bkP4_z0Imm` .. `bkP4_z0Br`; jumps: the copy phases `2i+1`, `2i+2` are nonzero, `bkP4_jz`)); bk/main compiles. Total stub axioms left: 7 (bk/stepCtl 1 `bk_stepJmp`, x/image 4, x/main 2)
- 2026-12-06 T4: `bk_stepJmp` groundwork integrated (still a stub): new `bk/stepJA.mm1` (jump phase-number arithmetic `bkP4_jq*`/`bkP4_js*`/`bkP4_jcell`, all proved; stepCtl imports it first), in `bk/stepCtl.mm1` the phase builders `bkP4_mkJ`/`bkP4_jA`/`bkP4_jB` (family disjuncts behind local defs `bkP4_fA`/`bkP4_fB`), slots `bkP4_insJ`/`bkP4_jc`, argument lemmas `bkP4_argC`/`bkP4_jXa`/`bkP4_jArgX`, phase 0 `bkP4_j0`; remaining phases planned in `wip/T4/NOTES.md`; bk/main compiles. Total stub axioms left: 7 (bk/stepCtl 1 `bk_stepJmp`, x/image 4, x/main 2)
- 2026-12-06 T5: `bk_stepJmp` proved and integrated (`bk/stepCtl.mm1` 0 axioms, statement verbatim): phases `bkP4_j1` (2i+1 load), `bkP4_j2` (2i+2 store to `en + i`, next A at `i+1` or B at 0), `bkP4_j3` (2(n+i)+1 load from `en + i`), `bkP4_j4` (2(n+i)+2 store to `i`), `bkP4_j5` (4n+1 `JMP RCX` via `bkP4_jEnt` = `bk_enterJmp` with the `E. m0` frame eliminated, `bk_enterPh`, `bk_idxBlock`); family dispatchers `bkP4_jFA`/`bkP4_jFB` take the local defs `bkP4_fA`/`bkP4_fB` (index eliminated where no `i` is in the context); helpers `bkP4_jargFun` (`bk_jarg` functional, `bkP4_nthNat`), `bkP4_jxI`/`bkP4_jxR` (witness / rename of the `E. X` that shares its binder with `A. t A. X`), `bkP4_rdEx`/`bkP4_jRd`/`bkP4_jArgE` (every argument has a `bk_jarg` value), `bkP4_jBat` (instance of the B family), `bkP4_jstA`/`bkP4_jstB` (copies after a store), `bkP4_jAB`/`bkP4_jBA`, `bkP4_jca`, `bkP4_ltPlus`, `bkP4_leN`, `bkP4_zLt`; bk/main compiles. Total stub axioms left: 0 (no `axiom` in bk/, x/, a64/)
- 2026-12-06 E1: `xc_e2e8`, `xc_e2e7` proved (x/main.mm1 0 axioms, statements verbatim) via new `x/e2e.mm1` (prefix `xe_`): `xe_world8/7` builds R3.1.1's `fe_xWorld` witness (copy of `few_goalT`) together with `bk_init xc_L xc_D8/7` (entry `1 0 0 0` + world via `xe_entC`/`xe_entry`, the 9 x 16 declared cells as bank cells via `xe_tabs`/`xe_tc`, per-cell lemmas `xe_c*_k`); `xe_fin8/7` composes `bk_refines` output with `fe_xSim8/7` (safety excludes the UB exit branch), `fe_xOut8/7` (fix the bit) and the closed `fes_wRet8`/`fes_wTrap7`; program congruences `xe_*P` give `ir_machine (bk_prog xs_L) = ir_machine fe_xProg`. No host preconditions beyond R3.1.1's world. x/e2e elaborates (~70 s); x/main elaborated with no error/sorry but the integrated run was killed at the end (memory, now ~14 GB with xsImg); compile x/main under `flock build/xmain.lock` with TMO>=1800. Total stub axioms left: 1 (bk/stepCtl `bk_stepJmp`)
- 2026-12-06 X2: x/image.mm1 0 axioms: `xc_wr8/7`, `xc_image8/7` proved from generated `x/xsImg.mm1` (`XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I wip/X2/tools/genimg.py x/xsImg.mm1`: 1274 slot lemmas generic in the budget bits, 162 encoding lemmas, 208 data cells, prefix folds) with hand libraries `x/xsImgLib.mm1`, `x/xsIns.mm1` (X2b), `x/xiImg.mm1` (X2a); `x/xsImg` compiles alone (~5 min, CPU 9), x/main compiled with it before x/e2e.mm1 landed; with x/e2e x/main is OOM-killed by earlyoom (single run peaks ~23 GB RSS), memory not yet reduced. Total stub axioms left (grep over x/, bk/, a64/): 0
- 2026-12-06 X3: x/main memory fixed, statements unchanged, 0 axioms. Cause (mm0-rs, not proof size): an import merge re-pushes every lisp global once per import path and every file env stays alive (x/main held 64.7M copies of each `logic.mm1` global, the `.mmb` Lisp table was 2 GB), and refine keeps hover data (the elaborated subproof) for each in-theorem step (~6 GB for the generated lemmas). Fix: `xs-pf` (x/xsLib.mm1) moves proof spans out of the theorem (`xs-ns`); fewer files above bk/main: `x/xsImgLib.mm1`, `x/xsIns.mm1` appended verbatim to `x/xiImg.mm1`, generated `x/xsImg.mm1` merged into `x/image.mm1`, now generated by `XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I wip/X3/tools/genimg.py x/image.mm1`. `TMO=3000 MC_CPU=7 flock build/xmain.lock ./mc.sh x/main`: COMPILED, peak 17.7 GB, 247 s (r323: 19.5 GB, 255 s); was killed at 28.6 GB. Details and a further lead-side lever (single import chain through e2e) in `wip/X3/NOTES.md`. Total stub axioms left: 0
- 2026-12-07 closing: `r323.mm0` + 34 generated `.mm0` interfaces (`mkmm0.py`, `cmp` in check.sh); generators of `x/xsGen.mm1` / `x/image.mm1` moved from wip to `gen/xsgen.py` / `gen/genimg.py` (regenerated and `cmp`ed by check.sh); check.sh copies `r323.mm0` unconditionally, holds `build/xmain.lock`, compiles on `MC_CPU`, adds the `payload-elf8` control (mm0-c + byte gate); stale stub comments in bk/flow, bk/image and the `bk_dataOk` comment fixed (comments only). `MC_CPU=7 bash check.sh` prints OK (`logs/check.20261207-0425.log`): normal 603 s / 18.1 GB, stripped 557 s / 15.4 GB (loaded machine), 13 controls rejected, xc_elf8/7 = emit.py, exit 0 / 1. First attempt failed on an R3.1.1 elaboration timeout (`fe/runA.mm1:102`) under load. Report `.local/roadmap/reports/R3.2.3.md`. R3.2.3 done
