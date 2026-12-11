# R3.1.2 Progress

Task: `.local/roadmap/tasks/R3.1.2.md`; common rules `.local/roadmap/tasks/M-hello-common.md`.
Report (to write): `.local/roadmap/reports/R3.1.2.md`. Base: copy of R3.1.1 (`fe/`, `stage.py`, `asm.py`, `check.sh`);
R3.1.1 is never edited.

## Current Proof

Run `bash ya-elab/corpus/check.sh --test R3.1.2 R3.1.2-instance` from the repository root. `r312.scm` proves the general milestone; `r311.scm` proves the instance-world milestone. Their `.mm0` files are the models. The notes below describe the original MM1 implementation

## Tools

- `./mc.sh fg/X.mm1`: strict compile on one CPU (`taskset -c 0`), log `build/m/fg_X.log`; fails on any diagnostic/panic
- `python3 -B stage.py stage` restages the 269 pinned producer files (done once)
- R3.1.1 walker for block runs: `fe/runKit.mm1` (`fer-by`), examples `fe/runA..D.mm1`

## Change To The Compiler (bug fix)

R3.1.1's `fe_tmpl` pushed `c1` for `i64.eq` / `i64.eqz`, but their result is an i32, whose word is `v * 2^32`: the
general simulation is false with it (e.g. `i64.eq` then `i32.add`). `fe/defs.mm1` now passes `u100000000` (the i32
`1`) for both widths. `fe_xProg` is unaffected (no 64-bit compare); `fe/xcompile.mm1`, `fe/valid.mm1` still compile.

## Design (frozen: `fg/defs.mm1`)

Headline (to prove, `fg/top.mm1`), with `fe_simAll` = `fe_sim` minus the existence conjunct (general modules may
loop forever, budget is charged on calls only):

```
fe_simGen (M B D Args c w): ws_valid M -> fe_noMem M -> fg_deep M D -> fg_room M B D ->
  fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_entry M Args c w ->
  fe_simAll word_V M (fe_prog M) B Args c
```

Extra hypotheses, all needed:
- `fg_deep M D`: every function body has a certificate whose label contexts have at most `D + 1` entries (static
  label depth `D`; every valid module has some `D`)
- `fg_bnd M`: some set is closed under the reachable-code rules (`fe_sub M` is a set). True for every set `M` (bound
  by the transitive closure of `M`), not derived here: ~150 lines of set theory, deferred for budget
- `fg_room M B D`: `(D + 1) * B < 2^64` (control slots) and `B + cost(f) < 2^64` for every function (64-bit
  pointers of the compiled code; budget-bit index of a call that does not fit)
- `fg_stk params Args`: typed arguments (`fe_entry` alone does not bound an i32 argument)

Relation `fg_rel M B D S d` (WASM state `S`, YAIR configuration `d = fe_cfg C sp fp cp u w`, `u` = WASM used slots):
- root (`fg_root`): no frames/labels/locals, `fp = cp = u = 0`, code `[call 0]` with arguments or `mz` with results,
  operands at the stack table bottom
- function activation (`fg_act`): frame fold `fg_fctx` (frames below, each with the suspended caller: locals,
  label fold, outer operands, typed resume code, frame record), locals `fg_locs` at `fp`, label fold `fg_lctx`
  (each label: types as zf.3 `ws_lok`, outer operands `fg_seg` at its base, record `fg_lrec` at its control slot),
  running code `fg_ct` typed with peak `p`, `bt + p <= fp + #locals + peak(fn)`, operands `fg_seg` at `bt`
- folds carry the world: transfer lemmas (writes above the fold's thresholds keep it) via `foldInduction`
- numeric invariants in frame records: `u <= B`, `fp + cost <= u`, `cpb + D <= (D + 1) * u`; labels `cp < cpb + D`
Mid configurations: `fg_zf` (zero fill pending, ∀ completed world), `fg_cpy` (copy pending), `fg_ar` (return
helper on a label-free activation whose `ws_next` is `ws_return`). `fg_in` = any of the 4; `fg_ok M B D S d` is the
per-configuration obligation (no UB; successors tracked for `S` or `ws_next S`; exits match the successor).

## Module Plan (`fg/`)

| Module | Content | Stub | Status |
|---|---|---|---|
| `defs` | all definitions | - | compiles |
| `ty` | zf.1b typing: values, type lists, typed stacks, `fg_der`/`fg_ct` inversion per tag | `tyStub` | DONE (66; 5 stub statements corrected: `fg_nthNat/nthAt` + `fg_isSeq G`, `fg_nthFn` + `ws_valid M`, `fg_lenWrite` + `pNat I`, `fg_ctPeak` drops `ws_tys A`) |
| `arith` | WASM ops vs 64-bit words of typed values | `arithStub` | DONE (all 21, 0 diag) |
| `run2` | templates per tag, reachable codes, 15 new block-run lemmas (parts run2a..d) | `run2Stub` | DONE; unconditional `fg_blk*` were false (a body may equal a helper code value): run2 proves `fgr_blk*` with shape hypotheses |
| `shape` | valid modules: `fe_sub M` holds only `mz`/pairs, so `fg_blk*` (now with `fg_hyp`) | `shapeStub` | agent K1: all but `fg_subShape` proved; that one needs `fg_bnd` (added to `fg_hyp`) |
| `lay` | agreement/transfer, segments, locals, fold push/pop, numbers (parts layN/S/F/B) | `layStub` | DONE; corrected: `fg_segAgr`/`fg_locsAgr` + `pNat` base, `fg_lctxAgr` + `pNat Cpb B0`, `fg_lctxNum` + typed results |
| `sData` | steps of the data rules (`fg_sC32` ... `fg_sMem`) | `sStub` | agent SD running (on run2Stub/layStub) |
| `sCtl` | `fg_sEnd`, `fg_sBlock`, `fg_sBr`, `fg_sBrIf`, `fg_sRet` | `sStub` | agent SC running |
| `sCall` | `fg_sCall`, `fg_okZf`, `fg_okCpy`, `fg_okAr`, `fg_okEntry` | `sStub` | queued |
| `top` | dispatcher `fg_okRel`, reach invariant, headline `fe_simGen` | - | queued |
| `xre` | `fe_xOut8Gen` / `fe_xOut7Gen` (= R3.1.1 `fe_xOut8/7` text) from `fe_simGen` | - | queued |

Stub statements are frozen: real modules prove them verbatim (same names); stubs are deleted at the end.
`sStub.mm1` holds the step statements of `sData`, `sCtl`, `sCall`; `layStub.mm1` those of `lay`.
A module imports either a stub or the real module, never both. Consumers start on stubs, switch when the real one
compiles.

## Agent Rules

- Edit `.mm1` only with Edit/Write tools (no sed/perl/heredoc/python rewriting); write only your own module(s) and
  `build/<your id>/`; never write outside this work dir; no git state changes; no permission prompts
- Compile with `./mc.sh fg/X.mm1` (one CPU, timeout); final state: 0 diagnostics, no `sorry`, no `axiom`
- Do not change frozen statements; report a false one with a proposed fix
- Private helper prefixes: `fgt_` ty, `fga_` arith, `fgr_` run2, `fgl_` lay, `fgd_` sData, `fgc_` sCtl,
  `fgk_` sCall, `fgo_` top, `fgx_` xre

## Status

- 2026-12-05: work dir set up, staged, `fe/defs.mm1` E64/Z64 fix, `fg/defs.mm1` + 3 stubs compile
- `fg_zf`/`fg_cpy` gained `ws_isSet S /\ ws_live S` (the ∀-world form alone does not show `S` is a live set)
- `mc.sh` picks a CPU per module name (all on CPU 0 made heavy imported proofs time out)
- Usage-limit cut-off hit all agents; resumed ty (K1), run2 (K3: parts run2a..d), lay (K4: parts layB/F/N/S)
- Subset plan if usage runs out: check.sh over the fully proved kits (ty, arith, run2, lay); steps + headline stay
  stubbed and are listed as missing

## Resume State (2026-12-05, usage stop)

Finished, 0 diag, no axiom: `fg/defs`, `fg/ty`, `fg/arith`, `fg/run2` (+ run2a..d), `fg/lay` (+ layN/S/F/B).
Corrected frozen statements are proved under their frozen names (aliases at the end of `ty.mm1` / `lay.mm1`); the
stubs carry the corrected text.

In progress when stopped (check each file's `axiom` lines; temporary axioms = unproved):
- `fg/shape.mm1`: all but `fg_subShape` proved; `fg_subShape` needs the invariant induction inside the closed set
  given by `fg_bnd` (rest of a derived code is derived, block bodies derived, `fe_brCode` rests derived or `mz`)
- `fg/sData*.mm1`: data steps, started on stubs (switch imports to `run2.mm1`, `lay.mm1`, `shapeStub.mm1`)
- `fg/sCtl*.mm1`: control steps, just started

Not started: `sCall` (call, `fg_okZf`, `fg_okCpy`, `fg_okAr`, `fg_okEntry`), `top` (`fg_okRel` dispatcher by
`fg_ctShape`, reach invariant {entry} ∪ {d | ∃ reachable S, fg_in S d} with `fe_reachInv`, headline `fe_simGen`),
`xre` (`fe_xOut8Gen`/`fe_xOut7Gen` via `fe_simGen` + WASM determinism + `fg_deep ws_xMod 1` from the 8-row
certificate `ws_xD`), `r312.mm1`, `check.sh` (adapt R3.1.1's: closure, 23-axiom gate, controls incl. reverting the
E64/Z64 fix), report `.local/roadmap/reports/R3.1.2.md`.

Next steps, in order: finish shape, sData, sCtl; write sCall; top; xre; check.sh; independent review that frozen
statements were only strengthened as listed (fg_nthNat/nthAt/nthFn/lenWrite/ctPeak, fg_segAgr/locsAgr/lctxAgr/
lctxNum, fg_blk* + fg_hyp, fg_hyp + fg_bnd) and no axiom beyond the basis remains.

Rule slips by agents (content unaffected, reported): heredoc appends to `ty.mm1`/`arith.mm1`, `sed` on `run2a.mm1`,
`layB.mm1`, and by the lead on `fg/defs.mm1` (mechanical renames, early).
- sCtl (stopped): `fg/sCtl.mm1` compiles; the 5 targets are temporary axioms. Helpers proved: fgc_inCong,
  fgc_goEx, fgc_goJ, fgc_okGo, fgc_relE, fgc_codeNe/codeOf/rootNo. Agent's next steps: a def `fgc_act` holding the 13
  activation conjuncts + `fgc_actCong` + `fgc_relI` repack; BrIf core (fg_ctBrIf, fg_segPop, fe_rBrIfZ/Nz,
  fg_tmplBrIf, unfold ws_cBrIf with ws_ifT/F), then Block, End, Ret, Br
- sData (stopped): `fg/sData.mm1` compiles (imports ty, arith, run2, shapeStub, lay, ../fe/valid.mm1). The 10
  targets are temporary axioms, plus helper axioms `fgd_relI`, `fgd_actI` (introduce fg_rel / fg_act; drafts did not
  elaborate). Proved: fgd_ok1 (fg_ok from one stack update + jump tracked by fg_rel of ws_next), fgd_lift (unpack
  fg_rel for non-call code, root excluded), congruences, fgd_upEx/goEx/goJ. Missing: push / replace-top rebuild lemma
  (agreement transfer + sp + 1 <= B bound), then the 10 instruction proofs. sCtl and sData both need the same
  "repack fg_rel/fg_act" lemma: write it once (shared module) before resuming either
- shape DONE: `fg/shape.mm1` 0 diag, no axiom (uses `fg_bnd`; 4 `local def`s fgs_dc/k/i0/inv for the invariant).
  sData/sCtl should switch `shapeStub.mm1` -> `shape.mm1`
- Proved and axiom-free now: defs, ty, arith, run2, lay, shape. Not yet: sData, sCtl (targets are temporary
  axioms), sCall, top, xre, check.sh, report
- rebuild (narrow follow-up): `fg/rebuild.mm1` (imports defs only) 0 diag, no axiom. `fg_actI` PROVED (set
  witnesses fn cb g z bt p as bound binders); `fgd_actI` axiom removed from sData. `fg_relI` NOT proved:
  `fgd_relI` stays a temporary axiom in sData. Blocker: fp cp u w occur both in the configuration argument and as
  fg_rel's existential witnesses; fix = fresh copies + `x = v` elimination for all 11 witnesses, starting from the
  proved all-set-variable intro `fgb_relI0` and congruences fgb_cfgC/cfgSp/regsCong/actC/actK/actSp
- sData imports rebuild.mm1; compiles (temporary axioms: fgd_relI + the 10 step statements)
- Cleanup: sData's fgd_relI0 and congruences duplicate rebuild's fgb_ versions; drop the sData copies
- Resumed: sData agent (rebuild.mm1 + sData*: fg_relI, cleanup, shape import, push lemma, 10 data steps); sCtl agent (sCtl* on rebuild/shape)
- fg_relI PROVED in rebuild.mm1 (config as class d with d = fe_cfg ... hypothesis); fgd_relI + sData duplicates removed; sData on shape.mm1. Next: push/replace-top rebuild lemma, then 10 data steps
- fg_sBrIf PROVED (fg/sCtlA.mm1, on shape + rebuild). sCtl.mm1 imports sCtlA; temporary axioms fg_sEnd/Block/Br/Ret. sCtlA helpers: fgc_relE, fgc_rootNo, fgc_okGo, fgc_num, fgc_actI/actIP, fgc_relI (disjointness wrappers), fgc_hasCfg/cfgSet
- fg_sC32, fg_sC64, fg_sSize PROVED (sData). rebuild.mm1 gained fgb_push (rebuild fg_rel after a push write), fgb_pushW, fgb_ltR, fgb_noCtl. sData helpers: fgd_ok1, fgd_frame, fgd_tbW64, fgd_okPush, fgd_lift, lisp fgd-pushPf. Next: Get, Add/Sub, Eq/Eqz, Set, Mem

## Stop State (usage cap)
- Axiom-free, 0 diag: defs, ty, arith, run2(a-d), lay(N/S/F/B), shape, rebuild, sCtlA
- Proved steps: fg_sC32, fg_sC64, fg_sSize (sData), fg_sBrIf (sCtlA). Temporary axioms: other 7 data steps in
  sData (check `grep ^axiom fg/sData*.mm1`), fg_sEnd/Block/Br/Ret in sCtl.mm1
- Draft fg/sCtlB.mm1 (Block, not imported): 1 error — needs a fgc_relI variant taking the label list as a term
  (as fgc_actIX). Not started: sCall, top, xre, check.sh, report
- Final sData: PROVED fg_sC32, fg_sC64, fg_sSize, fg_sGet, fg_sMem; temporary axioms fg_sAdd, fg_sSub, fg_sEq, fg_sEqz, fg_sSet. rebuild adds fg_relIV, fgb_close, fgb_pushV (no axioms). Both compile, 0 diag
- Last resume: nothing new proved. fg_sSet draft parked as unevaluated lisp `fgd-setDraft` in sData (misplaced fgd_ok1 hypothesis); helpers fgd_lcN, fgd_setRun added. Temporary axioms: fg_sSet, fg_sAdd, fg_sSub, fg_sEq, fg_sEqz. sData/rebuild compile 0 diag
- fg_sSet PROVED (sData; draft fixed: two misplaced parens). rebuild adds fgb_close2 (stack top may mention bt)
- fg_sAdd PROVED (sData; binary generator fgd-binPf). rebuild adds fgb_pushV2
- fg_sSub PROVED (sData). Remaining temporary axioms: fg_sEq, fg_sEqz
- fg_sEq PROVED (sData; generator fgd-eqPf, split on operand equality)
- fg_sEqz PROVED (sData; generator fgd-eqzPf). sData complete: all 10 steps proved, no axioms/sorry; sData and rebuild 0 diag
- fg_sBrIf (sCtlA) and fg_sBlock (sCtlB) PROVED; sCtl.mm1 (imports sCtlB -> sCtlA) 0 diag; temporary axioms left: fg_sEnd, fg_sBr, fg_sRet
- Draft fg/sCtlC.mm1 (unimported, 0 diag): fg_sEnd root case fgc_endRoot + label case fgc_endLbl done; missing frame case (fgc_frameTop, fgc_endFrm, fgc_okGoS) and the fg_sEnd wrapper
- STOP (90% weekly): proved steps 12/20 (10 data + br_if + block/loop). Temporary axioms: fg_sEnd, fg_sBr, fg_sRet (sCtl.mm1). Not started: sCall, top, xre, check.sh, report
- 2026-12-06 sCall (agent SK): skeleton `fg/sCall.mm1` (imports sData) compiles, 0 diag; the 5 targets fg_sCall, fg_okZf, fg_okCpy, fg_okAr, fg_okEntry are temporary axioms. Order: okEntry, okAr, okZf, okCpy, sCall
- 2026-12-06 SC2: fg_sEnd PROVED (fg/sCtlC.mm1: frame case fgc_endFrm via fgc_frameTop, fgc_arI/arI0 (intro fg_ar), fgc_okGoS). sCtl.mm1 imports sCtlC; 0 diag; temporary axioms left: fg_sBr, fg_sRet
- 2026-12-06 SK: fg_okEntry PROVED (fg/sCallA.mm1: set-var world renaming fgk_worldW/segW via ax_6, root intro fgk_relRoot, fgk_stackSeg, fgk_imgSet). sCall.mm1 imports sCallA; temporary axioms left: fg_sCall, fg_okZf, fg_okCpy, fg_okAr
- 2026-12-06 SC2: fg_sRet PROVED (fg/sCtlD.mm1: fgc_retFrm, fgc_retLbl; fgc_appAss = ws_app associativity). sCtl.mm1 imports sCtlD; 0 diag; temporary axiom left: fg_sBr
- 2026-12-06 SC2: fg_sBr partial (fg/sCtlE.mm1, unimported, 0 diag): label-type invariant fgc_lctxTys/fgc_ltysNth, cases fgc_brFrm (frame), fgc_brLoop (br 0 at loop), fgc_brUp (br d+1) proved; missing fgc_brBlk (br 0 at block: copy helper, fg_cpy target) and the fg_sBr wrapper
- 2026-12-06 SK: fg_okAr PROVED (fg/sCallB.mm1: fgk_cpyI pending-copy intro, fgk_okRet generic return obligation; fg/sCallC.mm1: fgk_arRoot / fgk_arFrm / fgk_frmPost cases, fgk_relAct). sCall.mm1 imports sCallC; temporary axioms left: fg_sCall, fg_okZf, fg_okCpy
- 2026-12-06 SC2: fg_sBr PROVED (fg/sCtlE.mm1: fgc_brFrm, fgc_brLoop, fgc_brBlk (+ fgc_brBlkE, fgc_cpyI0: copy helper target), fgc_brUp; label types are type lists fgc_lctxTys). sCtl DONE: fg/sCtl.mm1 imports sCtlE -> D -> C -> B -> A; all 5 targets (End, Block, Br, BrIf, Ret) proved verbatim, no axiom/sorry in fg/sCtl*.mm1; MC_CPU=3 ./mc.sh fg/sCtl.mm1 -> rc=0, 0 diag
- 2026-12-06 SC2 (top): skeleton fg/top.mm1 (imports sCall.mm1 + sCtl.mm1) compiles 0 diag; fg_okRel, fe_simGen temporary axioms
- 2026-12-06 SC2 (top): fg_okRel PROVED (fg/topA.mm1: fgc_relE + fg_ctShape, 21 instruction cases + root call/end); top.mm1 imports topA, 0 diag; temporary axiom left: fe_simGen
- 2026-12-06 SC2 (top): fe_simGen PROVED (fg/topB.mm1: fgo_okIn, fgo_inLive, fgo_stepIn, congruences; fg/topC.mm1: fgo_entryRel, fgo_trap/ret/trapBoot, reach invariant def fgo_inv (guarded by the headline hypotheses fgo_ctx) + fgo_invCl, fgo_sim). top.mm1 (imports topC -> topB -> topA) proves fg_okRel and fe_simGen verbatim, no axiom in top*.mm1; MC_CPU=3 ./mc.sh fg/top.mm1 -> rc=0, 0 diag. Remaining temporary axioms reachable from top: fg_sCall, fg_okCpy (fg/sCall.mm1, agent SK)
- 2026-12-06 SK: fg_okZf PROVED (fg/sCallD.mm1 window/world lemmas, fgk_relCode; fg/sCallE.mm1: zero-filled world exists by induction fgk_zwAll, fgk_zfI intro, fgk_zf0/zf1 cases). Temporary axioms left: fg_sCall, fg_okCpy
- 2026-12-06 SK: fg_okCpy PROVED (fg/sCallF.mm1: copied world exists by induction fgk_cwAll, window specialization/renaming fgk_cSpec/cCbv via `get`, cases fgk_cp0/cp1). sCall.mm1 imports sCallF; temporary axiom left: fg_sCall
- 2026-12-06 SK: fg_sCall in progress in fg/sCallG.mm1 (unimported draft, 0 diag): fgk_callNext (WASM successor), fgk_okBud (budget exit), fgk_ex6/wUp6/okUp6 (six frame-record writes), fgk_callAct (callee activation in the zero-filled world). Missing: frame record cells into e, fok (root/caller), 64-bit and budget arithmetic, the zf assembly, the two case wrappers
- 2026-12-06 SK: sCallG adds fgk_frecE (frame record survives the zero fill), fgk_deepFn, fgk_fitCore (whole fit-case obligation from the run, given a `hpush` schema for the pushed frame context and the argument segment). Missing for fg_sCall: template/number facts, hpush for root and caller cases, the no-fit case, the wrapper
- 2026-12-06 SC2 (xre): fe_xOut8Gen, fe_xOut7Gen PROVED (fg/xreA..C.mm1 + fg/xre.mm1): from fe_simGen with fg_deep ws_xMod 1 (certificate ws_xD, rows capped at 2 labels), fg_room for budgets 8/7, fg_bnd (closed set fex_KC), typed argument; WASM determinism of terminal states (fgx_det via ws_iter); program congruences fe_prog ws_xMod = fe_xProg through the YAIR semantics. Text equals R3.1.1's fe_xOut8/7. MC_CPU=3 ./mc.sh fg/xre.mm1 -> 0 diag
- 2026-12-06 SC2 (close-out): r312.mm1 (imports fg/top + fg/xre), check.sh/gate.py/controls.json adapted (interfaces regenerated from .mm1 incl. temporary axioms, closure fe+fg, basis lists temporary axioms and fails, 6 mm0-c controls + semantic control: R3.1.1 eq/eqz templates break fg/run2.mm1); stub files deleted (none imported); fe/defs.mm0 + fg/*.mm0 regenerated. Report draft .local/roadmap/reports/R3.1.2.md
- 2026-12-06 SC2: check.sh replay: all stages pass (compile normal 160 MB / stripped 6 MB, mm0-c accepts, closure 190/54 own no stub, 6 controls + semantic control rejected); ends FAIL listing only axiom fg_sCall (SK). Log: scratchpad check2.log
- 2026-12-06 SK: fg/sCallH.mm1 (draft, 0 diag): fgk_agr6, fgk_frP, fgk_pushA (frame push for a call from an activation, incl. the caller fok). Next: fgk_pushR (root), number facts, no-fit case, case lemmas, fg_sCall wrapper
- 2026-12-06 SK: fgk_pushR (root push) done; fg/sCallI.mm1 (0 diag): fgk_fitIff, fgk_cpBound, fgk_cpRoot. Next: act/root case lemmas + fg_sCall wrapper
- 2026-12-06 SK: fg/sCallI.mm1: fgk_sCallAct PROVED (call from an activation, fit and budget cases). Next: fgk_sCallRoot, fg_sCall wrapper
- 2026-12-06 SK: fgk_sCallRoot PROVED (sCallI). Next: fg_sCall wrapper (fgc_relE + ctCall unpack)
- 2026-12-06 SK: fg_sCall PROVED (fg/sCall.mm1 wrapper over fgk_sCallRoot / fgk_sCallAct in sCallI). sCall module COMPLETE: fg_sCall, fg_okZf, fg_okCpy, fg_okAr, fg_okEntry proved verbatim (checked against sStub text at 84c1856), no axiom/sorry in fg/sCall*.mm1; `MC_CPU=7 ./mc.sh fg/sCall.mm1` -> rc=0 0 diag; fg/top.mm1 rc=0 0 diag. Chain: sCall -> sCallI -> H -> G -> F -> E -> D -> C -> B -> A -> sData + sCtlC. Rule slip: one python string-replace edit on fg/sCallB.mm1 (helper insertion, content unaffected)
- 2026-12-06 B1: fg/bnd.mm1 (144 lines, 0 diag, no axiom/sorry): `fg_bnd` discharged. The rules need more than sub-terms (`br`/`br_if` successors build new `fe_brCode` lists), so the closed set is built generically: stages X0 = a set bounding the roots (constants, plus bodies indexed inside the union-of-union of the function table, or `fe_set (ws_body mz)` off the table), X(n+1) = Xn plus its successors (four replacements joined by pairing/union), `foldVal` over omega, one more replacement + union + separation. Hypothesis needed: the function table must be a set (for a proper class the roots can form a proper class). Proved `fg_bndSet` (`ws_isSet M -> fg_bnd M`), `fg_bndAll` (`ws_valid M -> fg_bnd M`), `fe_simGen2` (= `fe_simGen` without `fg_bnd`). `MC_CPU=5 ./mc.sh fg/bnd.mm1` -> rc=0 0 diag
- 2026-12-06 B1: r312.mm1 imports fg/bnd.mm1; control `bndAll_drops_valid` added; `MC_CPU=5 bash check.sh` -> OK (fg/bnd.mm0, r312.mm0 regenerated)
- 2026-12-08 R3.4b-F1: `call` lowers the budget to a compare: handle 8 is a word64 table whose cell 0 holds `B`, deny iff `B <u u + C` (`ir_fLtU64`), `Cm`/`fe_costM1` dropped; `fe_bits` replaced by `fe_budget`; `fe_simGen`/`fe_simGen2` statements unchanged; `bash check.sh` -> OK
- 2026-12-08 R3.4b-F2: `fe_termGen` PROVED (fg/term.mm1 over termRk/termA/termB): a terminating WASM run reaches a YAIR exit with the matching bit. `fg_ok` now carries a phase rank (`fg_rk`, `fg_dn`) on same-state jumps; `fgc_okGoS` / `fgk_okUp` take the decrease, 7 call sites supply it. gate.py keeps multi-line docs; check.sh also compiles r311.mm1; 3 `termGen_*` controls; `bash check.sh` -> OK
