# Agent S notes (R3.2.3, bk/flow.mm1)

Compile: `cd $W && OVERLAY=wip/S TMO=600 ./mc.sh bk/<module>` (log `logs/last.S.bk_<module>.log`).
Paren checker (read-only): `python3 -I $SCRATCH/r323/S/parens.py wip/S/bk/flow.mm1` (scratch may be gone; trivial to redo).

## Files (wip/S/bk)
- `sSrc.mm1` (compiles): R3.2.2 `bk/src.mm1` renamed (`bkL_`->`bkS_L`, `bkN_`->`bkS_N`, `bks_`->`bkS_s`, `bkd_`->`bkS_d`,
  pub `bk_X` -> plain `bkS_X`). Lists, numerals, lookup, per-node source steps (const/addr/add/sub/eq/br/exit/jmp),
  runIff, reachJump, typed lemmas.
- `sNode0.mm1` (compiles): snapshot of the sum part of sNode (sums from R3.2.2 table.mm1, order helpers bkS_T*).
- `sNode.mm1`: DONE (helper A finished): all 23 statements of `sAx.mm1` block 1 proved verbatim, compiles (3.3 s,
  0.86 GB), no axioms. To switch: delete block 1 from sAx (or the whole sAx once sTab is done) and import sNode.
- `sTab.mm1` (compiles): table cells done (bkS_cellFun, bkS_updSame, bkS_cellOff + bkS_w* helpers). TODO: bkS_srcTable,
  bkS_srcGet, bkS_srcSet (statements in sAx.mm1 block 2; follow sSrc's bkS_snode0 / bkS_snode2 / bkS_score2).
- `sAx.mm1` (compiles): TEMPORARY axioms = statements of sNode/sTab; imports sNode0. Final: flow imports sNode + sTab,
  delete sAx and sNode0 (sNode contains the sNode0 part).
- `flow.mm1` (compiles, imports exec + sAx): exports proved: bk_worldWr, bk_hereWr, bk_hereArg, bk_exitSrc (new
  statement with J bound), bk_brThen, bk_brElse. Still axioms: bk_hereInit, bk_enterPh, bk_advImm, bk_advBin,
  bk_advGet, bk_advSet, bk_enterJmp (new statement with `bk_frame .. m0`).

## Round 2 (after lead integrated into shared bk/; wip/S/bk now holds only flow.mm1)
- Added and compiling: bkS_framePush (+ fpush0/fpushS, local def bkS_fslotP, bkS_ftyShift), bkS_fadv (advance to an
  explicit (M2,T2)), bkS_fadvW (advance to (fwM M T, fwT T); case split T = mz), congruences ftyCongM/N,
  fframeCongM, fhereCongM, fnumCong.
- DONE round 2: bk_advImm (7/13 exports proved). Infrastructure: bkS_fopOk (bk_kind -> opOk), bkS_fokE / bkS_fokC
  (cases of opOk as folded local defs bkS_fk1..6), extractors bkS_fokS{1,64,Addr,Tab,Get,Eq,Add,Sub}, tag
  discrimination bkS_fhd / bkS_fhdEq + Lisp sNumNe, result types bkS_fresC/fresI, bkS_fstepX (+fstepXY), bkS_fadvV
  (advance given value x, type y0 with resTy/val/encoded write), kinds bkS_fimm1/64/A/T.
- DONE: bk_advBin (8/13). Helpers bkS_fbinA/S/E (Lisp sBin), bkS_fbinArgs, bkS_fwordArg, bkS_fvalW64, bkS_fargCong,
  bkS_fRadd/fRsub/fReq (R = source result; uses a64/sem bkM_wrapEq/bkM_wrapCong).
  Trick: ops with argument list `ir_l2 x y` (a class) need a set `a9` (ir_catL2S + sElim) for fopOk/fokE/fadvV.
- NEXT (was): advBin (fokSEq/Add/Sub -> args -> bk_hereArg for va vb; srcAdd/Sub/Eq; relate R to the source result
  (a64_wrap vs word_addAt/subAt, c1/cz vs u1/mz)); advGet (fokSGet; srcGet; x = u is a regular var: fadvV needs
  bound x -> get a bound copy via bkS_Lcp and transport); advSet (effect: fstep with world update, frameKeep via
  bkS_tyKeepS/T + enKeep, worldWr-like for the table cell); enterPh; hereInit; enterJmp.
- (old) Next: opOk extraction (bk_kind -> opOk; per kind: en < fs, const range, arg types; f-tag discrimination), then
  advImm/advBin/advGet via bkS_fadvW (fstep from sSrc srcConst*/Addr/Add/Sub/Eq, sAx srcTable/Get).

## Key tools in flow.mm1 (prefix bkS_f)
- Lisp: sH/sQ (hyp projections), sExps, sApp, sElim (eliminate existentials), sIexs.
- Memory: fkeepHi/fkeepLo (write keeps other cells), fxaKeep, frameWr, frdD (rd congruence), fslot, fltLe, fltFin.
- Source advance: local defs `bkS_fstep` (every state at T steps to k, same outcomes; prove with
  `!! iald z/n/t` + exp^4, see `sBr` do-block) and `bkS_fnext` (srcAt at T + fstep + K = k -> E. s2 srcAt at K).
- Frame: `bkS_frameKeep` (same en + `bkS_ftyImp` folded) ; cong lemmas fhereCongT/fnodeCongT/ftyCongT/fenCongT.
- Block in program: fblockIn; exit outcome exists: fexitEx.

## PITFALL (MM0 disjointness)
Never eliminate (eex/eximd/iald) a variable whose name occurs, even bound, in the context: an existential that stays in
the context (unfolded def body) blocks its own elimination. Keep such facts folded (local defs like bkS_foutSub /
bkS_fstep / bkS_ftyImp, or helper lemmas taking them as the LAST hypothesis, cf. bkS_fexit, bkS_fnext2). Theorem
binders in `(x: set)` are regular: cannot be `iex` witnesses (use `put` + congruence) or `eal` targets.

## Next steps
1. advImm/advBin/advGet/advSet: need a `framePush` lemma (frame at en+1 after writing cell en; index 0 new, index
   j+1 = old j, cell en-1-j unchanged via fxaKeep-like fkeepLo) with a folded shift hypothesis
   (A. N A. Y (pNat N -> ty M T N Y -> ty M' T' (ms N) Y), from bkS_tyOpS/T) and the new type via bkS_tyResS/T.
   Source step via bkS_fstep + sSrc srcConst/Addr/Add/Sub/Eq, sTab srcTable/Get/Set. T = 0 vs T >= 1 case split on
   bk_fwM/bk_fwT (wr_iteT/F). advSet: world update (sTab cell lemmas, distinct handles from bk_dataOk, fkeepHi/Lo).
2. enterPh: bk_kind (table.mm1) cases, bk_size* > 0, looks via bk_hereArg.
3. hereInit: bk_init entry, typed via ir_typedCons/ir_typedEnd, bk_imageCell + bk_dcell for frame/world.
4. enterJmp: v : code S via bk_hereArg at m0; block j2 unique (distinct bv); entry = bk_argv; frame of j2 from jarg reads.
- bk_enterJmp original statement was false (notes/false.txt); the lead adopted the fix.
- Rule note: one `sed` was used on flow.mm1 (axiom -> pub theorem); avoid.
