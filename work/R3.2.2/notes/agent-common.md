# Common rules for R3.2.2 proof agents

Repo root: /home/kp2pml30/work/personal/ya/yadk. Task dir: .local/work/R3.2.2 (call it W).

1. Your job: replace every `axiom` stub in your assigned file with a `theorem ... = proof;` (or `pub theorem`) whose
   statement is byte-identical to the stub (same name, binders, hypotheses, conclusion). You may add helper theorems
   and local defs (`local def`, lisp `do` blocks) above their use. Never change a stub statement; if one is false or
   unprovable as stated, stop working on it, keep the axiom, and report the exact reason (counterexample) in your final
   message.
2. Edit `.mm1` files only with the Edit / Write tools. Never use sed, perl, awk or Python string replacement on them.
3. Write only inside your workspace W/wip/<you>/ (your file lives there; scratch notes in W/wip/<you>/notes/). Never
   write elsewhere in the repo, never to bare /tmp, $HOME or .claude/. No sudo, no git commands that change state.
   Never trigger a permission prompt: if something needs approval, skip it and say so.
4. Compile: `cd W && OVERLAY=wip/<you> ./mc.sh <module>` (e.g. `OVERLAY=wip/S ./mc.sh bk/src`). It compiles strictly
   (`-W`, warnings are errors) in a private copy; the full log is in W/build/last.<you>.<module>.log. Tee long output
   to files under your workspace; never bare tail.
5. Definitions you prove about: W/a64/model.mm1 (target model), W/bk/defs.mm1 (compiler). Read them first. Do not edit
   them; if a definition is wrong, report it.
6. Libraries (all importable, already imported transitively; grep their .mm1 for lemma names):
   - core: work/R3.2.2/stage/R2.3.2b/yair/ (irDefs, irData, irWalk, irSem, irTsem, irTyping, irCat) — `ir_*`, `sem_*`
     lemmas, e.g. ir_stepOp/ir_stepArg/ir_stepKOp/ir_stepBr/ir_outUnfold/ir_denRun/ir_machineRun in irSem.scm
   - words: .local/work/R1.1.1/ (concrete/concrete.mm1 `word_W64`, `word_Num64`, `word_Add64`..., arith/rem.mm1)
   - amd64/ELF: .local/work/R2.1.1/ (cpu/decode, cpu/host, cpu/bank, machine, loader); writer .local/work/R3.3.1/writer/
   - bytes: .local/work/R1.2.1/bytes/; naturals: .local/work/R0.2c/ (pAdd, paLT, Tb0/Tb1, gd0/gd1, ordinal lemmas);
     ZF basis and folds: .local/work/R0.2b/library/ (foldVal, foldZero, foldSucc, foldSuccEq, foldInduction ...)
   - earlier proofs in this style worth copying from: .local/work/R3.2.1/lower/*.mm1, .local/work/M-hello.1/compose/,
     .local/work/R3.3.1/writer/*.mm1, work/R3.1.1/stage/R2.3.2b/yair/sumDen.scm
   Note the staged tree remaps R1.1.1's yair to R2.3.2b's; use the staged copy only through ./mc.sh.
7. MM1 gotchas from earlier tasks: the DV check rejects eliminating a variable that occurs even bound in the context
   (wrap existential conclusions in `local def`s); `foldZero`/`foldSucc` take bound variables only; doc comments
   (`--|`) must be one line each.
8. When done, the file must compile with no `axiom` and no `sorry` left. Final message (<= 15 lines): which stubs are
   proven, which are not and why, helper lemmas worth exporting, line count.
