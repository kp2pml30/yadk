# X3 notes (x/main memory)

## Diagnosis
- Proofs are not the cost: the whole proof stream of x/xsImg was ~16 MB. Two mm0-rs behaviours dominate
- Import paths: merging an import pushes `StmtTrace::Global` for every lisp global once per *import path*
  (`EnvMergeIter::next`, src/elab/environment.rs), and every file's env stays alive in the VFS. R0.2b's `logic.mm1`
  globals (`fresh`, `verb`, `foldl`, `refine-extra-args`) sat 64.7M times in x/main's trace (32.5M in x/xsImg);
  the `.mmb` `Lisp` table of a layout-only xsImg was 2.08 GB of the 2.10 GB file. Memory ~ 16-21 B per entry over all
  envs, and the final export walks the root's trace again (+4-6 GB at the end)
- Hover data: refine stores `ObjectKind::proof(head)` (the elaborated subproof) for each step whose span lies in the
  current theorem (src/elab/refine.rs `insert_if(sp2, ..)`); for the 5.8k generated lemmas that was ~6 GB
- `-s` only drops the index (incl. the Lisp table), so it hides the export spike but not the elaboration cost

## Fix
- `xs-pf` (x/xsLib.mm1) re-spans the proof atoms to xsLib (`xs-ns`): no hover data kept for generated proofs
- Fewer files in the import chain below x/main: x/xsImgLib.mm1 and x/xsIns.mm1 merged verbatim into x/xiImg.mm1,
  x/xsImg.mm1 merged into the generated x/image.mm1 (imports `xiImg.mm1`, `xsGen.mm1` only)
- Generate: `XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I wip/X3/tools/genimg.py x/image.mm1` (from work/R3.2.3)

## Numbers (CPU 7, idle machine, `wip/X3/mrun.sh`, cap 22G)
- before: x/main killed (28.6 GB at 324 s); x/xsImg alone > 22 GB
- after: x/main 17.7 GB / 249 s; r323 19.5 GB / 255 s

## Next lever (outside X3 files)
- x/main imports image and e2e (two ~54M-path subtrees), r323 copies that again. With `accept.mm1` importing
  `elf.mm1 xsGen.mm1`, `xiImg.mm1` importing `e2e.mm1`, `main.mm1` importing only `image.mm1`, the root trace
  halves (cost model 725M -> 617M entries, root 109M -> 55M): expect a few GB less at the export
- bk/run.mm1's three-way import (and R0.2b's diamonds) set the ~53M-path floor of every file above bk/main

## Tools
- `wip/X3/mrun.sh`: serialized (`flock build/xmain.lock`), capped (systemd scope 22G) run with an RSS timeline
- `wip/X3/mc2.sh`: mc.sh that keeps the `.mmb` in wip/X3/out
- `tools/mmbsize.py` (proof bytes per statement), `tools/lispsize.py` (Lisp-table bytes per global),
  `tools/paths.py` / `tools/cost.py` (import-path counts and trace-entry estimate; run on a staged tree copy,
  `OVR=` simulates other import lists)
- `old/`: the pre-merge x files, for reference only
