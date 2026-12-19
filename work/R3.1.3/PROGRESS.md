# R3.1.3-P1 Progress

Brief: `.local/roadmap/tasks/R3.1.3-P1.md`. Stages the R2.3.2b core read-only; only `irDefs`, `irCat`, `irTsem` are
overridden by `yair/` copies with appended catalog disjuncts.
Source: the committed `.scm` files of `yair/verified`'s closure, transpiled once from the `.mm1` at `2e9842bb916d`; the
staged files R2.3.3 has up to import paths, with the same imports, are its, the rest of `stage/` the base's and R1.1.1's
(`canon.txt`, historical: it names the `.mm1` deleted since). Gate: `ya-elab/corpus/check.sh --test R3.1.3`, with the spec
controls of the old `controls.py` in `ya-elab/corpus/R3.1.3.controls`, and its check that every R2.3.2b statement is
kept (`keeps`: only `ir_opTy`, `ir_opG`, `ir_opR` grow, by appended disjuncts).

## Design

- Tags: `ltu64` stays the R2.3.2b `ir_fLtU64` (tag 11, the only compare); `trunc8` tag 12, `shr32` tag 13, `shl32` tag 14
- `trunc8`: R2.3.3 semantics (octet 0 through `wByte`)
- `shr32` / `shl32`: `(bv 64) -> (bv 64)`, total; result by value through `wNum`:
  `shr32`: `word_div l 2^32 k`; `shl32`: `paRem (l * 2^32) 2^64 k`
- Stack encoding of an i32 `v` (R3.1.2 `fe_l32`): `pMul v u100000000`

## Log

- 2026-12-09: read brief, plan, R2.3.3/R2.3.2b reports and sources; created work dir
- 2026-12-09: `stage.py` stages 175 R2.3.2b producer files (pinned), overrides `irDefs`/`irCat`/`irTsem`; baseline
  compile of the staged closure OK (1.7 s)
- 2026-12-09: catalog extended (tags 12/13/14), `ir_ty*`, `ir_sem*`, `ir_gate*` for trunc8/shr32/shl32 proved; whole
  R2.3.2b closure recompiles clean on the overrides
- 2026-12-09: `wordConv.mm1`: arithmetic (2^32*2^32=2^64, quotient uniqueness, bounds), shr32/shl32 value + totality laws, decode/trunc/re-encode/exact-add/compare laws with closed instances; compiles clean
- 2026-12-09: closed example `conv_*` (shr32/trunc8/zext8/shl32/ltu64 on 257*2^32) validated and evaluated in word_V; R2.3.3 `cmp_*` example ported; `verified.mm1` root compiles clean
- 2026-12-09: review fixes: value laws take `pNat`/bound as antecedents; `word_shl255` through `zext8`; example now `0x201*2^32` with an exact `eq64` check so wrong lane/shift/decode exits 0; stale `.mm0` fails the replay; `check.sh` OK (49 controls)

# R3.1.3-P2 Progress

Brief: `.local/roadmap/tasks/R3.1.3-P2.md`. `stagefe.py` stages R2.2-zf.1b and R3.1.2's `fe/` on the R3.1.3 core;
`fe/{defs,accept,valid,xcompile}` override R3.1.2's.

- 2026-12-09: `stagefe.py` (221 files pinned in `stagefe.sha256`); legacy `fe/xsim.mm1` compiles on the R3.1.3 core
  after `fev_opTyP` gains the 3 new catalog disjuncts (37 s)
- 2026-12-09: templates `fe_tLoad`/`fe_tStore` (asm.py checked), dispatch, `fe_compile` on validity alone; `fe/valid.mm1`
  types them (unconditional, `fe_lit` default literals); legacy `xsim`/`xworld` replay against the copy
- 2026-12-09: `fe/mem.mm1`: heap contract defs, word_V one-octet laws (offset 0, byte 0, span), op lemmas
  shr/shl/zext/trunc/mem/load8, store content/existence/inversion (`fem_effRSt`)
- 2026-12-09: `fe/memRun.mm1`: walker extended with `store8` (`fem_wStore`, own `fem-step` counting `fe_st`);
  load hit/miss and store hit/miss block runs proved
- 2026-12-09: `fe/memFacts.mm1`: after a store the octet is at its address (`fe_stHb`, 257 -> 1 `fe_stReload`), other
  octets unchanged (`fe_stAway`), heap shape kept (`fe_stHeap`), tables unchanged; table writes keep the heap
- 2026-12-09: `fe/memWorld.mm1`: initial heap constructor (`fem_initEx`), closed witnesses `fe_xMemWorld` (ws_xMod with
  tables and entry) and `fe_nfWorld` (non-fitting module, boot traps); root `p2.mm1` with the legacy milestone;
  `check.sh` extended (P2 strict normal/stripped, mm0-c, basis, 19 controls): OK

- 2026-12-10 P3a: `fg_pagesNat` derives page-count naturality from the validator's upper bound, without an additional premise. `fg_ctLoad` / `fg_ctStore` recover the typed offset and continuation; `fgm_hrStore` relates the post-store heap to `ws_store1`, including untouched addresses
- 2026-12-10 P3a: `fgd_cLoad` elaborated without a diagnostic in `logs/a-data2.log`. The hit uses the related byte as a fresh value witness for the stack update; the miss matches exit 1 to `ws_bounds` with the old memory
- 2026-12-10 P3a: `fgd_cStore` closes both arms and `fgd_cMem` dispatches without an assumption. Strict CPU-6 `p3.mm1` compile exited 0 without warnings or errors (46.147 s; peak RSS 6,734,968 KiB; `logs/a-p3-final.log`)

## P3b Replay

- 2026-12-10 P3b: `logs/b-2.log` elaborates the call/return heap transport, both safety headlines, ranked termination and `fe_xMemOut8Gen` (inhabited budget-8 replay). Strict compile exits 1 solely on `fgd_cMem`; no P3b diagnostics
- 2026-12-10 P3b: `logs/b-4.log` elaborates `fgxm_valid`, `fgxm_deep`, `fgxm_world`, the 10-edge source trace, and `fgxm_exit` via `fe_termGen`. The exit theorem has no premises. Only P3a's then-missing `fgd_cStore` prevents strict acceptance
- 2026-12-10 P3b: `logs/b-source.log` verifies `fgxm_trace` and its stale-heap return control independently (`-W -s` and stock `mm0-c`, exit 0)
- 2026-12-10 P3b: after P3a's store proof landed, `logs/b-6.log` records the full `p3.mm1` strict normal compile, exit 0, no warnings; 3 sorts, 1,211 terms/definitions and 5,581 axioms/theorems
- 2026-12-10 P3b: full `MC_CPU=7 bash check.sh` prints `OK`; normal/stripped P3 certificates accepted by stock `mm0-c`, all 7 mutations rejected on both. Full P1–P3 gate 167.936 s, 6,735,300 KiB peak RSS (`logs/b-gate-3.log`)

## P3c Review Findings

- 2026-12-10 P3c: isolated staging regressions reproduced silent repair in both stages, acceptance of a retired output, and unchecked transitive imports in both root formats (`logs/c-stage-red.log`); the staged-set and closure checks reject all 5 cases (`logs/c-stage-green.log`)
- 2026-12-10 P3c: `controls3.py` pins the bodies of `fg_hr` and `fe_hinit`; the P3b normal and stripped certificates rejected all 3 new mutations at the intended definitions (exit 255, `logs/c-controls-green.log`). P3b's handoff now records the stronger host premise
- 2026-12-10 P3c: `fg2_trace` traps on the caller's reload-dependent bounds check; stale and swapped stores give normal returns from the same continuation. `fg2_exit` constructs a compiled bit-1 exit. The integrated strict normal compile passed (47.246 s, peak RSS 7,305,052 KiB) and stock `mm0-c` accepted the joined spec
- 2026-12-10 P3c: review confirmed 229/226 paths in the actual proof/interface closures and 335 matching staged outputs. Added a regression for trailing import comments; full final CPU-6 `check.sh` printed `OK` in 216.686 s, peak RSS 7,305,124 KiB. Both certificates accepted the original and rejected all 11 P3 mutations (`logs/c-gate-final.log`)

## P4 Packed Data And Native Templates

- 2026-12-10 P4: First gate is `p4frame.mm{1,0}` on CPU 6. The witness must update native **file offset** `x_offset A`, not virtual address `A`; the old `a64_wr` writes 8 octets and cannot serve for the last heap byte. Staging uses `stagebe/` with shared P1–P3 imports. No native refinement or P4 certificate is established at kickoff
- 2026-12-10 P4: First layout gate passed (`logs/p4-frame-{elab2,stripped,replay}.log`). `p4_heapBase`, `p4_lastStore`, `p4_lastFetch` certify the constructed final byte and the entire fetchable prefix, including every table lane and instruction. The isolated certificates passed stock `mm0-c`; proceed with packed bytes, not cell padding. Baseline original 14,534-byte budget 8/7 literals equal their emitter and exit 0/1 (`logs/p4-legacy-baseline.log`); not yet a new-image proof
- 2026-12-10 P4: Backend staging pins 161 snapshots and shares the P3 core. `logs/p4-stage-{tests,frame}.log`: 11 staging checks pass; actual frame closure is 144 staged + 6 authored proof files and 134 + 6 interface files

## Committed Sources (P2-P4)

- 2026-12-13: p2, p3, p4frame, p4isa, p4ref, p4writer and `backend/layout` are committed `.scm`, transpiled once at
  `53d8059`; staged copies are the committed units they equal, the 66 staged variants (R3.1.2 `fe`/`fg`, R3.2.3/R3.4a
  backend on this core) carry their origin's pure Lisp. Gates: `ya-elab/corpus/check.sh --test R3.1.3-p2 ...`, the
  old `controls2.py`, `controls3.py`, `controls4frame.py` and `asm.py` checks in `ya-elab/corpus/R3.1.3-*.controls`.
  `--switch 53d8059`: every statement equal, names and dummy order too. The stagers and all `.mm1` are gone

## Byte Backend (P4b)

- 2026-12-18: `bk/` is R3.2.3's backend for a program with byte memory: `p4c_refines` (`bk/main.mm0`, root `p4bk`) says
  that an exiting run of an accepted image is a source exit with the same bit, over the instructions of `p4_ins`. Accepted
  programs declare at most 1 heap, as `p4_matches` speaks of the handle `fe_hM` only. `bk/stepByte.scm` has the 18 slots
  of a byte access, `bk/stepUn.scm` the conversions. Where a heap lies in the file is known to `bk/table.scm`,
  `bk/heap.scm`, `bk/image.scm` and `bk/mems.scm` alone

## WASM With Byte Memory To amd64 (P5)

- 2026-12-18: `top/` joins P3 and P4b: `r34_refines`, `r34_e2e` (`top/r34.mm0`, root `p5`) are R3.4a's statements without
  `fe_noMem`, over `p4c_*`. The extent premise bounds the address one past the last octet of the image by `2^31`, so
  not every module of R3.4a is covered: one that declares 32,704 pages or more and never accesses them is refused here,
  as its memory is in the image. The templates are accepted by
  typing rules (`top/rules.scm`, `top/kinds.scm`, `top/ends.scm`) that `top/gen.scm` applies, not by generated proofs
- 2026-12-18: `top/witness.mm0`: `fg2_mod`, with a store, loads and an access out of bounds, meets every premise at budget
  9 and tables of 32 cells; every exiting run of its image exits 1. `top/size.scm` bounds a block by `2^21` slots,
  `top/codes.scm` the module by 15 blocks
