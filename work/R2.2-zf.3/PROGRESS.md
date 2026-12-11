# R2.2-zf.3 Progress

Task: `.local/roadmap/tasks/R2.2-zf.3.md` (B6: preservation, progress, type safety; memory invariant on every run).
Common rules: `.local/roadmap/tasks/M-hello-common.md`. Report: `.local/roadmap/reports/R2.2-zf.3.md`.
Started as a copy of R2.2-zf.2a (not edited there); its `PROGRESS.md` design holds for everything outside `sound/`.
Source: the committed `.scm` files, transpiled once from the `.mm1` at `b4bcc39179ce` (the `.mm1` are deleted); the
files R2.2-zf.1b has byte for byte are its (`canon.txt`). Gate: `ya-elab/corpus/check.sh --test R2.2-zf.3`, with the
spec and source controls of the old `controls.json` in `ya-elab/corpus/R2.2-zf.3.controls`. The copies of R2.2-zf.2a
stay units of this tree: they import this tree's `core/cong` (theorems `ws_cong_HEAD`), not R2.2-zf.2a's `ws-cong` tables

## Design (frozen interface: `sound/defs.mm1` + the `sound/*_ax.mm1` statements)

- **Values** `ws_vt T X` (i32 below 2^32 / i64 below 2^64); stacks and locals `ws_stk A K` = `seq_all2 ws_vrel`
- **Code** `ws_der F L R J`: `J` is a row of some certificate. `ws_ruleD` = `ws_rule` with derived premises; inversion
  `ws_derInv`. Running code `ws_ctype`: a live derived judgment, or `br d` / `return` with a never-run continuation
  (what `br` bubbling and taken `br_if` produce, so no certificate is ever built). Peaks are irrelevant to safety
- **Contexts** two `foldVal` derivations (slice-2 `srContext` split in two, so `return_call` needs no induction):
  - `ws_lctx F L R Ls G Z`: label pushes (`ws_lok`) from the function base `(mz, [R], R)`;
  - `ws_fctx M Root Fs R`: frame pushes (`ws_fok`) from the root `(mz, Root)`; a frame records the caller's label
    context, resume code, outer operands and locals, or is the root frame (nothing to resume)
- **State** `ws_sty M Root S`: root before / after the call of function 0, a running function (`ws_guest` + typed code
  and operands), success with `Root`-typed results, budget or bounds trap; memory invariant `ws_memInv` everywhere.
  The used-slot counter is untyped: budget admission is dynamic and traps cleanly
- `ws_bad` is not typed, so preservation means no step reaches a malformed state

## Modules (`sound/`) and status

During development consumers import the `_ax` stubs; final assembly switches to the real modules (no axioms left).
Private helper names: `ws_<prefix>Name` with prefix vl (vals), cd (code), cx (ctx), hp (help), ar (arith), cl (calls),
bh (branch), bk (blocks), sf (safety); lisp helpers `ws-<prefix>-...`.

Status 2026-12-05 evening: all modules proved, stubs switched to real modules, `zf3.mm1` compiles clean
(892 term/def, 3214 ax/thm). No sub-agents running.

- [x] every frozen statement proved with identical text, except `ws_runGrowZero`: about the real next state, but in
  hypothesis form with 2 extra premises `ws_live S` and `pNat D` (a non-live `ws_ok K Mem` has `ws_code = K`, so the
  frozen form needs them; `ws_grownNew` is hypothesis form). `ws_progress` / `ws_typeSafety` restored to frozen text
- [x] imports form one chain: `zf3` <- safety <- nat <- blocks <- branch <- calls <- arith <- help <- ctx <- code <-
  vals <- defs <- `../zf2a.mm1`. Reason: mm0-rs bug, parallel import merges race on lisp `RefCell`s (panic "not
  frozen" in lisp.rs:602, or a hang, or rc 0 with missing decls). Diamonds inside zf2a still race (1 in 8 runs);
  `taskset -c 0` gives a 1-thread pool (num_cpus honours affinity) and no race: check.sh / gate.py must use it
- [x] `ws-cong-table` is no longer mutated: core/cong.mm1 looks up a theorem `ws_cong_<head>` via `get-decl` when the
  static table misses (index list = differing argument positions); validation.mm1 and sound modules define those
  wrappers instead of `insert!` (`def` redefinition does not work: closures capture globals at definition)
- [x] `check.sh` / `gate.py` under `taskset -c 0`; controls.json has 7 new b6 spec and 4 new src-b6 source
  controls; `check.sh` prints OK (log `build/check_run2.log`)
- [x] independent review: 124/125 frozen statements identical, only `ws_runGrowZero` differs (as above); no extra axiom
- [x] report `.local/roadmap/reports/R2.2-zf.3.md`. TASK DONE. Optional follow-ups: derive `pNat D`, implication form

Statement check: `python3 $SCRATCH/zf3/stmtcmp.py` run inside `sound/` (scratch copy; compare stub axioms with pub theorems).
