# R2.2-zf.2a Progress

Task: `.local/roadmap/tasks/R2.2-zf.2a.md` (B5 without `call_indirect`). Common rules: `.local/roadmap/tasks/M-hello-common.md`.
Report: `.local/roadmap/reports/R2.2-zf.2a.md`. Started as a copy of R2.2-zf.1b (its `PROGRESS.md` design holds unless
changed below). Top file `zf2a.mm1`.
Source: the committed `.scm` files, transpiled once from the `.mm1` at `b4bcc39179ce` (the `.mm1` are deleted); the
files R2.2-zf.1b has byte for byte are its (`canon.txt`). Gate: `ya-elab/corpus/check.sh --test R2.2-zf.2a`, with the
spec and source controls of the old `controls.json` in `ya-elab/corpus/R2.2-zf.2a.controls`. `validation/validation`
adds its `ws-cong` rules to R2.2-zf.1b's table as values (`ws-cong-add`), no `insert!`

## Frozen Interface Changes (against R2.2-zf.1b)

- **Tags** `ws_tIf` (21), `ws_tTail` (22, `return_call`), `ws_tGrow` (23, `memory.grow`); no tag for
  `call_indirect` (WFD6 open). `ws_exec` dispatches them after `ws_tSize`; `ws_doIf/Tail/Grow`
- **Module** `ws_module Fs Pages Max Data` (4 fields); `ws_maxPages`, `ws_getMax`; `ws_getData` is `ws_snd3`
- **Memory instance** in the configuration's memory field: `ws_memory P Oct` (current pages, octets);
  `ws_mPages`, `ws_mBytes`, `ws_getMPages`, `ws_getMBytes`. Boot memory: `ws_memory (ws_pages M) (ws_image ...)`.
  Load / store / size use the current page count (`ws_cLoad S`, `ws_cStore S`, `ws_cSize S`, no module argument)
- **Blocktypes** `block` / `loop` immediate `ws_pr (ws_pr Ps Rs) Body`; `if` immediate
  `ws_pr (ws_pr Ps Rs) (ws_pr Then Else)`. `ws_open Kd Sig Body K S`: top `#Ps` operands go to the body, the rest
  wait in the label. Label kind `mz` = block, `ms P` = loop with `P` parameters (a `br` to it takes `P` operands)
- **Calls** `ws_args Fn K` (callee locals); `ws_enter B Fn S` (direct call, also the target of a future
  `call_indirect`, whatever its table design); `ws_tail B Fn S` / `ws_cTail M B S` for `return_call`: the caller
  frame stays, admission is `ws_fUsed (caller frame) + cost <= B`; at the root (no frame) it is `ws_bad`
- **Grow** `ws_cGrow M S`: pops `D`; if `ws_le (pAdd P D) (ws_maxPages M)` pushes old `P` and the memory becomes
  `ws_grown Mem D` (`P + D` pages, `D * 65536` zero octets appended), else pushes `ws_m32` (= `2^32 - 1`),
  memory unchanged. `ws_le` (and `ws_leCong`, `ws_repEq`) moved from `control/ctrl` to `data/data`
- **Rules** `ws_ruleBlock/Loop` (+ `Short`, + slice-1 `Block0/Loop0`), `ws_ruleIfThen/Else/Short/Empty`,
  `ws_ruleBrLoop` (+ `Short`, + `BrLoop0`), `ws_ruleTail/TailBudget/TailShort/TailRoot/TailMissing`,
  `ws_ruleGrowOk/GrowFail/GrowEmpty`, `ws_ruleLoad*/Store*/Size` over `ws_mPages` / `ws_mBytes`

## Status

- [x] copy of R2.2-zf.1b; machine changes in `core/syntax`, `data/data`, `control/ctrl`, `run/step`, `run/host`
- [x] slice-1 example, `tests/tests`, `tests/control` adapted and compiling
- [x] validation (`validation/validation`): dead flag (`ws_popd`, `ws_height`), any type lists, `if`, `return_call`,
  `memory.grow`; certificates `validation/example` (slice 1), `validation/dead` (dead suffix)
- [x] `return_call` cycle (`cycle/`), with certificate and `ws_cyMilestone`
- [x] `memory.grow` witnesses and growcase (`grow/`), with certificate and `ws_gcMilestone`
- [x] `if` / multi-value (`multi/`), with certificate and `ws_mvMilestone`
- [x] bridge to R2.2-zf.1a `wasm_load` / `wasm_store` (`run/bridge`)
- [x] `check.sh` (local `mkmm0.py` keeps multi-line docs), `gate.py` (300 s limit per control compile),
  `controls.json` (24 spec, 15 source controls), `CROSSWALK.md`, independent statement review
- [x] report `.local/roadmap/reports/R2.2-zf.2a.md`
- Open: reachability invariant `ws_memOk` over every run (B6 style), `ws_ruleStoreVal`, typed-results conjunct in
  `ws_gcMilestone`, `call_indirect` (WFD6)
