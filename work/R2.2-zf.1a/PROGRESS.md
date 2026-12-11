# R2.2-zf.1a Progress

Task: `.local/roadmap/tasks/R2.2-zf.1a.md` (B0 sequences, B1 WASM words on ZF). Common rules: `M-hello-common.md`.
**Done**. Source: the committed `.scm` files, transpiled once from the `.mm1` at `b4bcc39179ce`; the `.mm1` stay as long as unmigrated tasks import them. Gate: `ya-elab/corpus/check.sh --test R2.2-zf.1a`, with the spec controls of the old `controls.json` in `ya-elab/corpus/R2.2-zf.1a.controls`. Report: `../../roadmap/reports/R2.2-zf.1a.md`

## Interface

The public `.mm0` files are the interface.
Import `(R2.2-zf.1a zf1a)` (everything) or a single module's library

- `seq/core.mm0`: `seq_of S N V` (R1.2.1 `bytes_seq` index graph, element class `V` free), `seq_cons`, `seq_take`,
  `seq_drop`, `seq_rev`, `seq_rep`, `seq_win`, `seq_write`; accessors; `seq_bytes` bridge (`bytes_seq B N <-> seq_of B N seq_octets`)
- `seq/basic.mm0`: length uniqueness, extensionality, materialization (replacement over ω), empty, one, `++`, slice
- `seq/ops.mm0`: cons (and injectivity), take, drop, take ++ drop, split, reverse, repeat, write (store / local.set), induction
- `seq/all2.mm0`: `seq_all2` (Peano `all2`), `seq_cells` (cons-cell bridge to R2.5.1 `quote_cons` on sets)
- `words/numbers.mm0`: `wasm_mod32 = 2^32` and comparisons
- `words/arith.mm0`: `wasm_i32/i64`, `i32_/i64_add/sub`, `wasm_eq/eqz` (generic), `i64_extendU`, YAIR `(bv 64)` agreement
- `words/le.mm0`: `wasm_levOk L K N` (bijection octets^N <-> [0,K)), `wasm_levS` step, levels `wasm_lev0..8`
- `words/mem.mm0`: `wasm_inMem`, `wasm_load`, `wasm_store`, round trips; `i32_/i64_load/store` instances

## Choices

- Reuse R1.2.1's index graph and its `bytes_at/cat/slice/one/empty`; only the octet bound is generalized. No 3rd encoding
- Words: width-general model (R1.1.1's modulus-generic `word_addAt`); `word_V` is not replaced, so `word_sumLaws` is untouched
- LE: one generic level step `wasm_levStep` proves all 5 bijection properties, instantiated 8 times
- mm0-rs DV check is conservative (R2.5.1 gotcha): a variable eliminated by `eex`/`eximd`/`iald`/`opsUse` must not
  occur even bound in the context. Fixes used: factor context-free lemmas; `wasm_use2/3`; fold quantified conjuncts
  into defs (`seq_cellsA/B/C`) so contexts carry no bound names

## Open

- No bridge from `wasm_lev*` to R1.2.1 `bytes_le` / R1.1.1 `word_octet` (YAIR `wByte`)
- `seq_cells` is one-directional (nil/cons construction); no uniqueness of the sequence of a cell list
- `wasm_store` has no bounds conjunct; B3 must guard stores with `wasm_inMem`. No disjoint-address frame lemma at load level
