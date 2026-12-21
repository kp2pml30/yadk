# Pinned Rules → ZF, with Multi-Value Control, Tail Calls and `memory.grow` (without `call_indirect`)

The instructions of [../CROSSWALK.md](../CROSSWALK.md) with multi-value `block` and `loop`, and `if`, `return_call` and `memory.grow`: 24 private tags.
A module has a maximum of pages and a memory its page count, so the units from `core/syntax` on are not those of `..`, whose
`core/{pair,list,cong}`, `test/numbers` and `word` they stand on. The table has, from the same pinned source of record
([WebAssembly/spec **wg-3.0**, `9d36019973201a19f9c9ebb0f10828b2fe2374aa`](https://github.com/WebAssembly/spec/tree/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0)),
the ZF definition that realizes each rule and the theorem that states it. Validation arms are in
`validation/validation.scm` (`ws_effect` for non-structured instructions, `ws_rule` for the rest, intro lemmas `ws_rule*I`), execution cases in
`data/data.scm` and `control/ctrl.scm`, dispatch lemmas `ws_do*` in `run/step.scm`. That typed states keep their type and do not get
stuck is in `sound/safety.scm`

| Instruction / tag | Validation | Execution (case def) | Rule theorems |
|---|---|---|---|
| `i32.const`, `i64.const` / 0, 1 | [T-const][tc]: `ws_effect` arms 1–2 (`ws_w32`/`ws_w64` immediate) | [values][values]: `ws_cConst` | `ws_ruleConst`, `ws_doC32/C64` |
| `i32.add`, `i64.add` / 2, 3 | [T-binop][tbin]: arms 3–4 | [E-binop][ebin], [iadd][mod]: `ws_cA32/A64` = `ws_cBin (ws_add32/64 v1 v0)`, values of `i32_add`/`i64_add` | `ws_ruleA32/A64`, `ws_doA32/A64` |
| `i32.sub`, `i64.sub` / 4, 5 | [T-binop][tbin]: arms 5–6 | [E-binop][ebin], [isub][mod]: `ws_cS32/S64`, left operand below right | `ws_ruleS32/S64` |
| `i32.eq`, `i64.eq` / 6, 7 | [T-relop][trel]: arms 7–8, result i32 | [E-relop][erel], [ieq][eq]: `ws_cE32/E64` (`wasm_eq`) | `ws_ruleE32/E64` |
| `i32.eqz`, `i64.eqz` / 8, 9 | [T-testop][ttest]: arms 9–10, result i32 | [E-testop][etest], [ieqz][eq]: `ws_cZ32/Z64` (`wasm_eqz`) | `ws_ruleZ32/Z64` |
| `local.get` / 10 | [T-local][tloc]: arm 11, `ws_nth L V` (unbound index invalid) | [E-get/set][eloc]: `ws_cGet`, `ws_at` of the locals | `ws_ruleGet` |
| `local.set` / 11 | [T-local][tloc]: arm 12 | [E-get/set][eloc]: `ws_cSet`, `seq_write` of one cell | `ws_ruleSet` |
| `block` / 12 | [T-blocktype,block][tbl]: `ws_ruleBlockI`, any `Ps -> Rs`, params popped reversed | [E-block][ebl]: `ws_cBlock` = `ws_open mz`, top `#Ps` operands enter, label arity `#Rs` | `ws_ruleBlock`, `ws_ruleBlockShort`, `ws_ruleBlock0`, `ws_ruleEndBlock` |
| `loop` / 13 | [T-loop][tlp]: `ws_ruleLoopI`, label typed by the params | [E-loop][ebl]: `ws_cLoop`, label kind `ms #Ps`, a branch re-enters with the top `#Ps` operands | `ws_ruleLoop`, `ws_ruleLoopShort`, `ws_ruleLoop0`, `ws_ruleBrLoop`, `ws_ruleBrLoopShort`, `ws_ruleBrLoop0` |
| `br` / 14 | [T-br][tbr]: `ws_ruleBrI`, the suffix is typed dead | [E-br-zero/succ][ebr]: `ws_cBr`, `ws_useLabel`; one label per step | `ws_ruleBrBlock`, `ws_ruleBrLoop`, `ws_ruleBrBubble`, `ws_ruleBrImplicit`, `ws_ruleBrTooDeep` |
| `br_if` / 15 | [T-br_if][tbr]: arm 13 | [E-br_if][ebri]: `ws_cBrIf`, nonzero delegates to `br` | `ws_ruleBrIfZero`, `ws_ruleBrIfNonzero` |
| `call` / 16 | [T-call][tcall]: arm 14, `ws_nth F V` | [E-call][ecall]: `ws_cCall`, `ws_enter`, `ws_save`; WF6 `ws_cost`, admission `ws_le` (equality admits) | `ws_ruleCall`, `ws_ruleCallBudget`, `ws_ruleCallShort`, `ws_ruleCallMissing`, `ws_costFunc` |
| `return` / 17 | [T-return][tret]: `ws_ruleRetI`, the suffix is typed dead | [E-return][eret]: `ws_cRet` (one label per step), `ws_return`, `ws_restore` (usage refund) | `ws_ruleRetTop`, `ws_ruleRetBubble`, `ws_ruleReturnFrame`, `ws_ruleReturnNone`, `ws_ruleEndFrame` |
| `i32.load8_u` / 18 | [T-load-pack][tload]: arm 15, align exponent 0 | [E-load-pack][eload], [extension][ext]: `ws_cLoad`; `ws_ea` natural sum, `ws_in` bounds, `ws_at` octet | `ws_ruleLoadHit`, `ws_ruleLoadMiss` |
| `i32.store8` / 19 | [T-store-pack][tstore]: arm 16 | [E-store-pack][estore], [wrap][wrap]: `ws_cStore`, `ws_store1` writes `v mod 256`; OOB leaves memory | `ws_ruleStoreHit`, `ws_ruleStoreMiss`, `ws_readAfterWrite` |
| `memory.size` / 20 | [T-size][tsize]: `ws_effSizeI` | [E-size][esize]: `ws_cSize`, current pages of the memory instance | `ws_ruleSize` |
| `if` / 21 | [T-if][tif]: `ws_ruleIfI`, pops i32 then the params, two arm rows, peak `max` of the arms | [E-if-true/false][eif]: `ws_cIf` pops the condition, `mz` selects else, then `ws_open mz` of the arm | `ws_ruleIfThen`, `ws_ruleIfElse`, `ws_ruleIfShort`, `ws_ruleIfEmpty` |
| `return_call` / 22 | [T-return_call][ttail]: `ws_ruleTailI`, callee results = function results, suffix dead | [E-return_call][etail]: `ws_cTail`, `ws_tail` keeps the caller frame, fresh locals / labels; WF5.9 / WF6 admission `saved usage + cost <= B` | `ws_ruleTail`, `ws_ruleTailBudget`, `ws_ruleTailShort`, `ws_ruleTailRoot`, `ws_ruleTailMissing` |
| `memory.grow` / 23 | [T-grow][tgrow]: `ws_effGrowI` (i32 → i32) | [E-grow][egrow], [growmem][growmem]: `ws_cGrow`, WF1.4 natural sum against `ws_maxPages`; `ws_grown` appends zero pages, failure pushes `2^32 - 1` | `ws_ruleGrowOk`, `ws_ruleGrowFail`, `ws_ruleGrowEmpty` |
| `call_indirect` | not ported (WFD6 open) | — | — |

| Family | Pinned source | ZF realization |
|---|---|---|
| Sequences and context typing | [seq][seq], [T-br][tbr], [T-return][tret] | `ws_ruleEndI`, `ws_ruleSimpleI` (untouched suffix `K`), dead flag after `br` / `return` / `return_call` with `ws_popd` (missing slots only when dead), certificate rows checked against earlier rows (`ws_before`); peak `ws_max` of `ws_height` (dead code counts 0, the rest statically) |
| Functions and module | [functions][fvalid], [modules][mvalid], [limits][limit] | `ws_typed`, `ws_funcOk`, `ws_valid` (nonempty table, pages <= maximum <= 65536, octet data, every function typed) |
| Initialization and invocation | [alloc][alloc], [active data][active], [instantiate/invoke][init] | `ws_image` (data then zeros), `ws_fits`, `ws_boot` traps before entry (`ws_rejectActive`), `ws_invoke` |
| Context and path | [Step / contexts][ctx], [traps][trap] | `ws_next` (one functional successor), `ws_step`, `ws_stepDet`, `ws_steps` / `ws_reach` / `ws_iter` over `foldVal` |
| Resource policy | WF6 design (not SpecTec) | `ws_cost` = params + locals + peak + 2 slots, `ws_save` charges, `ws_restore` refunds, `B` fixed per run |

[tc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L512-L514
[tbin]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L518-L520
[ttest]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L521-L523
[trel]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L524-L526
[tloc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L343-L350
[tbl]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L42-L56
[tlp]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L58-L62
[tbr]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L72-L79
[tcall]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L115-L118
[tret]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L129-L132
[tload]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L448-L451
[tstore]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L467-L470
[tsize]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L408-L411
[values]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L28-L33
[mod]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L165-L168
[eq]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L218-L223
[ebin]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L948-L955
[etest]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L957-L960
[erel]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L961-L964
[ebl]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L69-L91
[ebr]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L96-L103
[ebri]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L109-L115
[ecall]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L169-L182
[eret]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L212-L219
[eloc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L298-L304
[eload]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L426-L434
[estore]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L505-L514
[ext]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/exec/numerics.rst#L1780-L1789
[wrap]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/exec/numerics.rst#L1808-L1817
[esize]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L540-L543
[seq]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L605-L632
[fvalid]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L46-L77
[mvalid]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L106-L169
[limit]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.1-validation.types.spectec#L209-L225
[active]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L148-L151
[alloc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L37-L40
[falloc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L59-L67
[init]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L169-L200
[mi]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L595-L615
[ast]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.3-syntax.instructions.spectec#L187-L189
[astnum]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.3-syntax.instructions.spectec#L350-L355
[ctx]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L13-L43
[trap]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L285-L293
[tif]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L63-L67
[eif]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L73-L91
[ttail]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L135-L140
[etail]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L185-L202
[tgrow]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L408-L415
[egrow]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L540-L552
[growmem]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L322-L326
