# Decoded Wasm32, stage 1a

Source of record: [WebAssembly/spec `wg-3.0`, `9d36019973201a19f9c9ebb0f10828b2fe2374aa`][pin].
The table maps rule families to local definitions, not theorems. This is a raw
machine for a normalized, single-instance, integer-only subset, not a decoder,
validator, or a full Wasm 3.0 implementation.

## Representation

- Vectors are zero-based finite `seq_of` graphs; `mz` is both the empty vector
  and the natural zero. `w32_at` returns `mz` on absence; `w32_hasAt` checks
  presence even for a zero entry. Use the module declaration, not the store
  vector's length, to tell absent memory/table from present-but-empty. Memory
  uses `w32_limits`, table uses `w32_some length`. A null table slot is `mz`;
  `w32_some mz` is a reference to function 0. Optional start uses the same
  boxing. Pages are 65536 octets; a missing memory maximum normalizes to
  65536 pages.
- Values are `(width, unsigned bit pattern)` pairs; `u20` and `u40` are 32
  and 64 **bits**. Width vectors in signatures and locals, invocation arguments
  and results, and segment payloads are in declaration or index order. Locals
  hold parameters then extra locals. Code is next instruction first, operands
  top first (right operand above left), and labels innermost first, including
  the outermost function label. Frame and label entry/exit reverse the values
  as needed between these conventions. Each function type represents a
  singleton recursive group with one final function subtype and no declared
  supertypes. Within this subset, matching for indirect calls and import
  linkage is structural signature equality, not type-index identity. Stage 1a
  does not check linkage.
- Instruction records are `pr Family (pr Op Payload)`: private family tags
  0 numeric, 1 memory, 2 control, 3 variable/parametric, 4 call. `Op` and its
  payload are family-specific, not wire opcodes. `w32_run` holds the live store,
  code, operands, locals, labels and return continuation. `w32_toCaller` saves
  code, operands below the call arguments, locals, labels and the outer
  continuation, not a store snapshot. `w32_afterStart` and `w32_afterRequest`
  are distinct root continuations.

## Rule families

| Family | Pinned source | Stage 1a realization and choices |
|---|---|---|
| Module, values and store (`base.mm0`) | [Module syntax][mod], [types and limits][types], [limits checks][limits], [values][vals], [instances][inst], [frames][frame] | `w32_module`, `w32_import`/`w32_defined`, `w32_funcType`/`w32_funcAt`, `w32_global`, `w32_segment`, `w32_export`, `w32_limits`/`w32_limitsOk`, `w32_memLimits`/`w32_tableSize`. Imports precede definitions in the function index space. Names are opaque; export kinds 0/1/2/3 denote function/table/memory/global. Signatures are structural width vectors (`w32_width`, `w32_val`/`w32_valRel`, `w32_sig`, `w32_typed`, `w32_zeros`). Constant-expression results and segment offsets are supplied already evaluated. Module indices replace instance addresses; `w32_store` holds octets, table entries and global cells. Vector helpers: `w32_len`, `w32_at`, `w32_hasAt`, `w32_fits`, `w32_cat`, `w32_rev`, `w32_put`, `w32_some`. |
| Integer operators (`numeric.mm0`) | [Operator syntax][numops], [numeric instructions][numinst], [steps][numstep], [primitives][intarith], [bits and comparisons][intbits], [shift and rotate counts][shifts], [sign extension][intconvert], [wrap/extend dispatch][wrapextend] | `w32_const`, `w32_unop`, `w32_binop`, `w32_relop`, `w32_wrap`, `w32_extendI32`, `w32_extendLow` and `w32_op_*`. Covers both widths: `clz`, `ctz`, `popcnt`, `eqz`; wrapping `add/sub/mul`; signed/unsigned `div/rem`; `and/or/xor`, shifts and rotates (count modulo width); `eq/ne` and signed/unsigned ordering; `i32.wrap_i64`, signed/unsigned `i64.extend_i32`, and the packed `extend*_s` forms. `w32_eval*` use `w32_bitSet`, `w32_clz`/`w32_ctz`/`w32_popcnt`, `w32_negative`/`w32_magnitude`, `w32_signExtend`/`w32_signExtendLow`/`w32_extendLowWidth`, `w32_signedLT` and `w32_numBool`; these feed `w32_numAt`, `w32_numResult` and `w32_numericStep`. Tests and comparisons yield i32 0/1. Zero divisor and signed `MIN / -1` trap via `w32_intTrap`; `MIN % -1` returns zero. |
| Memory access (`memory.mm0`) | [Memarg][memarg], [loads][loads], [stores][stores], [alignment validation][align] | `w32_load`, `w32_storeInt`, `w32_accessWidth`, `w32_loadWidth`, `w32_loadBits`, `w32_loadRun`, `w32_storeRun`. Full and packed integer accesses to memory 0; `K` is an octet count. Effective address is the natural sum of unsigned i32 address and offset, with no wrapping. Little-endian; packed load zero- or sign-extends, packed store truncates. Alignment exponent is preserved in the record for later validation and ignored at runtime. Out-of-bounds access traps. |
| Memory management and bulk operations (`memory.mm0`) | [Grow helper][growaux], [size/grow/fill/copy][bulk] | `w32_memorySize`, `w32_memoryGrow`, `w32_memoryCopy`, `w32_memoryFill`, `w32_memPages`, `w32_growRun`, `w32_copyRun`, `w32_fillRun`, `w32_memoryStep`. Grow may always fail with i32 -1; success within the max returns old size and appends zeros. Copy uses the old snapshot, including for overlap; fill uses the low octet. Both check bounds even at zero length: a start at the end fits, beyond the end does not. All memory operations require a declared memory. |
| Variables and parametric instructions (`variable.mm0`) | [Drop/select][param], [local/global steps][vars], [local/global typing][vvars] | `w32_drop`, `w32_select`, `w32_localGet`, `w32_localSet`, `w32_localTee`, `w32_globalGet`, `w32_globalSet`; `w32_selectRun`, `w32_localRun`, `w32_globalRun`, `w32_variableStep`. Select takes an i32 condition and two same-width operands, with an optional explicit integer width. Local writes preserve width; `tee` also leaves the value on the stack. Global writes also require a mutable cell. |
| Structured control (`control.mm0`, `base.mm0`) | [Contexts][ctx], [unreachable/nop][param], [blocks and branches][ctrl], [function label][vfunc], [traps][trap] | `w32_unreachable`, `w32_nop`, `w32_block`, `w32_loop`, `w32_if`, `w32_br`, `w32_brIf`, `w32_brTable`, `w32_return`. Blocks carry resolved multi-value signatures. `w32_enter` isolates the label's stack, saving operands below the parameters in `w32_label`; `w32_leave` takes exactly the declared results. `w32_branch` trims the active stack and jumps directly by depth: block/if takes results, loop takes parameters and keeps the target label, function label routes to return. `w32_tableDepth` selects unsigned index or default; `w32_i32At` and `w32_takeTyped` check operands. `w32_controlStep` uses `w32_fetch` on `w32_run`; `w32_trapEvent`/`w32_trap` collapse trap propagation into one visible event and terminal state. |
| Invocation, indirect and tail calls (`invoke.mm0`, `control.mm0`) | [Call and return steps][calls], [table lookup][tableget], [reference cast][cast], [call typing][vcalls] | `w32_call`, `w32_callIndirect`, `w32_returnCall`, `w32_returnCallIndirect`; `w32_typeAt` and `w32_indirect` resolve table 0 against the expected **structural** signature, not type-index identity. Out-of-range, null and signature mismatch trap. `w32_callStep`/`w32_callApply` call `w32_invoke`/`w32_enterFunc`: a defined callee has fresh operands and labels, zero extra locals, and a `w32_funcLabel`; an import starts `w32_pending` with `w32_importId`. `w32_frameDone`, `w32_returnStep` and `w32_resume` deliver results from return or fallthrough through `w32_toCaller`, `w32_afterStart` or `w32_afterRequest`; `w32_request` packages the resolved optional invocation. |
| Allocation and boot (`init.mm0`) | [Allocation][alloc], [instance index spaces and exports][allocmod], [active segments][act], [table.init][tableinit], [memory.init][meminit], [instantiate and invoke][instantiate] | `w32_allocStore` allocates zero memory, a null table and normalized global cells once. `w32_boot`, `w32_bootElems`, `w32_bootData` and `w32_bootStep` sequence active elements before active data, each in declaration order. `w32_bootElemStep`/`w32_bootDataStep` use `w32_initSegment` for whole-segment writes with natural bounds, including empty segments. OOB traps before dispatch; no segment instances remain for runtime use. `w32_exportRequest`/`w32_resolveRequest`/`w32_bootInvoke` resolve the optional named function request, then enter module start if present. Start must have `[] -> []` and return successfully before the external entry runs. With neither, successful boot completes with no results. |
| Imported calls (`host.mm0`) | [Abstract host code][hostcode], [host outcomes and contract][hostprose] | `w32_hostInput`, `w32_hostReply`, `w32_hostIO`, `w32_hostStep`; `w32_hostContinue`, `w32_hostReturn`, `w32_hostExit`, `w32_hostTrap`. The event and action protocol is a local embedding choice, described below. |
| Trace adapter (`machine.mm0`) | Local design on [`model/trace.mm0`](../../trace.mm0), not a SpecTec judgement | `w32_step` dispatches the raw live-state relations, including `w32_doneStep`; `w32_steps` packages `(state, (event, next state))`; `w32_starts` is the raw boot singleton and `w32_traces` collects its histories for a fixed module, host and optional request. |

## Host and resource policy

`H` is one relation fixed for the run, not a fresh choice of host per step.
Its input is import identity (function index plus module/field names), structural
signature, declaration-order arguments, current memory octets and an opaque
per-invocation token (initially `mz`). A reply offers a same-length octet
vector, one event or silence, and an action. Continue retains the pending call
with the supplied token; return checks result types and resumes its continuation.
This allows a later host policy to perform multiple Linux-shaped read/write
interactions within one import. Exit emits a Linux-shaped exit and ends the run;
host trap emits the distinct semantic trap and ends the run. Continue and
return preserve the table and globals. The [Linux event definitions][linux] are
reused for event shapes, including counts and errors; the shapes do not enforce
buffer addresses, correspondence between event bytes and memory changes, or
an import's meaning. There is no WASI ABI or host implementation here.

Normal completion enters `w32_done A` (state tag 3). Its only step emits
`w32_doneEvent A` (`pr u4 A`) and reaches `mz`. `A` holds the external
invocation's results in declaration order, or `mz` if there was no request.
For an imported return, any read/write event on that return precedes the
completion event. A host exit ends with its Linux-shaped event, not completion.
Instruction/boot traps and explicit host traps emit `w32_trapEvent` (`pr u2 mz`)
and end without completion. The terminal state `mz` alone does not imply success.

An admitted non-tail invocation (including start and external entry) or an
admitted import invocation may end silently at `mz` instead of entering the
callee. This hides [implementation resource exhaustion][exhaust] from trace
histories; an embedder would report it as an error/trap. It is not a hidden
`w32_hostTrap`. There is no numeric frame budget here. If a host start returns
and the ensuing external entry exhausts, any read/write event from the start's
return is still emitted; exhaustion itself emits nothing.

Tail calls discard the current frame and reuse its continuation. A tail call to
a defined function has no invocation-exhaustion alternative. The [tail-call
guarantee][tail] concerns the number of active calls; an admitted tail call to
an import may exhaust for other implementation resource limits. Failed indirect
resolution traps before any exhaustion choice.

## Boundaries and future obligations

The input is normalized before this machine: no binary or text decoding, no
constant-expression evaluator, no dynamic linker or general instance graph, and
no reentrant or repeated external invocation protocol. There is at most one
memory32 and one fixed nullable function-index table, both implicitly index 0.
Only function imports are modeled. Floating point, SIMD/relaxed SIMD, threads
and atomics, memory64/multi-memory and other table indices are out of scope.
There are no general reference values, GC, typed/recursive type hierarchies,
`call_ref` or `return_call_ref`, exceptions/tags, or runtime table instructions.
Passive/declarative segments and runtime `memory.init`, `data.drop`,
`table.init` and `elem.drop` are not modeled; active boot writes cover only
their initialization effect.

Stage 1a does **not** claim Wasm validity, linkability, or host totality.
Local checks are not validation. In particular, raw boot does not check all
global cells or element entries, and resolving an external export is just a
lookup, not an export-uniqueness check. Malformed terms (for example a missing
local or bad operand type), a bad external request, or a pending import with no
accepted reply can have no raw step. For a non-`mz` state this is `run_ub`:
`run_step` permits any next event, not a fallback trap. At `mz` there are no
further steps. Later starts are intended to be gated by `wasm32_valid M`,
matching host offers for imports, and a well-typed external request if present.
Matching offers do not imply that a pending host execution has an accepted reply;
raw stuck states still give `run_ub`. Validation must check the normalized module,
indices, immediates (including alignment), and operand/label/return typing,
with stack polymorphism after unconditional branches, return, unreachable and
tail calls. See [module
validation][vmodule], [structured typing][vctrl], [call typing][vcalls] and
[sequence/expression typing][vseq] for the corresponding SpecTec premises.

The intended compiler statement is `refines (wasm traces) (YAIR traces)`:
every observable Wasm output history must be allowed by the YAIR input; if the
YAIR input has the empty history, the Wasm output must have it too. Neither
normal completion nor freedom from silent divergence follows from that
predicate. Histories include prefixes, so absence of a completion event does
not identify a particular outcome. The trace interface will also need to account
for the Wasm trap and completion events: bottom YAIR emits Linux-shaped events,
not those tags. Stage 1a states and proves no such refinement.

[pin]: https://github.com/WebAssembly/spec/tree/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0
[mod]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.4-syntax.modules.spectec#L5-L47
[types]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.2-syntax.types.spectec#L114-L138
[limits]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.1-validation.types.spectec#L209-L229
[vals]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L29-L52
[inst]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L63-L85
[frame]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L130-L131
[numops]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.3-syntax.instructions.spectec#L31-L58
[numinst]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.3-syntax.instructions.spectec#L349-L355
[numstep]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L939-L972
[intarith]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L147-L181
[intbits]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L203-L237
[shifts]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/exec/numerics.rst#L460-L531
[intconvert]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L375-L378
[wrapextend]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/3.1-numerics.scalar.spectec#L425-L428
[memarg]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.3-syntax.instructions.spectec#L185-L195
[loads]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L416-L434
[stores]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L494-L514
[align]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L443-L470
[growaux]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L322-L326
[bulk]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L540-L592
[param]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L48-L64
[vars]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L298-L316
[vvars]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L343-L364
[ctx]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L32-L43
[ctrl]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L69-L124
[vfunc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L46-L59
[trap]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L285-L293
[calls]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L169-L219
[tableget]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L321-L327
[cast]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L671-L679
[vcalls]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L115-L159
[alloc]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L26-L68
[allocmod]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L92-L143
[act]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L148-L157
[tableinit]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L393-L411
[meminit]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.3-execution.instructions.spectec#L595-L613
[instantiate]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.4-execution.modules.spectec#L169-L203
[hostcode]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/4.0-execution.configurations.spectec#L60-L61
[vmodule]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L143-L169
[vctrl]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L42-L85
[vseq]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L603-L632
[hostprose]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/exec/instructions.rst#L388-L432
[tail]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/syntax/instructions.rst#L119-L127
[exhaust]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/appendix/implementation.rst#L128-L149
[linux]: ../../yair/bottom/linux_amd64.mm0
