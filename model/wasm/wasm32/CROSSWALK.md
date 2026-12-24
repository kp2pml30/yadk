# Decoded Wasm32, stages 1a and 1b

Source of record: [WebAssembly/spec `wg-3.0`, `9d36019973201a19f9c9ebb0f10828b2fe2374aa`][pin].
Stage 1a defines raw execution; stage 1b adds validation and an admission gate
for a normalized, single-instance, integer-only subset. This crosswalk maps
rule families to definitions, not theorems or a claim of equivalence to Wasm 3.0.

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
  as needed between these conventions. Each function type, including a host
  offer's type, represents a [singleton recursive group][typegroups] with one
  final function subtype and no declared supertypes. Matching for indirect calls
  and linkage is thus [structural equality][defmatch], not type-index identity.
  The normalizer is responsible for source provenance (including erased
  indices, type-group form, [constant-expression validity][vconst] and
  evaluation, and [name encoding][namesidx]). Name representation must
  preserve equality. The fixed table represents a table32 of nullable function
  references with null initialization and equal minimum and maximum.
- Instruction records are `pr Family (pr Op Payload)`: private family tags
  0 numeric, 1 memory, 2 control, 3 variable/parametric, 4 call. `Op` and its
  payload are family-specific, not wire opcodes. `w32_run` holds the live store,
  code, operands, locals, labels and return continuation. `w32_toCaller` saves
  code, operands below the call arguments, locals, labels and the outer
  continuation, not a store snapshot. `w32_afterStart` and `w32_afterRequest`
  are distinct root continuations.

## Binary format

`wb_module O M` (`binary.mm0`): the octets `O` are the module `M`. A definition per
item of the [grammar][binmodules]; it takes a part of the format, and a file
with anything else has no module, so no traces by `wasm_traces` (`file.mm0`).

| Family | Pinned source | Realization and choices |
|---|---|---|
| Values (`binary.mm0`) | [Integers, lists, names][binvalues] | `wb_u`, `wb_i`, `wb_list`, `wb_name`. LEB128 of any length that the grammar takes. The pinned `BsN(N)` goes on with `BuN(N-7)`, which would give no negative number of 2 octets or more; `wb_i` goes on with `BsN(N-7)`, as the prose says. Names have octets below 128 only, for which UTF-8 is the identity. |
| Types, limits and sections (`binary.mm0`) | [Types][bintypes], [modules][binmodules] | `wb_valtype`, `wb_functype`, `wb_section`, `wb_module` and an item each. The sections 1, 2, 3, 4, 5, 7, 9 and 10, all present; no custom, tag, global, start, data or data count section. 1 table of `funcref` and 1 memory, both without a maximum; imports of functions only; element segments of form 0 with an `i32.const` for the offset. |
| Code (`binary.mm0`) | [Instructions][bininstr], [locals][binarylocals] | `wb_instr`, `wb_codeRule`, `wb_func`. `if` has the empty type and an `else`. That the locals of a function are fewer than 2^32 is not asked here but by `w32_bodyOk`. |

`elab/tests/wasm-binary.sh` compares a decoder that follows the definitions with
wasm-tools.

## Raw execution

| Family | Pinned source | Realization and choices |
|---|---|---|
| Module, values and store (`base.mm0`) | [Module syntax][mod], [types and limits][types], [limits checks][limits], [values][vals], [instances][inst], [frames][frame] | `w32_module`, `w32_import`/`w32_defined`, `w32_funcType`/`w32_funcAt`, `w32_global`, `w32_segment`, `w32_export`, `w32_limits`/`w32_limitsOk`, `w32_memLimits`/`w32_tableSize`. Imports precede definitions in the function index space. Names are opaque; export kinds 0/1/2/3 denote function/table/memory/global. Signatures are structural width vectors (`w32_width`, `w32_val`/`w32_valRel`, `w32_sig`, `w32_typed`, `w32_zeros`). Constant-expression results and segment offsets are supplied already evaluated. Module indices replace instance addresses; `w32_store` holds octets, table entries and global cells. Vector helpers: `w32_len`, `w32_at`, `w32_hasAt`, `w32_fits`, `w32_cat`, `w32_rev`, `w32_put`, `w32_some`. |
| Integer operators (`numeric.mm0`) | [Operator syntax][numops], [numeric instructions][numinst], [steps][numstep], [primitives][intarith], [bits and comparisons][intbits], [shift and rotate counts][shifts], [sign extension][intconvert], [wrap/extend dispatch][wrapextend] | `w32_const`, `w32_unop`, `w32_binop`, `w32_relop`, `w32_wrap`, `w32_extendI32`, `w32_extendLow` and `w32_op_*`. Covers both widths: `clz`, `ctz`, `popcnt`, `eqz`; wrapping `add/sub/mul`; signed/unsigned `div/rem`; `and/or/xor`, shifts and rotates (count modulo width); `eq/ne` and signed/unsigned ordering; `i32.wrap_i64`, signed/unsigned `i64.extend_i32`, and the packed `extend*_s` forms. `w32_eval*` use `w32_bitSet`, `w32_clz`/`w32_ctz`/`w32_popcnt`, `w32_negative`/`w32_magnitude`, `w32_signExtend`/`w32_signExtendLow`/`w32_extendLowWidth`, `w32_signedLT` and `w32_numBool`; these feed `w32_numAt`, `w32_numResult` and `w32_numericStep`. Tests and comparisons yield i32 0/1. Zero divisor and signed `MIN / -1` trap via `w32_intTrap`; `MIN % -1` returns zero. |
| Memory access (`memory.mm0`) | [Memarg][memarg], [loads][loads], [stores][stores], [alignment validation][align] | `w32_load`, `w32_storeInt`, `w32_accessWidth`, `w32_loadWidth`, `w32_loadBits`, `w32_loadRun`, `w32_storeRun`. Full and packed integer accesses to memory 0; `K` is an octet count. Effective address is the natural sum of unsigned i32 address and offset, with no wrapping. Little-endian; packed load zero- or sign-extends, packed store truncates. Validation checks the alignment exponent; execution ignores it. Out-of-bounds access traps. |
| Memory management and bulk operations (`memory.mm0`) | [Grow helper][growaux], [size/grow/fill/copy][bulk] | `w32_memorySize`, `w32_memoryGrow`, `w32_memoryCopy`, `w32_memoryFill`, `w32_memPages`, `w32_growRun`, `w32_copyRun`, `w32_fillRun`, `w32_memoryStep`. Grow may always fail with i32 -1; success within the max returns old size and appends zeros. Copy uses the old snapshot, including for overlap; fill uses the low octet. Both check bounds even at zero length: a start at the end fits, beyond the end does not. All memory operations require a declared memory. |
| Variables and parametric instructions (`variable.mm0`) | [Drop/select][param], [local/global steps][vars], [local/global typing][vvars] | `w32_drop`, `w32_select`, `w32_localGet`, `w32_localSet`, `w32_localTee`, `w32_globalGet`, `w32_globalSet`; `w32_selectRun`, `w32_localRun`, `w32_globalRun`, `w32_variableStep`. Select takes an i32 condition and two same-width operands, with an optional explicit integer width. Local writes preserve width; `tee` also leaves the value on the stack. Global writes also require a mutable cell. |
| Structured control (`control.mm0`, `base.mm0`) | [Contexts][ctx], [unreachable/nop][param], [blocks and branches][ctrl], [function label][vfunc], [traps][trap] | `w32_unreachable`, `w32_nop`, `w32_block`, `w32_loop`, `w32_if`, `w32_br`, `w32_brIf`, `w32_brTable`, `w32_return`. Blocks carry resolved multi-value signatures. `w32_enter` isolates the label's stack, saving operands below the parameters in `w32_label`; `w32_leave` takes exactly the declared results. `w32_branch` trims the active stack and jumps directly by depth: block/if takes results, loop takes parameters and keeps the target label, function label routes to return. `w32_tableDepth` selects unsigned index or default; `w32_i32At` and `w32_takeTyped` check operands. `w32_controlStep` uses `w32_fetch` on `w32_run`; `w32_trapEvent`/`w32_trap` collapse trap propagation into one visible event and terminal state. |
| Invocation, indirect and tail calls (`invoke.mm0`, `control.mm0`) | [Call and return steps][calls], [table lookup][tableget], [reference cast][cast], [call typing][vcalls] | `w32_call`, `w32_callIndirect`, `w32_returnCall`, `w32_returnCallIndirect`; `w32_typeAt` and `w32_indirect` resolve table 0 against the expected **structural** signature, not type-index identity. Out-of-range, null and signature mismatch trap. `w32_callStep`/`w32_callApply` call `w32_invoke`/`w32_enterFunc`: a defined callee has fresh operands and labels, zero extra locals, and a `w32_funcLabel`; an import starts `w32_pending` with `w32_importId`. `w32_frameDone`, `w32_returnStep` and `w32_resume` deliver results from return or fallthrough through `w32_toCaller`, `w32_afterStart` or `w32_afterRequest`; `w32_request` packages the resolved optional invocation. |
| Allocation and boot (`init.mm0`) | [Allocation][alloc], [instance index spaces and exports][allocmod], [active segments][act], [table.init][tableinit], [memory.init][meminit], [instantiate and invoke][instantiate] | `w32_allocStore` allocates zero memory, a null table and normalized global cells once. `w32_boot`, `w32_bootElems`, `w32_bootData` and `w32_bootStep` sequence active elements before active data, each in declaration order. `w32_bootElemStep`/`w32_bootDataStep` use `w32_initSegment` for whole-segment writes with natural bounds, including empty segments. OOB traps before dispatch; no segment instances remain for runtime use. `w32_exportRequest`/`w32_resolveRequest`/`w32_bootInvoke` resolve the optional named function request, then enter module start if present. Start must have `[] -> []` and return successfully before the external entry runs. With neither, successful boot completes with no results. |
| Imported calls (`host.mm0`) | [Abstract host code][hostcode], [host outcomes and contract][hostprose] | `w32_hostInput`, `w32_hostReply`, `w32_hostIO`, `w32_hostStep`; `w32_hostContinue`, `w32_hostReturn`, `w32_hostExit`, `w32_hostTrap`, `w32_hostAbort`. The event and action protocol is a local embedding choice, described below. |
| Trace adapter (`machine.mm0`) | Local design on [`model/trace.mm0`](../../trace.mm0), not a SpecTec judgement | `w32_step` dispatches the raw live-state relations, including `w32_doneStep`; `w32_steps` packages `(state, (event, next state))`; `w32_starts` is the raw boot singleton and `w32_traces` collects its histories for a fixed module, host and optional request. |

## Validation and admission

| Family | Pinned source | Realization and choices |
|---|---|---|
| Source bounds and signatures (`effects.mm0`) | [Lists][lists], [names and indices][namesidx], [binary locals][binarylocals], [binary `br_table`][binarybrtable] | `w32_list` bounds source lists to u32 length. This includes parameter and result lists via `w32_widths`/`w32_sigOk`, expanded extra locals, segment payloads and `br_table` arms. Imports and definitions are bounded separately. `w32_vec` only requires finiteness: no syntax-list cap on instruction sequences, combined contexts or certificates. Runtime memory is not a syntax list and can reach exactly 2^32 octets. There are no engine-specific limits on locals or code. Retained indices must fit in u32 even if the derived context is longer. |
| Instruction effects (`effects.mm0`) | [Numeric typing][vnum], [numeric syntax][numops], [memory typing][vmem], [alignment][align], [parametric typing][vparam], [variables][vvars], [calls][vcalls] | `w32_numEffect` checks supported tags, widths, constants and conversions. `w32_memEffect` requires memory 0, legal packed/full widths, u32 offsets and alignment exponents, with `2^alignment <= access width in octets`. `w32_varEffect` checks variable presence, global mutability, and select types. Explicit select produces the annotated width; unannotated select can use bottom when both candidate types are bottom. `w32_callEffect` resolves a present function or expected type and requires table 0 for indirect calls, with an i32 selector. Tail results must match the enclosing function's results (`w32_transferOk`). |
| Operands and transfers (`effects.mm0`, `typing.mm0`) | [Bottom and subtyping][vsub], [unreachable][vparam], [branches][vctrl], [returns and tail calls][vcalls] | `w32_stack`, `w32_sub` and `w32_pop` use i32, i64 and typing-only bottom (`mz`); a pop must have the right arity, with bottom matching any required slot. `w32_effect` gives fallthrough effects, including `br_if` consuming the condition and restoring the label's declared types. `w32_transferOk` checks the operands of `br`, `br_table`, `return` and tail calls. These transfers and `unreachable` allow any well-formed, u32-length type vector for the suffix (`w32_suffixOk`); they do not skip validation of dead code. `w32_labelAt` requires a present depth. `w32_tableArgs` checks one common argument subtype against **every** target, including the default: arities must agree, but differing widths may share a bottom slot. Known widths still have to match. |
| Structured bodies and sequencing (`typing.mm0`) | [Block types and control typing][vctrl], [sequence and expression typing][vseq], [function bodies][vfunc] | `w32_blockType` accepts an inline signature of zero parameters and at most one result; otherwise the signature must occur at a u32 type index. `w32_structured` checks isolated bodies (both arms of `if`) from declared parameters to results; the new label expects results for block/if and parameters for loop. `w32_jdg` records labels, code, input and required output. `w32_prior` requires an actual earlier row; `w32_rowOk` checks each row, including the same-code `w32_frameOk` premise for framing and subtyping. `w32_bodyOk` requires a finite certificate rooted at empty operands with the function result label and parameter-then-extra locals, all defaultable integers. |
| Module declarations (`validation.mm0`) | [Module validation][vmodule], [definitions and start][vdecl], [limits][limits], [imports and exports][vimex], [external function type][vexternal] | `wasm32_valid M` checks all types and `w32_funcsOk` checks type indices and defined bodies. `w32_resourcesOk` checks optional table length and memory page limits. `w32_globalsOk` checks every cell's integer value and mutability. `w32_elemOk`, `w32_elemsOk` and `w32_dataOk` check resource presence, u32 offsets, every element entry (null or present function) and octet payloads. Segment fit is a boot check, not validity. `w32_exportIndexOk` and `w32_exportsOk` check kinds, indices and name uniqueness across kinds. `w32_startOk` requires `[] -> []` if start is present, including an imported start. |
| Linking and request (`validation.mm0`) | [Instantiation and typed invocation][instantiate], [external function matching][externmatch] | `w32_linked M O` requires `w32_offer` membership for every import: module name, field name and structural signature. `w32_requestOk M Q` allows no request, or a named function export with declaration-order arguments of exactly its parameter types. The offer set and named request protocol are local embedding choices. |

Both sides of a declarative [instruction type][instrtype] are
[result types][resulttype], hence [lists][lists] of length strictly below
2^32. `w32_stack` applies that limit to each side of a certificate row and
to instruction effects via `w32_effect` or `w32_pop`. In `br_table`, the
single pop checks the selector **and** the common argument vector together.
The selector also counts in `br_if`, `if`, `call_indirect` and
`return_call_indirect`. A bottom operand still occupies one slot.

The certificate uses bounded head/suffix judgments with implicit framing
of a fallthrough head ([composition note][vseqprose]). It can also frame
a whole sequence over an unchanged bottom vector using an earlier row
for the same code ([frame and subsumption][vseq]). The outer input may be a
subtype of the framed input, and the framed output a subtype of the outer
output. Thus, even a maximum-length result vector can be preserved around
`const; drop` without an oversized intermediate judgment. A head/suffix
composition that needs an oversized intermediate and cannot frame it away
has no such certificate. This is not a cap on the [appendix algorithm's
operand stack][valstack] or any runtime stack; no equivalence with the
algorithm at the arity boundary is assumed.

`w32_starts Q` always supplies the raw boot state, even for an invalid module
or request. `wasm32_starts M O Q` supplies the same singleton only when
`wasm32_valid M`, `w32_linked M O` and `w32_requestOk M Q` hold; otherwise it
has no start. `w32_traces M H Q` and `wasm32_traces M O H Q` both use
`w32_steps M H`. Admission neither suppresses active-segment bounds traps nor
start traps; it leaves the step rules unchanged. The fixed offer set `O` is
independent of the fixed runtime reply relation `H`; an offer does not promise
an accepted reply.

## Host and resource policy

`H` is one relation fixed for the run, not a fresh choice of host per step.
Its input is import identity (function index plus module/field names), structural
signature, declaration-order arguments, current memory octets and an opaque
per-invocation token (initially `mz`). A reply offers a same-length octet
vector, one event or silence, and an action. Continue retains the pending call
with the supplied token; return checks result types and resumes its continuation.
This allows a later host policy to perform multiple Linux-shaped read/write
interactions within one import. Exit emits a Linux-shaped exit and ends the run;
host trap emits the distinct semantic trap and ends the run. Host abort is a
separate action: only silence and terminal state `mz` are accepted. It retains
prior events without emitting a trap or completion. Continue and return
preserve the table and globals. The [Linux event definitions][linux] are
reused for event shapes, including counts and errors; the shapes do not enforce
buffer addresses, correspondence between event bytes and memory changes, or
an import's meaning. See [WASI Preview 1](WASI.md) for a concrete policy.

Normal completion enters `w32_done A` (state tag 3) after the external request
returns, after start returns with no request, or after initialization if there
is neither start nor request. Its only step emits `w32_doneEvent A` (`pr u4 A`)
and reaches `mz`. `A` is the declaration-order result vector, empty without a
request.
For an imported return, any read/write event on that return precedes the
completion event. A host exit ends with its Linux-shaped event, not completion.
Instruction/boot traps and explicit host traps emit `w32_trapEvent` (`pr u2 mz`)
and end without completion. The terminal state `mz` alone does not imply success.
Completion is not Linux exit status 0, including for WASI `_start`.

An admitted non-tail invocation (including start and external entry) or an
admitted import invocation may end silently at `mz` instead of entering the
callee. This hides [implementation resource exhaustion][exhaust] from trace
histories; an embedder may report it as an implementation-specific error.
It is not a `w32_hostTrap`. There is no numeric frame budget. If a host start
returns and the ensuing external entry exhausts, any read/write event from the
start's return is still emitted; exhaustion itself emits nothing.

Tail calls discard the current frame and reuse its continuation. A tail call to
a defined function has no invocation-exhaustion alternative. The [tail-call
guarantee][tail] concerns the number of active calls; an admitted tail call to
an import may exhaust for other implementation resource limits. Failed indirect
resolution traps before any exhaustion choice.

## Boundaries and future obligations

The input is normalized before this machine: no text decoding, a binary one only
for the files of `binary.mm0`, no constant-expression evaluator, no dynamic
linker or general instance graph, and no reentrant or repeated external
invocation protocol. There is at most one
memory32 and one fixed nullable function-index table, both implicitly index 0.
Only function imports are modeled. Floating point, SIMD/relaxed SIMD, threads
and atomics, memory64/multi-memory and other table indices are out of scope.
There are no general reference values, GC, typed/recursive type hierarchies,
`call_ref` or `return_call_ref`, exceptions/tags, or runtime table instructions.
Passive/declarative segments and runtime `memory.init`, `data.drop`,
`table.init` and `elem.drop` are not modeled; active boot writes cover only
their initialization effect.

There is no host totality requirement or progress premise or proof. Malformed
raw input or a pending import with no accepted reply can have no raw step;
a host graph edge is not accepted unless it meets the reply checks.
In either trace relation, a live state with no step is `run_ub`: `run_step`
permits arbitrary events, not a fallback trap. Terminal `mz` has no further
steps and is not UB.

The intended compiler statement is `refines (wasm traces) (YAIR traces)`:
every observable Wasm output history must be allowed by the YAIR input; if the
YAIR input has the empty history, the Wasm output must have it too. Neither
normal completion nor freedom from silent divergence follows from that
predicate. Histories include prefixes, so absence of a completion event does
not identify a particular outcome. The trace interface will also need to account
for the Wasm trap and completion events: bottom YAIR emits Linux-shaped events,
not those tags. This stage does not formalize or prove such a refinement.

[pin]: https://github.com/WebAssembly/spec/tree/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0
[mod]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.4-syntax.modules.spectec#L5-L47
[types]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.2-syntax.types.spectec#L114-L138
[limits]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.1-validation.types.spectec#L209-L230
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
[vconst]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L635-L694
[lists]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.1-syntax.values.spectec#L79-L82
[instrtype]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.0-validation.contexts.spectec#L14-L15
[resulttype]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.2-syntax.types.spectec#L102-L103
[vseqprose]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/valid/instructions.rst#L1357-L1366
[valstack]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/appendix/algorithm.rst#L144-L164
[namesidx]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.1-syntax.values.spectec#L85-L114
[binvalues]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.1-binary.values.spectec#L7-L77
[bintypes]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.2-binary.types.spectec#L7-L102
[bininstr]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.3-binary.instructions.spectec#L7-L351
[binmodules]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.4-binary.modules.spectec#L9-L175
[binarylocals]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.4-binary.modules.spectec#L123-L131
[binarybrtable]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/5.3-binary.instructions.spectec#L31-L39
[typegroups]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/1.2-syntax.types.spectec#L103-L123
[defmatch]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.2-validation.subtyping.spectec#L173-L186
[vsub]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.2-validation.subtyping.spectec#L110-L128
[vnum]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L510-L528
[vmem]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L406-L423
[vparam]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.3-validation.instructions.spectec#L16-L37
[vdecl]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L20-L93
[vimex]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.4-validation.modules.spectec#L96-L129
[vexternal]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.1-validation.types.spectec#L249-L252
[externmatch]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/specification/wasm-3.0/2.2-validation.subtyping.spectec#L245-L247
[hostprose]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/exec/instructions.rst#L388-L433
[tail]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/syntax/instructions.rst#L119-L127
[exhaust]: https://github.com/WebAssembly/spec/blob/9d36019973201a19f9c9ebb0f10828b2fe2374aa/document/core/appendix/implementation.rst#L128-L149
[linux]: ../../yair/bottom/linux_amd64.mm0
