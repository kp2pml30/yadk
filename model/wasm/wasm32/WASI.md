# WASI Preview 1 command crosswalk

This is a project subset and observation policy, not full ABI conformance
or a proof about any host. ABI paths refer to [WebAssembly/WASI `wasi-0.1`
at fae981bae14809d91f9bc2d63852d461f331d161][abi].

## Interface and admission

- `wasi_abi.mm0`: the normalizer uses literal UTF-8 octets without terminators
  for **all** names (preserve and reflect equality). `wp1_offers` matches only
  `wasi_snapshot_preview1` and the three field/signature pairs, independent of
  type and import indices. See `preview1/witx/wasi_snapshot_preview1.witx:11`,
  `:211-219` (read), `:289-300` (write), `:462-469` (exit).
- `preview1/witx/typenames.witx:8,38-195,283-307,606` defines size, errno,
  fd, vector types and exit code. `tools/witx/src/abi.rs:456-468,482-485,515-534`
  lowers handles, u32 and pointers to i32, lists to pointer/count, and the
  expected result to an extra pointer plus an i32 return. Thus `wp1_args`
  takes `(fd, iovs, iovs_len, result)` in that order; exit takes just a code.
- `application-abi.md:17-30,46-59`: `wasip1_command` requires a valid linked
  module exporting its own memory zero as `memory` (possibly zero pages) and
  `_start: [] -> []`. No imported memory. We do not check the additional
  export restrictions or require `__indirect_function_table` (no function
  pointers here). We model fd numbers, not stream state, rights or preopens;
  no filesystem, argument, environment or clock operations.
- `wasip1.mm0`: `wasip1_traces` uses these admitted boots with fixed `wp1_host`.
  The core start section runs first and can itself use these imports; only
  after successful instantiation is `_start` invoked. Its normal return emits
  `w32_doneEvent mz`, **not** exit 0. Core traps and exhaustion are unchanged.

## Logical I/O

- `preview1/docs.md:471-506`: eight-byte descriptors, aligned to four, hold
  a buffer pointer and byte length at offsets 0 and 4. `wasi_iovec.mm0` uses
  little-endian u32 words throughout. The internal `foldVal` processes entries
  in order, starting at offset zero. No address, product or sum wraps. A zero
  count needs no list access; an empty buffer need not have a valid pointer.
- `wasi_io.mm0` follows `model/yair/bottom/linux_amd64.mm0:4-17` (local path).
  One logical operation, not one event per entry. For a valid list even a
  short or zero transfer retains the entire joined request: all write bytes
  or the read capacity N. `N + 4096 <= 2^64` separates counts from encoded
  errors. Only a count fitting u32 can produce ABI success. The model does
  not emulate implementation-specific overflow or syscall limits.
- Writes gather from pre-call memory. Reads scatter a joined vector in list
  order (later entries win); only the first R octets are known on a count R,
  none on Linux error. The event reports that prefix or empty error data,
  not the final contents of possibly overlapping buffers. Each descriptor
  can be cached from the original memory or fetched from the evolving one.
  This deliberately allows side effects even on error, not arbitrary changes
  outside read destinations. The successful four-byte count store is last,
  even over descriptors or buffers. Failure skips that store; aliased bytes
  can still change. See `tools/witx-docs.md:40-58`, `tools/witx/src/abi.rs:748-782`.
- Before or after I/O, the host may return any nonzero Preview 1 errno
  (1-76), independently of Linux error numbering, or abort silently.
  `w32_hostAbort` ends the run with no event, not a return, trap or exit.
  Neither rejection nor abort erases a preceding I/O event or its effects.
- Visible fd traps are permitted exactly for `wp1_fault` at call time:
  either the list or result pointer is not four-byte aligned, the complete
  `8*K`-byte list or four-byte result is out of bounds, or any nonempty
  buffer is out of bounds. Buffers need no alignment. For K=0 the list
  may start at memory end but not beyond it without fault. These checks
  permit traps, not mandatory rejection: unaligned or unused pointers can
  still succeed where the transfer rules allow it.
- Bounds and alignment in the original memory exclude visible fd traps.
  A read clobbering a later descriptor can make a live access fail, but
  cannot introduce a call-time fault or repair one for this decision.
  Fresh token `mz` permits immediate rejection, abort or, on fault, trap.
  After I/O, `wp1_failed` uses the original bytes to authorize token `u1`
  for a visible trap; `u2` for silent abort is always available. Each token
  only delivers its outcome, without rechecking memory or repeating I/O.
  Exit always admits termination. No host totality premise or fallback UB
  is used; this is not a general progress proof.

## Host differences and policy

Evidence: [wazero v1.9.0][wz] paths under `imports/wasi_snapshot_preview1/`,
and [Wasmtime v35.0.0][wt] `crates/wasi/src/preview1.rs`.

- `tools/witx-docs.md:77-82` prescribes traps on misalignment or required OOB
  dereference; Wasmtime:1028-1047 maps those faults to traps. Wazero
  `fs.go:790-833,1274-1309` uses byte accesses and can return EFAULT even
  **after** I/O. We also accept unaligned accesses and errno rejection.
  Wazero passes guest buffers to the reader and checks errors afterwards;
  earlier writes to guest memory need not roll back. Unknown read tails
  are a conservative Linux-model choice, not a claim every host fills them.
- Wazero iterates descriptors; Wasmtime:1097-1125,633-638,1670-1680 can use
  just the first nonempty buffer, even reading before copying. An inaccessible
  suffix permits a joined prefix event: `wp1_ioJoin` allows lazy success even
  at zero bytes or a Linux error; `wp1_shortCopy` allows a fitting short copy
  when the requested range does not fit. For a detected fault, allow rejection
  or a real prefix operation followed by `wp1_failed`. Count processed
  entries, not bytes: even an empty first buffer can reach a writer (wazero
  `fs.go:1293-1306`). `wp1_failedCopy` includes consumed input even if the
  guest received only part or none. No prefix shortcut for ordinary valid I/O.
- Wazero `proc.go:29-36` takes a u32 exit code. Wasmtime:2518-2528 rejects
  codes >=126. `wp1_terminate` permits a Linux exit with the full u32 in all
  cases and additionally a trap at or above 126. It never resumes the guest.

[abi]: https://github.com/WebAssembly/WASI/tree/fae981bae14809d91f9bc2d63852d461f331d161
[wz]: https://github.com/tetratelabs/wazero/tree/96f2052f6d12cccc29193f5452c635b76d8a036d/imports/wasi_snapshot_preview1
[wt]: https://github.com/bytecodealliance/wasmtime/blob/509af9e5fb6c43f95428c3b297882bbf746faa5e/crates/wasi/src/preview1.rs
