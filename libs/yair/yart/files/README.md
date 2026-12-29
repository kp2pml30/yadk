# Files

The handles of [YART](../../../../docs/spec/yart/index.yamd): streams, files and directories behind 1 layout, in [M-YAIR](../../../../frontend/myair/README.md). Tested, not proved

- `layout.myair`: the slots of a handle and of its vtable, the errors, the modes, and the state that nobody else sees
- `linux_amd64.myair`, `wasip1.myair`: what is asked of the system, 1 file per platform with the same macros and blocks. Each is written for its own system: `wasip1.myair` calls
	WASIp1 and copies nothing of Linux
- `files.myair`: the operations, which are the same on both

A program has `../copy/copy.myair`, `layout.myair`, 1 of the platforms and `files.myair` in this order, and a block `no-memory ()`

## Convention

- `rt`: the object that a program passes along, 1 per thread. Its octets 0 to 7 are the address of `files-room` octets of raw memory for this thread, which the program may use
	between the calls too. No handle keeps it
- `files-start (rt k kctx)`: goes on at `k (streams directories kctx)`
- An operation: `op (sealed_descr args ... rt k kctx)`, then `k (error result kctx)`, or `k (handle error kctx)` for `open`. `error` is 0, or 1 to 8 for `err-none` to `err-io`, and then
	`result` is 0
	- `close`, `sync`, `flush`: no arguments
	- `info`, `read`, `write`, `list`: `o from n`, the octets of the object `o` from `from` on, `n` of them. `read` and `write` do at most 65536 at once
	- `seek`: `offset from`, where `from` is 0 for the start, 1 for the current position, 2 for the end
	- `open`: `p from n mode`, a path in the octets of the object `p`. `remove`, `mkdir`, `rmdir`: `p from n`. No octets are the directory itself for `open`, else `none`
	- `rename`: `p from n t q to m`, from the path in `p` to that in `q` from the directory with the sealed object `t` on
- `files-find (directories p from n next c)`: goes to `next (handle from n c)` with the directory that the path starts at, and where the rest of it is, or with `(ref_empty)`. On Linux it
	is the only one. In WASM the names of the directories are compared as `wasi-libc` does it

## Limits

- In WASM a closed stream stays open for the host, as WASIp1 can't keep its number from the next file
- 1 thread at a time per handle, as nothing guards its state: the flag that it is closed, and where `list` goes on
- `sync` of a directory gives `kind` in wasmtime
- `list` gives `full` if there is no room for even 1 name. It goes on where the last call ended, and starts over behind the end

`tests/check.sh YA-ELAB [BASELINE]`: half a minute
