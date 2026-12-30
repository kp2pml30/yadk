# WASIp1

The functions of `wasi_snapshot_preview1` in M-YAIR for a guest whose files are 3 streams. The streams are handles of `../yart/files`; there is no call of Linux in here, and
nothing is known of the guest but its memory. Files, after those of `../yart/files`: `wasip1.myair`

- `wasip1-make (streams rt exit arguments arguments-size k kctx)` goes on at `k (state kctx)`. `streams` has stdin, stdout and stderr in its first 3 slots, `rt` is what
  `files-start` got, and `exit (status)` is where `proc_exit` goes. `arguments` is an address in raw memory with the arguments, each with an octet 0 behind it
- `wasip1-find (state name n signature reply kctx)` looks for the function whose name is the `n` octets at the address `name`, with zeros behind them up to a multiple of 8. It goes on at
  `reply (status state code kctx)`: 0 is found, 1 no such function, 2 one of another type. The signature is 1, a digit in base 16 for each parameter and 1 for the result:
  1 to 4 are i32, i64, f32, f64, and 0 is no result
- A function gets `(m owner start size ARGUMENT ... back guest fp)`: an object with the state in slot 0; the memory of the guest as the 3 values of a `(span-pinned)`; the
  arguments; then where to go on, with `guest`, `fp` and the errno

| Function | |
|---|---|
| `fd_read` | 1 read into the first buffer that isn't empty |
| `fd_write` | All buffers, for stdout and stderr |
| `proc_exit` | To `exit` |
| `fd_fdstat_get` | A character device, for the 3 streams |
| `fd_seek` | `spipe` |
| `fd_close` | 0; the streams stay open |
| `args_sizes_get`, `args_get` | The arguments |
| `environ_*` | None |
| `fd_prestat_*` | `badf`: there are no directories |
| all others of `wasi_snapshot_preview1` | `nosys` |

A number that is no stream gives `badf`, a buffer that isn't in the memory `fault`. If something was read or written before an error, the count of that is the answer.

The state of a call is in 1 object, so a guest can only make 1 call at a time: each thread needs a state of its own.
