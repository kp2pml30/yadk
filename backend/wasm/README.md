# YAIR to WASM

`bw-image` (`image.scm`) takes a program of the bottom subset of YAIR (`model/yair/bottom`) and gives a WASM module for a WASIp1 host,
such as wasmtime, or `None` if it refuses the program.

Proved (`elab/corpus/check.sh --test wasm-backend`):

- `bwd_lowSound` in `proof/correct.mm0`: what the file does on the host of `model/wasm/wasm32`, the program does too, in a layout whose
  words of blocks are below 2^20. A run may end in silence at any time: a host may refuse any call, and an engine may run out of stack
- `bwd_valid` in `proof/valid.mm0`: the file is a valid module, and a command for that host
- That `bw_image` in the proof is the one of `image.scm` is not proved

- **Passes:** `select.scm` makes the functions as data. `code.scm` defines that data and checks that the module will be valid;
  if it won't, the program is refused. `module.scm` writes the octets
- **Blocks** are functions, names are locals of type i64, jumps are tail calls. The word of a block is its index in the table, from 3 on
- **Memory:** the module starts with 1 MiB that the program never gets. `bMmap` is `memory.grow` in whole pages. The word of a block is
  below 2^20 and all addresses are above it
- **Calls:** `bFdRead`, `bFdWrite` and `bExit` are `fd_read`, `fd_write` and `proc_exit`. A failed read or write gives 2^64 - errno.
  Linux's `bRead` and `bWrite` are refused
- **Exit codes:** a WASIp1 host may trap on a code from 126 on, which no program of YAIR does. So for such a code the module does not
  end: it calls itself forever, in silence
- **Limits:** fewer than 2^20 - 1 blocks, fewer than 1000 parameters of a block, names below 4096

`frontend/lisp/tests/lower-wasm.sh` runs programs in wasmtime.
