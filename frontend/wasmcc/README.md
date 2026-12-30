# A compiler for WASM

From a WASM module to an x86-64 ELF for Linux, in M-YAIR. The front reads and checks the module and writes records of rank 1 in 1 pass; the
[baseline compiler](../../backend/baseline/README.md) makes the ELF of them. Nothing here is proved; the tests compare it with wasmtime and `wasm-tools`.

	export WASMCC_DIR=/tmp/wasmcc
	frontend/wasmcc/wasmcc.sh IN.wasm OUT
	./OUT

The first run builds the parts of the compiler into `WASMCC_DIR`, in about a minute; delete them when the sources change. The program runs `_start`, with the functions of
[WASIp1](../../libs/yair/wasip1/README.md). A trap is a line on stderr, as `wasm trap: integer divide by zero`, and the status 134.

## What it takes

WASM 1.0 with these limits, each refused with the offset and the reason:

- No arithmetic on floats yet. Constants, loads, stores, `reinterpret`, locals and calls with floats work, as their words
- No imported memory, table or global
- At most 50000 locals and 1000 parameters of a function, and 10000000 elements of the table
- At most 2^32 octets of records, which is what the baseline compiler reads. Usual code has about 80 octets of records for each of its own, so that is a module of about 50 MB

What came to WASM later is refused with a reason of its own: `reasons.myair` has them all.
A module that isn't valid is always refused as such, also if the compiler couldn't do it anyway. For a C compiler this is `-mcpu=mvp`.

## The parts

| File | |
|---|---|
| `reasons.myair` | Why a module is refused |
| `instance.myair` | What the front, the runtime and the start program all know: the octets of `ctx`, the list of imports, the numbers of the runtime's blocks |
| `state.myair`, `read.myair`, `sections.myair`, `control.myair`, `ops.myair`, `finish.myair`, `main.myair` | The front |
| `runtime.myair` | Traps, `memory.grow`, `clz`, `ctz`, `popcnt`, zeros for locals |
| `link.myair` | Makes the object of the imports, with a block `find` that the start program has |
| `program.myair` | The start of a program: streams of YART, WASIp1 on them |
| `runtime.scm` | The runtime with a start program to records, for the front |

## The code that comes out

- Each block has 2 parameters. `ctx` is an object: slot 0 has the imports, its octets the size and addresses of memory, table and stack, and the globals. `fp` is the address of
  the frame. `ctx` is never in raw memory
- A frame has the parameters, the word to return to, the other locals and the operands, 8 octets each. The frame of a callee begins at its arguments, and it gives its own `fp` back, from
  which the caller takes its own again. A result is at the start of the frame
- In a run without a jump operands and locals are names. A local is written when it is set, an operand where the run ends
- Each function compares the end of its frame with that of the stack, which has 64 MiB. Each access of the memory is compared with its size
- Elements, data, the words for `br_table` and the start function are a chain of blocks behind the start of the instance

## Imports

The front knows no import by name. The start of the ELF makes a list of what the module needs and goes to `link` with it; `link-imports` asks `find` for each function and makes an
object for each module: the state of its maker in slot 0, then the functions. A missing function or one of another type ends the program with the status 1 before anything of the
module runs. `libs/yair/wasip1/README.md` has what a function gets. `tests/driver.myair` is another start, with a module `env`.

## Tests

`tests/check.sh YA-ELAB [RANDOM]`: `modules`, `programs`, `traps.txt`, all integer ops on pairs of 43 values (`ops.sh`) and large functions (`large.sh`) against wasmtime; `refused.txt`;
`hosts.txt` with the imports of the tests; then random modules, `fuzz.sh` against wasmtime and `broken.sh` for the validation against `wasm-tools`.
