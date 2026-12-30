# A compiler for WASM

From a WASM module to an x86-64 ELF for Linux, in M-YAIR. The front reads and checks the module and writes records of rank 1 in 1 pass; the
[baseline compiler](../../backend/baseline/README.md) makes the ELF of them. Nothing here is proved; the tests compare it with wasmtime and `wasm-tools`.

	export WASMCC_DIR=/tmp/wasmcc
	frontend/wasmcc/wasmcc.sh IN.wasm OUT
	./OUT

The first run builds the parts of the compiler into `WASMCC_DIR`, in about a minute; delete them when the sources change. The program runs `_start`, with the functions of
[WASIp1](../../libs/yair/wasip1/README.md): stdin, stdout, stderr and the arguments work, there are no files, clocks or random numbers. A trap is a line on stderr, as
`wasm trap: integer divide by zero`, and the status 134. A status from 256 on, which Linux can't show, is 1.

	frontend/wasmcc/wasmrun.sh IN.wasm ARGUMENT ...

compiles a module the first time and runs it. `~/.cache/wasmrun` or `WASMRUN_CACHE` has the programs by the hash of the compiler's sources and that of the module.

## What it takes

WASM 1.0 with the tail calls `return_call` and `return_call_indirect`, and these limits, each refused with the offset and the reason:

- No imported memory, table or global
- At most 50000 locals and 1000 parameters of a function, and 10000000 elements of the table
- At most 2^32 octets of records, which is what the baseline compiler reads. Usual code has about 80 octets of records for each of its own, so that is a module of about 50 MB

What came to WASM later is refused with a reason of its own: `reasons.myair` has them all.
A module that isn't valid is always refused as such, also if the compiler couldn't do it anyway. For a C compiler this is `-mcpu=mvp`. `wasm-tools` writes a table with its elements
inside, `(table funcref (elem $f))`, as only a later WASM can read it; `(table 1 funcref) (elem (i32.const 0) $f)` is the same in WASM 1.0.

WASM lets an op choose the NaN that it gives, so a program that looks at the octets of one may see others than in wasmtime.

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

- Each block has 2 parameters. `ctx` is an object: slot 0 has the imports, slot 1 is for the start program, its octets the size and addresses of memory, table and stack, and
  the globals. `fp` is the address of the frame. `ctx` is never in raw memory
- A frame has the parameters, the word to return to, the other locals and the operands, 8 octets each. The frame of a callee begins at its arguments, and it gives its own `fp` back, from
  which the caller takes its own again. A result is at the start of the frame
- In a run without a jump operands and locals are names. A local is written when it is set, an operand where the run ends
- A tail call moves its arguments to the start of the frame and gives the callee the word that the caller had to return to, so any number of them needs no more stack than the largest
  frame. For a function that is imported an adapter does the return, 1 for each type
- Each function compares the end of its frame with that of the stack, which has 64 MiB. Each access of the memory is compared with its size
- Elements, data, the words for `br_table` and the start function are a chain of blocks behind the start of the instance

## Imports

The front knows no import by name. The start of the ELF makes a list of what the module needs and goes to `link` with it; `link-imports` asks `find` for each function and makes an
object for each module: the state of its maker in slot 0, then the functions. A missing function or one of another type ends the program with the status 1 before anything of the
module runs. `libs/yair/wasip1/README.md` has what a function gets. `tests/driver.myair` is another start, with a module `env`.

A start program also has the block `behind-trap`, where the program goes behind the line of a trap. If it has a block `exports`, that one gets the list of what the module exports
instead of a call of `_start`: `tests/calls.myair` makes calls that way.

## Times

`tests/speed.sh`, in ms, the least of 5 runs on a Ryzen; for wasmtime 50.0.1 the run is that of a module compiled before:

| Program | octets | wasmcc: compile | run | wasmtime: compile | run |
|---|---|---|---|---|---|
| `integers.wat`: primes, xorshift | 444 | 6 | 865 | 4 | 717 |
| `floats.wat`: Mandelbrot on `f64` | 385 | 7 | 444 | 3 | 120 |
| `calls.wat`: 331 million calls, 100 million tail calls, 50 million by the table | 363 | 7 | 751 | 4 | 996 |

A module of 833 KB from `tests/large.sh 3000` takes 186 ms to compile, 837 in wasmtime. The time to compile is linear in the module. The code is the slowest where locals change
all the time, as each is written to the frame, and with floats: an n-body program in C takes 5 to 6 times as long as in wasmtime.

## Tests

`tests/check.sh YA-ELAB [RANDOM]`: `modules`, `programs`, `traps.txt`, all ops on numbers (`ops.sh`), the bounds of the ops from floats to integers and large functions (`large.sh`)
against wasmtime; `wasmrun.sh`; small modules that must be little work (`hostile.sh`); `refused.txt`; `hosts.txt` with the imports of the tests; then random modules, `fuzz.sh` against
wasmtime and `broken.sh` for the validation against `wasm-tools`.

`tests/official.sh YA-ELAB DIR ...`: the official tests of WASM, which have to be downloaded; the script says from where. Of those of WASM 1.0 and of the tail calls 18709 commands pass
and none fails. 677 are left out, and the script says which and why:

- 441 are modules in text form, which are a test of `wasm-tools`
- 167 need an imported table, memory or global
- 37 need a function of another module, and a program has 1 module
- 32 are calls after such a module may have changed the memory or table of the one that is called

Of a refused module they only check that it is refused as not valid, not for which reason.
