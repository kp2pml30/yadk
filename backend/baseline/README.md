# The baseline compiler

A compiler from records to an x86-64 ELF for Linux or a WASM module for a WASIp1 host, written in M-YAIR (`frontend/myair`). 1 loop with a table of
rows lowers a program of the Lisp's dialect, of YAIR with objects, or of YAIR's bottom subset. It reads the program from stdin once and in order,
and writes to stdout:

	baseline <PROGRAM >ELF

It exits with 0, with 1 for a program that it refuses, and with 2 if Linux fails or the input has 2^32 octets or more. Nothing here is proved yet; the
tests compare it with `bl-image`, `ol-program` and `lz-lower`, and what a module does with what the ELF does.

## Try it

`lisp.sh` takes a program of the Lisp to an ELF. The expander and the 1st pass of today make the records, the compiler here does the rest. `hello.scm` is

	(define (greet who) (print "Hello, " who "!"))
	(define main (greet "world"))

and from the root of the repository

	export BASELINE=/tmp/baseline
	backend/baseline/lisp.sh backend/baseline/hello.scm /tmp/hello /tmp/hello.d
	/tmp/hello

prints

	714776 octets of records to 324232 octets of ELF in 3.870 ms
	Hello, world!

The time is that of the baseline alone, with its start and all input and output; the middle one of 7 runs, 3.7 to 4.5 ms. The program, its library, the runtime and the
[collector](../../libs/yair/yart/heap_v01/README.md) are all in there. The first run also builds the compiler as the file `BASELINE`, which takes about 20 s; delete that file when the sources change.
`example/lisp/queens.scm` works as well. With `HEAP=none` there is no collector: `hello` has 225928 octets then, and memory only grows.

With `--wasm` in front of the other arguments it is a module, with the runtime for WASIp1, to run as `wasmtime /tmp/hello.wasm`:

	753064 octets of records to 223861 octets of WASM in 3.407 ms

That is the middle one of 7 runs too, 3.4 to 3.7 ms. Without a collector it has 151475 octets.

`wasmtime --dir=. FILE.wasm` lets a module use the files of the current directory. Paths are as in wasi-libc: the current directory is `/`, so `a`, `./a` and `/a` are
the same, and of the directories that the host gives, as `--dir=HOST::NAME`, the one with the longest name that the path starts with counts. A path below none of
them gives `(Err denied)`, and so does one that leaves its directory, by `..` or a link. All else is as on Linux as far as the host has it: wasmtime gives `(Err kind)`
for `sync` and `seek` of a directory, and of a stream that is a file.

`/tmp/hello.d` has the records in between as text: `rank-2` is the input, `rank-1` and `rank-0` are what the same compiler writes for the outputs 2 and 1. A field
that is 0 is left out, also where 0 is a name. This lambda, which returns a variable of its environment, is block 494:

	lambda-block b=494
		variable a=2
		return b=1 c=2

In rank 1 the environment is an object, and the names are 3 higher:

	block b=494 [any any any]
		to-any a=4 b=1
		const n=64 a=6 v=1
		get a=5 b=3 c=6
		jump b=26 [5 4 2]

In rank 0 it is an address, and the first 2 names are the state of the collector's thread and the marks of a new object:

	block b=495 [64 64 64 64 64]
		zext n=64 a=6 b=3
		const n=64 a=8 v=1
		const n=64 v=16
		add n=64 b=5
		load n=8 a=7
		jump b=27 [1 2 7 6 4]

## The input

Words of 8 octets, the lowest octet first: 8 for the header, then the records.

| Word of the header | |
|---|---|
| 0 | The version, 1 |
| 1 | The number of blocks |
| 2 | The rank: 0 for the bottom subset, 1 for objects, 2 for the Lisp's dialect |
| 3 | What comes out: 0 is the ELF, 1 records of rank 0, 2 records of rank 1, which must be a lower rank than that of the program, 3 the WASM module |
| 4 | The block `heap-start` of the [collector](../../libs/yair/yart/heap_v01/README.md), whose `heap-make`, `heap-make-plain` and `heap-keep-0` to `heap-keep-16` are the 19 next blocks; 0 is none. Only in the ranks 1 and 2 |
| 5 | 1 if an `any` may be a small integer, else 0; only then there are the ops 114 to 116. A program of rank 0 with a 1 here is refused for a module, whose marks come with rank 0 |
| 6, 7 | 0 |

A record has the 8 words `op n e a b c d v`, then `e` words, its list. `a` is the name that the op sets, `n` a width or the octets of an access.
**What an op doesn't use is 0**, so each program has only 1 form for its order of blocks.

A block is its own record, then those of its body. A branch is followed by its 1st arm, and that by the 2nd one, which starts where the 1st has come to
its end. Block 0 comes first and has no parameters; the others come in any order. In a program of rank 0 or 1 another block may stand at the end of an
arm, before the 2nd arm: the compiler writes such records itself, for the blocks that it splits off. In a program of rank 2 that is refused.

A record names only blocks of the input, whose numbers are below that of the header.

**The end:** the input ends behind a record, when each body and each arm has its end and all blocks of the header have been there. An input
that just stops is refused, as is one that goes on.

A program of rank 0 or 1 has only records of its rank. One of rank 2 has blocks of rank 2 and of rank 1, for the runtime, and each block has 1 rank.
With a collector there are blocks of rank 0 too, which are the collector.

### Rank 0

| Op | Uses | |
|---|---|---|
| 0 | `b` list | Block `b`. The list has the width of each parameter, 0 for an address in the code. The parameters are the names from 1 on |
| 1 | `n a v` | The constant `v` |
| 2 | `a b` | The address of block `b` |
| 3, 4 | `n a b c` | `b + c`, `b - c` |
| 5, 6 | `a b c` | `b = c`, `b < c` |
| 7, 8 | `n a b` | `b` with the width `n`, wider or narrower |
| 9 | `n a b v` | `b << v` |
| 10 | `a b v` | `b >> v` |
| 11, 12 | `a b` | An address in the code to a word, and back |
| 13 | `n a b v` | `n` octets at `b`, a value of `8 * n` bits, with the order `v`: `na`, `rlx` or `acq`. Here, in 14, 125 and 126, and in 77 and 78 below `n` is 1, 2, 4 or 8 |
| 14 | `n b c v` | The lowest `n` octets of `c` to those at `b`, with the order `v`: `na`, `rlx` or `rel` |
| 15 | `b c` | The memory at `b` is forgotten, `c` octets |
| 16 | `a b c d v` list | Linux's call `v`, below 2^31, with the arguments `b c d` and the one in the list, if there is one. `read` is the call 0 |
| 17 | `a b c d` | Linux's `write`: the file, the address, the octets |
| 18 | `a b` | Linux's `mmap` of `b` octets |
| 19 | `b` | A branch: the 1st arm if `b` is 1 |
| 20, 21 | `b` list | A jump to block `b`, or to the address `b`, with the names in the list |
| 22 | `b` | The exit with the status `b` |
| 23 | `n a b c` | `b * c` |
| 24, 25 | `a b c` | The quotient of `b` by `c`, and the rest, without signs. A `c` of 0 ends the program with a signal |
| 26, 27, 28 | `a b c` | And, or, exclusive or |
| 29, 30, 31 | `n a b c` | `b << c`, `b >> c` with zeros, `b >> c` with the sign. `c` is taken modulo `n` |
| 32 | `n a b v` | `b >> v` with the sign, only the sign from `n` on |
| 33 | `n a b c` | `b < c` with signs |
| 34 | `n a b` | `b`, of 32 bits, with its sign and the width `n` |
| 35, 36 | `n a b c` | The quotient of `b` by `c`, rounded to 0, and the rest, with signs. A `c` of 0 ends the program with a signal. With the least number by -1 it may do anything |
| 117 | `n a b v` | The float `b`, by `v`: 0 `ceil`, 1 `floor`, 2 `trunc`, 3 `nearest`, 4 `sqrt` |
| 118 | `n a b c v` | The floats `b` and `c`, by `v`: 0 `add`, 1 `sub`, 2 `mul`, 3 `div`, 4 `min`, 5 `max` |
| 119 | `n a b c v` | The floats `b` and `c` compared, 1 bit, by `v`: 0 `eq`, 1 `ne`, 2 `lt`, 3 `gt`, 4 `le`, 5 `ge` |
| 120 | `n a b v` | `b`, of 32 or 64 bits, with the width `n`, by `v`: 0 an integer with a sign to a float, 1 one without a sign, 2 a float to an integer with a sign, 3 to one without, 4 a float to one of the other width |
| 125 | `n a b c d v` | The `n` octets at `b`, and if they are `c` then `d` comes there, as 1 step. `v` is the order, and 8 times the one for when they aren't `c`, `rlx` or `acq` |
| 126 | `n a b c v` | The `n` octets at `b`, and something else comes there, as 1 step. `v` is the order, and 8 times 0 for `c`, 1 for the sum with `c`, 2 for `and`, 3 for `or` |
| 127 | `v` | A fence of the order `v`: `acq`, `rel`, `acq_rel` or `sc` |
| 140 | `a b v` | The address of entry `b` of the image, below 512, with the shape `v`, see below. The first 8 are fixed and have a `v` of 0 |

**Floats** are words of 32 or 64 bits with the bits of the float; `n` is 32 or 64, the width of `a`, but for 119 that of the operands. The ops mean what those of WASM 1.0 with these names mean,
also for -0, and round to the nearest float, ties to even. A NaN as the result may be any that WASM allows there, so another one in an ELF than in a module, but never a signalling one. The numbers 2 and 3 of 120 round to
0, and are only for a float whose integer fits: for others a module ends with a trap, and an ELF goes on with any number. `neg`, `abs`, `copysign` and `reinterpret` are ops on words. An ELF with 117 needs
a processor with SSE4.1, unless `v` is 4.

**Orders** are those of `docs/spec/yair/core.yamd`, with the numbers of `model/memory/exec`: 0 `na`, 1 `rlx`, 2 `acq`, 3 `rel`, 4 `acq_rel`, 5 `sc`. 125 and 126 have 1 to 4. With an order other than `na` the
address is a multiple of `n`, and `c` and `d` have `8 * n` bits. The code has each access at its place, also a load whose result isn't used. In an ELF `rlx`, `acq` and `rel` accesses are the instructions of `na`,
the updates have `lock`, and only the fence `sc` is an instruction. A module has 1 thread and no shared memory: an update is a load and a store, and a fence is nothing. The cells of an ELF
for names without a register are at 1 place for the program, so the code is not yet for more than 1 thread.

### Rank 1

The ops of rank 0 but 140 with 37 more, those on floats with 4 more, so 121 to 124, and 125 to 127 with 3 more. A block's list has 2^63 for a parameter that is an object. 48 (`b` to `a`) takes a word or an address in the code to
the type of objects, 49 takes such an address back.

| Op | Uses | |
|---|---|---|
| 74 | `a` | The empty object |
| 75 | `a b c` | The slot `c` of `b` |
| 76 | `b c d` | `d` to the slot `c` of `b` |
| 77 | `n a b c v` | `n` octets of `b` from `c` on. With `v` 1 the first one is `c` octets behind the address of `b`, as in a span, and `b` may be the empty object for raw memory |
| 78 | `n b c d v` | `d` to the `n` octets of `b` from `c` on, with `v` as in 77 |
| 79 | `a b c d v` list | A new plain object of as many slots and octets as the names `a` and `b` say. It goes on in block `c` with the object and the first `v` names of the list, or without memory in block `d` with the other names |
| 112 | `b c d` | Seals the new object `c`, which has 2 slots and no octets: it holds the object `d` then, for the block `b` that stands for a list of unsealers |
| 113 | `a b c d v` list | If `a` is sealed for the block `b`, it goes on in block `c` with the object inside and the first `v` names of the list, else in block `d` with the other names |
| 114 | `a b` | The small integer `b`, of 30 bits, as an object |
| 115 | `a b` | Whether the object `b` is a small integer, 1 bit |
| 116 | `a b` | The small integer that the object `b` is, 30 bits, or 0 if it is none |
| 131 | `a b` | The Klass of `b`, whatever `b` is |
| 132 | `a b` | Whether `b` is an address in the code, 1 bit |
| 133 | `a b` | The flags of the Klass `b`, 3 bits |
| 134, 135 | `a b` | How many slots and how many octets `b` has |
| 136 | `a b` | How many octets the first octet of `b` is behind its address, 0 for the empty object |
| 137 | `a` | The Klass of all plain Klasses |
| 138 | `a b c d v` list | As 79, but what is made is a plain Klass for such objects |
| 139 | `a c d v` list | As 79, for an object of the plain Klass `a` |

The small integer `x` is the word `2 * x + 1`. The address of an object is a multiple of 8, and an ELF with small integers has a `nop` in front of a block that would be at an odd
address, so no other word has the lowest bit. In a module with them an address in the code becomes `4 * word + 2` where it becomes an object, since the memory
of a module has addresses as low as its blocks have words.

**Klasses:** objects are as in [heap-v01](../../docs/spec/bottom/heap-v01.yamd). The address is that of the header, which is the address of the Klass and has the marks in its low 3 bits; the slots are behind it, then the
octets. The 2nd word of a Klass is the shape of its instances: the flags times 2^61, the slots times 2^32, the octets. An object without slots and octets is one of its own, not the empty one.

An access of octets has to know the number of slots, so each one loads the header and the shape, unless `v` is 1. Names from 4093 on are refused: the ops use them in the middle of a body.

**The image** is up to 512 entries of 2 words, only to read, at an address that is known from the start: behind the cells in an ELF, below 1 MiB in a module. It has the Klass of all Klasses, that of plain Klasses, those of
addresses in the code, of small integers and of sealed objects, and stand-ins for the empty object, an address in the code and a small integer, so that 131 reads a header of each. From entry 8 on it has 1 plain Klass
for each pair of counts that some 79 has as constants. A pair that finds the image full gets a Klass at run time, as counts do that the compiler doesn't know. A program without objects has no image.

**With a collector** 79, 138 and 139 take a free cell of the thread, if the compiler knows the counts and the cell has at most 8192 octets; for 138 it always does. Without a free one, or with other counts: if the list
has at most 16 names, all of objects, and none for the failure, a `heap-keep-N` of the collector does the rest. Else the names of the list are kept in the state of the thread meanwhile, objects apart from words, and
`heap-make` or `heap-make-plain` makes the object. Then names from 4090 on are refused in the list, as are more than 8192 of them and those wider than 64 bits.

### Rank 2

First 83, which is there once, then exactly `v` constants for the slots 1, 2 and so on, then 89, then the blocks 84 and 85. The runtime's blocks may
stand before 83 and between the blocks. Blocks 0 to 27 are those of `frontend/lisp/runtime/linux_amd64.yair` in their order, as the output jumps to 1, 2, 6, 26
and 27 by number, so 83 to 85 only take higher ones. Slot 0 is the runtime's own, for its table of symbols, and no op may name it. The slots 1 to 55 have
the constants of `lz-known` in `frontend/lisp/lower/lower.scm`, which the runtime reads, so `v` is at least 55, `run-constants`. In a body the names are
counted from 0 without a gap; the lambda's or
frame's own ones come first.

| Op | Uses | |
|---|---|---|
| 83 | `b v` | The start as block `b`, with `v` constants |
| 86 | `c v` | The constant in the slot `c` is the small value with the word `v`. If word 5 of the header is 1, an even `v` is the small integer `v / 2`, not an object, and 13, which is `#f`, is in the slot 13 and nowhere else |
| 87 | `b c d v` | It is an object of the kind `v` with the constants in the slots `b` and `d`, which come before it |
| 88 | `c v` list | It is `v` octets, 8 in each word of the list, whose last one is not full |
| 89 | `b` | The program begins with the block `b` |
| 84 | `b` | Block `b` for a lambda: 0 is the environment, 1 the continuation |
| 85 | `b` list | Block `b` for a frame: the value, the environment, the continuation, and as many names as the list has words |
| 90 | `a b` | The constant in the slot `b` |
| 91 | `a b c` list | The variable `c` of the environment that is as many frames around `b` as the list has words |
| 92 | `a b` | Whether `b` is false: by the word 13 in it, or, if word 5 of the header is 1, by being what the slot 13 has |
| 93 | `a b c v` list | A closure of block `b` with the environment `c`. `v` is twice the number of its arguments, 1 more if it takes others too |
| 94 | `a b v` list | The environment of a group of `v` lambdas, inside of `b`. Exactly `v` times 95 follow |
| 95 | `b c d v` list | A closure as in 93 with the environment `c`, the name of the group, to the slot `d` of that: 1, 2 and so on |
| 96 | `a b v` list | A continuation: block `b` and the first `v` names of the list |
| 97 | `b` | A branch |
| 98 | `b c` | `c` to the continuation `b` |
| 99 | `b c v` list | `b` with the first `v` names of the list and the continuation `c` |
| 100 | `a b c` list | The environment `b` with a frame around it that has the value `c` as its variable 0 |
| 101 | `c v` list | The constant in the slot `c` is an integer outside of 30 bits: a number `N` where `v` is 2, `-1 - N` where it is 10. The list has the digits of `N` of 32 bits, the lowest one first and the last one not 0 |
| 102 | `b c` | The constant in the slot `c` is the symbol whose name is the octets in the slot `b`, which come before it |

**Words that are only paid for** are 0: a list has 1 for each frame or name that the lowering has to go through, so the output is
linear in the input. For 85 and 91 that is the whole list. 93 to 96, 99 and 100 make an object and take each name of the body along,
so their lists have 1 word for each of these, behind the `v` names of 96 and 99.

## WASM

The module does what that of `backend/wasm` does for the same records, but its octets are others. It uses only what `model/wasm/wasm32` has, the ops on floats, and the calls on files, which `backend/wasm` lacks: there `open` in the Lisp gives `(Err io)`.

- **Blocks** are functions, in the order of their numbers whatever that of the records is, so no call waits for its address. Jumps are tail calls. The word
  of block `b` is `b + 3`, its place in the table
- **Names** are locals of type i64, only as many as a function uses. A constant below 2^47 has none: each use has its value
- **An arm** has no place where it goes on, so a branch is `if`, the 1st arm, `else`, `end`, the 2nd arm. Arms in 2nd arms aren't nested
- **Blocks in an open arm:** the code of a function is a chain of pieces in the order of the input. At the end the module is written behind them, each
  piece copied once. So the arena has room for the code twice
- **Types:** 1 for each number of parameters that is used, paid by the block or jump that needs it first. One for each number up to the largest would not be linear in
  the input
- **Memory:** 1 MiB that the program never gets, then `memory.grow` for 18. Without a collector the heap of rank 1 has 4 GiB less 2 MiB, or nothing if the host has a limit below that. Records of rank 0 that come from a program
  of rank 1 or 2 are for an ELF: they ask for the 2^40 octets of its heap, which no module gets, and tell objects from addresses in the code by the places of an ELF
- **Addresses** are taken modulo 2^32, so an access or a jump outside of what the program may use can hit something else instead of a trap
- **Calls:** 16 with a list calls the import `v` with the names of the list as its operands, each cut to the width that the function takes, and gives the errno: 0 `fd_read`,
  1 `fd_write`, 3 `path_open`, 4 `fd_close`, 5 `fd_sync`, 6 `fd_seek`, 7 `fd_prestat_get`, 8 `fd_prestat_dir_name`, 9 `fd_fdstat_get`, 10 `fd_filestat_get`, 11 `fd_readdir`, 12 `path_create_directory`, 13 `path_remove_directory`,
  14 `path_unlink_file`, 15 `path_rename`. `b`, `c` and `d` are names that say nothing. Linux's calls by
  number are not there. 16 without a list and with `v` = 0, and 17, are a whole read and write, as `bFdRead` and `bFdWrite` of the model: they give the count, or 2^64 - errno.
  All modules have all imports. 22 is `proc_exit`; for a status
  from 126 on, which a host may trap on, the program hangs instead
- **Refused** although the ELF is possible: 16 with a `v` that is no such import or another number of operands, more than 1000 parameters or arguments, more than 999,982 blocks, and more than 7,654,315 octets in 1 block. An op of rank 2 that
  makes an object while more than 996 names are set has such a block.

A jump with other arguments than its block has gives a module that is not valid, and a host refuses it.

## Refusals

A refused program gives 17 octets on stderr: 16 hexadecimal digits and a newline. The last 2 digits are the reason, those before it the number of
the record, from 1 on, or 0 for the header. The reasons, which are also all limits of the input, are in `arena.myair` under "What is refused".

What has to be checked by the compiler that writes the records, as the output may do anything otherwise:

- Types: an op on an object that needs a word, a jump with other arguments than the block has, a closure of a block for a frame
- That blocks 0 to 27 and the first 55 constants of rank 2 are the runtime's: only that they are there is checked
- That the slot `b` of 102 has octets
- That the constant of 1 fits into its width
- How many variables an environment has, and how many frames are around it (91)
- That the ops 26 to 36 are used at 32 or 64 bits, and 34 with 32 to 64
- That slots and octets are in the object, also with `v` 1 in 77 and 78
- That `b` of 133 is a Klass, and `a` of 139 a plain one
- That a slot isn't written in an object of the image, and that a list of 79, 138 or 139 with a collector has no address inside of an object
- That a name is set, in the ranks 0 and 1: some ops notice it, but `exit` doesn't

With records as output, the names and widths of the ranks 0 and 1 aren't all checked. Such records may be refused when they are read again.

An ELF has less than 2^31 octets of code, and more is refused. 700,000 records and words of lists always fit.

Refused although `ol-program` takes it: `forget` in rank 1 (52) with a name from 4096 on.

## How long it takes

The steps are linear in the octets of the input. This is by the counts below and not
proved here. A step is 1 op or jump of the compiler's own code after the lowering of M-YAIR, not an instruction of the processor and no
time. For `N` octets of input there are at most `(6600 + 512 * r) * N` steps, and a constant for the start and the end:

- 6000 for the items: a row takes at most 2048 steps and 256 for each word of its item, a call of Linux 4096, and a jump 8192 and 512 for each word. The
  record pays for all items that are made of it
- 600 for the image: a record makes at most 1 object, which looks for its entry up to 3 times, each time past at most 504 others with 25 steps for each. That is 37,875 for 64 octets
- `r` is 1 turn of the loop that patches the places which wait for a block. An octet of input becomes at most 256 octets of ELF, and each of these is counted
  as 2 places

For WASM nothing waits for a block, and `r` is 0. The end takes a constant for each block, each type and each piece, of which an arm makes at most 1, and
2 turns of loops for each 8 octets of code.

This is a bound for the worst input, with round numbers, and far from what a program takes: most rows have 60 to 800 steps, and a place that waits has 4
octets of its own. Only times were measured, no steps: the 3.870 ms of `hello` are 5 ns for each octet of records.

## Files

- `arena.myair`: the input, the ops, the state, the limits, the used fields of each op
- `loop.myair`: the loop, the blocks and arms, and the output as records
- `amd64.myair` or `wasm.myair`, `objects.myair`, `lisp.myair`: the rows of rank 0, 1 and 2
- `start.myair`: stdin; `alone.myair`: from there to the compiler; `main.myair`: stdout, exits
- `parts.myair`: the sizes of the arena's parts, written by `parts.scm` from the rows. An ELF from rank 0 or 1 gets 105 octets of address space for each octet of
  the input, all else 265
- `lisp.sh`, `records.scm`, `hello.scm`: a program of the Lisp through all of it. `records.scm` takes the encoder of the tests
- `tests/atomics.myair`, `tests/contended.myair`, `tests/atomics.sh`: each atomic op with 1 thread, in an ELF and in a module, and with 2 processes that share memory, in an ELF
- `proof/`: what the records mean, and the code of the compiler as terms, see its [README](proof/README.md). `tests/code.sh` writes the code again after a change of the source
- `tests/check.sh [YA-ELAB [COUNT [SEED [all]]]]`: all tests but that of the sizes, which is `tests/parts.sh`. They need a wasmtime, `WASMTIME` or
  that of the PATH
