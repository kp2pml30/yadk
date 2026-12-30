# The heap of objects

A copying collector in [M-YAIR](../../../../frontend/myair/README.md), over the [pages](../pages/README.md) of YART. The
[baseline compiler](../../../../backend/baseline/README.md) has the one of [heap-v01](../heap_v01/README.md) instead, so nothing runs this one, and `tests/check.sh` fails

- `heap.myair`: the collector
- `linux_amd64.myair`, `wasip1.myair`: what differs between the platforms
- `linux_amd64.yair`, `wasip1.yair`: all of it with the pages, generated for `P` by this, where `wasip1` has `libs/yair/freelist/freelist.myair` before its pages:

		ya-elab -I elab -I . frontend/myair/main.scm libs/yair/yart/heap/{P,heap}.myair libs/yair/yart/pages/P.myair >libs/yair/yart/heap/P.yair

## How it works

2 halves of the same size, of which 1 is in use. When it is full, what the program can still reach is copied to the other one, breadth first and
without a stack. The old half is cleared after that, so a new object always has zeros.

If more than half is in use after a collection, or less than an eighth, it is copied once more, to 2 new halves of 4 times the size in use each, at least
4 MiB. Without memory for these it goes on with the ones it has.

## An object

An address points at the octets. The slots are below them, and 1 word in between: 2^63, the number of slots times 2^32, and the number of octets. The empty
object has no memory.

## Convention

The program makes the objects itself and calls the collector only if there is no room.

- `heap-start (ret)`: goes on at `ret (free limit)`. Exits with 2 without memory
- `heap-collect (free limit wanted roots-end ret)`: goes on at `ret (free limit)` as well. `wanted` is where `free` would have been with the new object
- `heap-keep-N (free limit n sizes made failed x0 ..)` for N from 0 to 16, the blocks behind `heap-collect`: for a program that keeps only the N objects `x0 ..`, with
  `n` = N. `sizes` is the number of slots times 2^32 and the number of octets of a new object, which is made here: goes on at `made (free limit object x0 ..)`, or
  without memory at `failed (free limit)`. So the code for all that is there once and not at each new object
- From `free` to `limit` are zeros. The word at `limit` is the address of the area, 128 KiB
- For `heap-collect` the program's objects are in the area from octet 128 up to `roots-end`, and are the new ones afterwards. All that has to stay and is no object is
	kept from the end of the area downwards
- If there is still no room afterwards, there is no memory for the object

## Limits

- 1 thread
- Less than 2^31 slots and 2^32 octets in an object; for more the program goes on as without memory. At most 8192 names beside a new one, which the compiler checks
- A slot has an object, the address of a block or a small integer, no other word. For a module with small integers these and the addresses have a mark in the lowest 2 bits, as the baseline
  compiler makes them

`tests/check.sh [YA-ELAB [BASELINE]]`: programs with objects and names of all kinds, also until there is no memory left, 6 of the Lisp, and 5 as modules. Some of
it with a collection at each new object
