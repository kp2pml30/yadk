# The heap that marks and sweeps

[heap-v01](../../../../docs/spec/bottom/heap-v01.yamd) in [M-YAIR](../../../../frontend/myair/README.md), over the [pages](../pages/README.md) of YART: an allocator of objects and a
collector, in which objects never move. The [baseline compiler](../../../../backend/baseline/README.md) puts it into programs with objects. Tested, not proved

- `classes.myair`: the sizes of cells, the shape of a Klass, the places in the state of a thread. Only definitions, also for the compiler
- `heap.myair`: the heap
- `threads.myair`: what a program needs besides, if it has several threads or goes on while a collection marks: the write of a slot, safepoints, parking, new threads
- `linux_amd64.myair`, `wasip1.myair`: what differs between the platforms, and the numbers that may be changed
- `linux_amd64.yair`, `wasip1.yair`: all of it but `threads.myair` with the pages, generated for `P` by this, where `wasip1` has `libs/yair/freelist/freelist.myair` before its pages:

		ya-elab -I elab -I . frontend/myair/main.scm libs/yair/yart/heap_v01/{P,classes,heap}.myair libs/yair/yart/pages/P.myair >libs/yair/yart/heap_v01/P.yair

## How it works

Memory is in units of 64 KiB. A span is 1 unit of cells of 1 size, or as many units as 1 object above 8192 octets needs. A thread has a span of its own for each size, and takes cells from it
without a lock. A collection marks in the headers of the objects, with all threads at once. After it each span is swept when somebody needs a cell of it.

What a thread shades while it scans it keeps in 56 KiB of its own state and scans next, so a list costs the same in any order. Beyond that, and for the roots and the barrier, the spans of grey objects
go to the queue of the heap, which takes no memory.

A collection starts when a new span would bring the octets of all spans above the goal, or when the system gives none. The goal is:

- After marking, twice the octets of the marked objects, and at least 4 MiB. Objects born black are not in there yet
- After the sweep, at least twice the octets of all cells that stayed, with those born black, and 1.5 times those of the spans in which something stayed. So a few objects in each of many spans don't make each
  new span cost a collection
- For a maker that finds no room under the goal after a whole collection, no limit for 1 span. The goal grows by it and half of what the spans had, but only if the system gives the units
- With `steps` 1 half of the goal more while a collection marks

A maker gets no object only after a whole collection that started after it had asked, and with all spans swept: for those that other threads still have it waits, and is at a safepoint meanwhile.

On Linux the heap takes 2^40 octets of addresses at its start, or as many as it gets, and the memory for them bit by bit. No memory goes back to the system.

A collection asks for no memory and writes to no page that is new, so it can't run out of it. Makers write to each page of a small span when they cut it, and a thread has all its 192 KiB from its start. A large object
takes pages only where the program writes to it; of its other slots a collection reads zeros, and the system has the tables for them since the object was made. What a compiler keeps outside of the heap,
as names without a register, is its own.

## An object

An address points at the header, which is the address of the Klass and has the marks in its low bits. The slots are behind it, then the octets. The 2nd word of a Klass is the shape of its instances:
the flags times 2^61, the number of slots times 2^32, and the number of octets.

## Convention

`th` is the state of the thread, `born` the marks of a new object. A program that keeps both has them from the last block it came back from.

- `heap-start (ret klass-klass)`: goes on at `ret (th born)`. Exits with 2 without memory. `klass-klass` is the Klass of Klasses with 8 octets and no slot, outside of the heap
- `heap-make (th klass roots-end ret)`: goes on at `ret (th born o)` with a new object, whose slots and octets are 0, or with `o` 0 without memory
- `heap-make-plain (th r b roots-end ret)`: the same with a new Klass for `r` slots and `b` octets, any 2 words. `o` is 0 from 2^29 slots and from 2^32 octets on
- `heap-keep-N (th n klass made failed x0 ..)` for N from 0 to 16, with `n` = N: for a program that keeps only the N objects `x0 ..`. Goes on at `made (th born o x0 ..)`, or at `failed (th born)`
- These are the blocks 1 to 20. `threads.myair` has the convention of its own ones
- The objects that the program keeps are in `th` from octet 1024 up to `roots-end`, all else from octet 131072 downwards. Nothing there is changed
- A program may take a cell itself: the word at `th + 8 * c` is the first free one of the class `c`, or 0. Its 2nd word is the next one, and has to become 0 before `klass + born` goes to its header
- With `steps` 0 and 1 thread `born` is always 0, and a write of a slot is a store. Else it has to be `write-slot`

## Limits

- Tested with 1 thread of the system only, which takes the part of several. The baseline compiler can't make a program for more yet
- `wasip1` is for 1 thread
- It relies on the order of memory of amd64, or on 1 thread as in WASM. On a machine with a weaker one the load of a slot by the program would have to be ordered before all that is done with the object, as by `acq`:
  else a thread could hand on an object whose header the collector doesn't see yet
- At most 2^40 octets, and 2^32 for `wasip1`

`tests/check.sh [YA-ELAB [BASELINE [SEEDS [TURNS]]]]`: about 1 minute. `tests/cases.myair` is a program of 1 thread. `tests/driver.myair` has up to 6 threads that take turns by random numbers, also
between the steps of a collection, and compares each object and all lists of the heap with what they have to be. Without the barrier it has to fail. `tests/pages.myair` counts the page faults of a collection. In `tests/turns.myair` a maker has to wait for
what another thread has yet to sweep
