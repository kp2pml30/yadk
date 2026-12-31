# Threads of the Raw Program

Threads of a YAIR program without objects, over [raw memory](../../memory/README.md).
Values, words and blocks are those of `../bottom`, which has 1 thread and a map as its memory.
A thread doesn't know what memory holds: its loads give any word, and a run keeps the threads that a consistent graph fits.
In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `thread` | 1 thread. The locations `ym_octet A`, `ym_word A K`, `ym_space` and `ym_io`, the ops `ym_load`, `ym_store`, `ym_fence`, `ym_cas`, `ym_rmw`, `ym_forget` and `ym_munmap`, the system calls of `bottom`, the state `ym_state`, the steps `ym_step P L M`, the states `ym_at` that a block reaches, `ym_stuck` and `ym_wrong` |
| `run` | Threads over a graph. `ym_fits G T S N F`: the events of a thread are its actions; `ym_wf P T M`; `ym_runs P L T M G`; `ym_loose G M`; `ym_ub P T M`; the traces `ym_traces P T M` |
| `reach` | Induction over the states that a thread reaches |
| `deps` | `ym_at_deps`: the dependencies of a thread are its own earlier loads |
| `fits` | `ym_thread_wf_deps`: the dependencies between events of 1 thread go from a read, along `po`, as `imm_wf_deps` asks. `ym_runs_wf`: the graph of a run is one of IMM. `ym_runs_rmw`: the 2 parts of an update are an access and the exclusive store right behind it |
| `alone` | A program of 1 thread as a sequential one, without a graph: `yq_act`, what an action does to a memory and a trace; `yq_step P L`, a step of `ym_step` and all of its actions; `yq_at P L B M s m h`: the thread that starts with the block `B` and the memory `M` comes to the state `s`, the memory `m` and the trace `h` |
| `bodies` | The rule of invariants for `yq_at`. `yi_body P L I F G K M H`: no path to the end of the body `K` is stuck or wrong, each jump goes to a member of `I` and each exit to one of `F`. `yi_safe`, `yi_exits`: a program whose blocks all keep `I` (`yi_program`). 1 rule per op, backwards, but not for atomics, fences, `munmap` and `getdents64` |
| `compose` | What programs do, with safety proved once by `bodies`. `yk_body` is `yi_body` for the paths that are neither stuck nor wrong; `yk_join` puts both together. `yk_part` and `yk_safe`: parts of a program. `yk_until`, `yk_calls`: contracts of procedures, for all callers |
| `composeops` | The rules of `yk_body`: what an op owes and what it finds is given for the rest of the body. As in `bodies`, there are none for atomics and fences |
| `carry` | What `refines` carries over: no undefined behaviour, at most 1 result. `yk_ends`: what halting needs beside it. `yk_refines`: the same for programs of this machine |
| `values` | The rule of each op on integers, `yi_add` and the others, by what its result is, `yv_add`; `yi_add_is` and so on for a known result |
| `names` | The values and types of names after a `yb_set`: `yn_next` turns an environment of a rule into a set variable with facts `yb_at` |
| `stored` | What a load sees after a store, and what stays mapped |
| `leword` | `mem_raw_le K` is injective on words of `K` octets |
| `tests/raw` | A well formed program has a run, the one in which no thread has done anything; a thread alone, whose loads give any word: a block that stores, loads, compares and branches can reach its end, and is stuck where nothing is mapped |
| `tests/bodies` | A loop that clears 4 octets and exits with 0, proved by the rule of invariants. A division by 0 has no `yi_body` |
| `tests/compose` | The same loop does no call of Linux before it exits, by the rules of `composeops` and with nothing said about its stores; joined with `tests/bodies` |
| `tests/events` | The same block in a run with 3 events: an init write, a store and the load that reads it. Undefined behaviour of a division by 0 and of memory that is not mapped, for whole programs. A thread with atomic accesses, and with 1 at an address its size doesn't divide. An octet and a word at 1 address: when a load is stale, and when it isn't |
| `tests/atomics` | A thread with updates and fences, of the word at the address 8: `ym_cas` that stores, that doesn't, and that depends on the update before it; it always stores where the word is the expected one; `ym_rmw` that adds and that exchanges, and of 4 octets one that ands and one that wraps; a fence. `ym_cas` at the address 9 or with an order that it may not have, and a fence with the order `rlx`, are stuck |
| `tests/update` | A run with an update: the init write of 1, the exclusive load that reads it and the exclusive store of 8 |
| `tests/mapping` | A thread alone with `mmap` of 1 octet, which maps it or fails, with `munmap` of a page that is not mapped or of an odd address, and with `ym_forget`. When an access is `ym_loose` |
| `tests/io` | A thread alone that writes 1 octet and exits, and one that reads 1 octet. The trace of a graph without system calls |
| `tests/runs` | Whole runs: of `exit` with 0, whose trace is one of the program, and of 2 threads that store to 1 octet by `na`, which is undefined behaviour |
| `tests/message` | A whole run of 2 threads, message passing by `rel` and `acq`, that is without a race, `raw_reuse` and `ym_loose` |
| `tests/fresh` | A whole run from the empty memory that maps 1 octet by `mmap` and loads its 0, and is not `ym_loose` |

`elab/corpus/check.sh --test yair-raw` proves all of them but `bodies`, `compose`, `composeops`, `carry`, `values`, `names`, `stored`, `leword`, `tests/bodies` and `tests/compose`. These are proved by
`ya-prove FILE.scm FILE.mm0` for `tests/compose`, which imports all of them but `carry`, and for `carry`. `bodies` and `tests/raw` both have `congr_ym_actions`, so no unit can import both

## Accesses

| Access | Events |
|---|---|
| `na` | 1 for each octet, little endian |
| Atomic | 1 for all octets, and the alignment is the size |
| Update: `ym_rmw`, or `ym_cas` that succeeds | An exclusive load and right behind it an exclusive store, related by `ex_rmw`. `acq` is the order of the load, `rel` that of the store, `acq_rel` both |
| `ym_cas` that fails | The exclusive load alone, with an order of its own. It fails only where the word is another one |
| Fence | 1 of `kind_fence`, `acq`, `rel`, `acq_rel` or `sc`. No access is `sc` |
| `mmap` | The 2 of an update of `ym_space`, `acq` and `rel`, then an `na` store of 0 to each octet. An error is no event |
| `munmap` | The 2 of an update of `ym_space`. An error is no event, and the load alone where the octets are not mapped |
| `ym_forget` | An `na` store of any octet, for each, which depends on no address |
| `read`, `getdents64` | The 2 of an update of `ym_io`, `rlx`, then an `na` store of any octet to the whole buffer, the first ones those that were read |
| `write` | An `na` load of each octet, then the 2 of an update of `ym_io`, which has the event with these octets |
| `exit` | The 2 of an update of `ym_io`, and the thread ends |

`ym_space` is a location of its own, and its value is the set of the mapped addresses.
An update takes the last value, so the calls have an order, and `hb` goes from each to the next: Linux takes a lock around each change.
A program that reuses a range which another thread unmapped has no race by that

`ym_io` is one too, and its value is the list of the events so far, the last one first: `ym_traces P T M` are its last values.
Its updates are `rlx`, so the events have an order, but without fences they give no `hb`.
`ym_traces` doesn't have what undefined behaviour may do, unlike `yb_traces` of `bottom`: a refinement has to ask for no `ym_ub` too.
After the event of `exit` no thread adds one; what the others still do to memory may be undefined behaviour

An action has the numbers of the loads that its value (`data`), its address (`addr`) and its being there (`ctrl`) depend on.
Of an exclusive load the 1st of the 3 is `casdep`: the loads that the word which `ym_cas` compares with depends on.
A graph has the same dependencies between the events of 1 thread, and `raw` forbids values out of thin air by them.
`ym_fits` says nothing of a dependency from an event of another thread: in a run `imm_wf` forbids it

## Undefined Behaviour

`ym_ub P T M` is a layout and a run with 1 of these

| Cause | Definition |
|---|---|
| A race | `raw_ub` |
| 2 accesses of threads, of different locations with a common octet (`ym_shared`), where 1 writes and `raw_seen`, happens-before and publication, doesn't order them, or where a load reads stale octets | `raw_reuse g ym_shared` |
| A thread that has not ended and has no step, such as at an access of memory that is not mapped or not aligned | `ym_stuck` |
| A division without a result, or a word that is not the address of a block with the asked parameter types | `ym_wrong` |
| An access of octets that no call maps in the run, and the start doesn't | `ym_stuck`, with the memory `ym_ever G M` |
| An access of octets that are mapped, but not then: no call that maps them comes before it by `raw_seen`, or it doesn't happen before a later call that unmaps them | `ym_loose` |
| `munmap` of octets that are not mapped | `ym_wrong` |
| `munmap` of an address or a length that is not a multiple of 4096 | `ym_stuck` |

A load is stale if it is after a store to an overlapping location, and no store to its own location is between them: `raw` takes the value of a load from 1 store of the same location.
So a thread may use memory by `na` and then by atomic accesses, or the other way, if after the change it stores before it loads.
That holds of fresh memory of `mmap` too: its zeros are octets, so an atomic load of a word there needs a store of the word first.
The zeros are stored after the update of `ym_space`. A thread that got the address by an address dependency on a `rlx` load of a `rel` store, which came after the zeros,
may use the memory: `ym_loose` and `raw_reuse` ask for `raw_seen`, which has this publication. One that got it by `rlx` alone, without `rel` at the store, may not.
To unmap the memory takes `hb` from each access of it
After a false obligation of `ym_wrong` the thread goes on with any value, so that a later store doesn't seem to depend on the operands.
`ym_wf` asks that the program has a layout and each thread a block. A program that is not so may have no run, and then no undefined behaviour: a theorem on programs takes `ym_wf` as a premise.
No test shows a whole run with a fence, with `munmap`, `read` or `write`, with `ym_loose` or with `raw_reuse`: `tests/{atomics,mapping,io}` have threads alone,
`tests/mapping` says when an access is `ym_loose`, and `tests/events` says of any graph with such accesses when `raw_reuse` holds

## Not Modelled

| Missing | What holds instead |
|---|---|
| Strong updates of IMM | `ym_no_strong`: the store of an update may come before a later store of its thread, as on ARM |
| Start of a thread | `T` gives all threads and their first blocks |
| `linux_amd64_ask`: `openat`, `lseek`, `close` and the others | No step, so `ym_stuck` |
| The calls of `wasip1` | No step, so `ym_stuck` |
| 2 threads that write to 1 pipe: Linux may mix the octets of long writes | Each `write` is 1 event |
| A page that is mapped but may not be written | All that is mapped may be read and written |
