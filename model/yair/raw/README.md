# Threads of the Raw Program

Threads of a YAIR program without objects, over [raw memory](../../memory/README.md).
Values, words and blocks are those of `../bottom`, which has 1 thread and a map as its memory.
A thread doesn't know what memory holds: its loads give any word, and a run keeps the threads that a consistent graph fits.
In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `thread` | 1 thread. The locations `ym_octet A` and `ym_word A K`, the ops `ym_load` and `ym_store`, the state `ym_state`, the steps `ym_step P L M`, the states `ym_at` that a block reaches, `ym_stuck` and `ym_wrong` |
| `run` | Threads over a graph. `ym_fits G T S N F`: the events of a thread are its actions; `ym_wf P T M`; `ym_runs P L T M G`; `ym_ub P T M` |
| `reach` | Induction over the states that a thread reaches |
| `deps` | `ym_at_deps`: the dependencies of a thread are its own earlier loads |
| `fits` | `ym_thread_wf_deps`: the dependencies between events of 1 thread go from a read, along `po`, as `imm_wf_deps` asks |
| `tests/raw` | A well formed program has a run, the one in which no thread has done anything; a thread alone, whose loads give any word: a block that stores, loads, compares and branches can reach its end, and is stuck where nothing is mapped |

`elab/corpus/check.sh --test yair-raw` proves all of them

## Accesses

| Access | Events |
|---|---|
| `na` | 1 for each octet, little endian |
| Atomic | 1 for all octets, and the alignment is the size |

An action has the numbers of the loads that its value (`data`), its address (`addr`) and its being there (`ctrl`) depend on.
A graph has the same dependencies between the events of 1 thread, and `raw` forbids values out of thin air by them.
`ym_fits` says nothing of a dependency from an event of another thread: in a run `imm_wf` forbids it

## Undefined Behaviour

`ym_ub P T M` is a layout and a run with 1 of these

| Cause | Definition |
|---|---|
| A race | `raw_ub` |
| Mixing: 2 accesses of threads, of different locations with a common octet | `ym_mixed` |
| A thread that has not ended and has no step, such as at an access of memory that is not mapped or not aligned | `ym_stuck` |
| A division without a result, or a word that is not the address of a block with the asked parameter types | `ym_wrong` |

Mixing counts for the whole run: it doesn't go by happens-before, so an `na` and an atomic access of 1 octet are mixing also where 1 is before the other.
After a false obligation of `ym_wrong` the thread goes on with any value, so that a later store doesn't seem to depend on the operands.
`ym_wf` asks that the program has a layout and each thread a block. A program that is not so may have no run, and then no undefined behaviour: a theorem on programs takes `ym_wf` as a premise.
No test shows a run with events yet, nor one of `ym_wrong`, `ym_mixed` or an atomic access

## Not Modelled

| Missing | What holds instead |
|---|---|
| CAS and other updates | `ym_no_updates`: a run has none |
| Fences | No op makes one |
| `mem_raw_forget` | No op |
| Start of a thread | `T` gives all threads and their first blocks |
| System calls and output | No op |
| `mmap` | `M` is mapped from the start to the end |
