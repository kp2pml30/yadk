# Concurrent Objects

When a concurrent object is correct, and what progress it guarantees, over the execution graphs of [memory models](../memory/README.md).
In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `history` | A history: operations `O`, a real-time order `RT`, calls `CA`, results `RE`. `lin_labels`, `spec_run D I C T L`, `linearizable O RT CA RE D I` |
| `marking` | The operations in a graph, the fields 20 to 22: `co_ops`, `co_calls`, `co_rets`; `co_O`, `co_done`, `co_pending G T O`, `co_wf G`. `co_extends G H`: `H` is `G` gone on, with `co_new`, `co_steps G H T n`, `co_solo G H T` |
| `graph` | `co_rt G H`, the real-time order by a happens-before `H`; `co_linearizable G H D I` |
| `progress` | `co_runs X`, `never_stuck X`, `wait_free_bounded X`, `wait_free X`, `lock_free X`, `obstruction_free X` |
| `queue` | A FIFO queue as a specification: `queue_spec`, from the state `bytes_empty`; the calls `q_enq v` and `q_deq`, the results `q_unit`, `q_empty` and `q_some v` |
| `tests/msqueue` | The Michael-Scott queue as a litmus test, gate `msqueue`: 2 graphs of raw memory, written out, of 1 `enq 5` and 1 `deq` that run at once. `msq_pair`, 19 events, where `deq` gets 5, and `msq_empty`, 16 events, where it finds the queue empty. `msq_op`, `msq_call`, `msq_ret` put the marking. Of each graph: its shape (`msq_pair_reads`, `msq_pair_depends`, `msq_pair_orders`, `msq_pair_releases`, `msq_pair_values`, `msq_pair_operations`, `msq_pair_calls`, `msq_pair_results`, `msq_pair_at_once`), `msq_pair_allowed`, `msq_pair_no_reuse`, `msq_pair_wf`, `msq_pair_linearizable`, and the same with `msq_empty` |

`elab/corpus/check.sh --test concurrent` proves the first 5, by `tests/concurrent`

## The Michael-Scott Queue as a Litmus Test

`tests/msqueue` has no program and no proof of the algorithm: it has 2 runs of it, as graphs, and says that the definitions here and raw memory
allow what the algorithm relies on. The thread 1 writes the new node, links it by an update of the next of the last node, and moves the tail by
an update; the writes of the updates are `rel` (`msq_pair_releases`). Each load of both threads is `rlx` (`msq_pair_orders`). In `msq_pair` the
thread 2 reads the tail and the next of the dummy node from these updates and then the value of the new node through the address that it has read.
Real time by happens-before puts neither operation before the other (`msq_pair_at_once`), so linearizability has only the specification to meet:
the proofs take `enq 5`, `deq` in `msq_pair`, and `deq`, `enq 5` in `msq_empty`, where the thread 2 reads only init writes.
The graphs are checked by `litmus-graph` of `model/memory/litmus/eval`, which takes the marking as fields that it puts and doesn't read.

What it doesn't state:

1. That the read of the value can get nothing but 5. The publication condition of `raw` is there for it, and no graph where this read reads from
	the init write is shown to be rejected
2. Anything by `raw_reuse`: it is stated with the empty class, as each location has 1 word, and so holds of any graph
3. That the dependencies are all that a compiler would give: they are written by hand after the algorithm (`msq_pair_depends`), and no
	program is run. What a compare and swap compares with is `casdep` into its exclusive read, as `imm_wf` asks, and a `deq` that finds the
	queue empty has no update, so nothing depends on its 3 reads

## Linearizability

A specification is a state machine: `D` is a class of triples `pair p (pair l q)`, from the state `p` by the label `l` to the state `q`,
and `I` is its first state. A label is a pair of a call and a result. So what a specification allows is closed under prefixes, and no sequence is needed.
An operation is complete when `RE` has a result for it, else it is pending.
A history is linearizable when a finite set of its operations, with all the complete ones, has a total order around `RT`,
results for its pending operations and states along the order that `D` allows.
A pending operation may be left out, or be in with any result that the specification gives it

The graphs of a memory model have no interleaving and no time. An operation is a set of events of 1 thread, and `a` is before `b` in real time
when `a` is complete and each event of `a` is before each event of `b` in the happens-before `H` of the model, a parameter as in `ex_race G H`.
This is how Batty, Dodds, Gotsman, "Library Abstraction for C/C++ Concurrency", POPL 2013, and Raad, Doko, Rožić, Lahav, Vafeiadis,
"On Library Correctness under Weak Memory Consistency", POPL 2019, state it. A model with less happens-before has less to keep (`co_linearizable_weaker`)

## Progress

A graph is finite, and a progress guarantee speaks of runs without an end. Here it is stated over a class `X` of runs and their extensions:
for a run and a pending operation of a thread `t` there is a number `n` such that, in each extension of the run in `X` where `t` has `n` new events or more,

| Guarantee | What holds then |
|---|---|
| `wait_free` | The operation is complete |
| `lock_free` | Some operation has become complete |
| `obstruction_free` | The operation is complete, if only `t` has new events |

`wait_free_bounded` has 1 `n` for all runs and operations. Bounded wait free gives wait free, that gives lock free, that gives obstruction free.
`lock_free` is in the form by threads of Liang, Hoffmann, Feng, Shao, "Characterizing Progress Properties of Concurrent Objects via Contextual Refinements",
CONCUR 2013.
Where a load can give infinitely many values, a bound for each run is more than "no run without an end"; the difference is accepted.
Each guarantee has `never_stuck`: a pending operation can make a step with no step of another thread. Without it an operation that is stuck after its first event would have no steps to count and every guarantee

`X` is given by the user of the definitions, and these are its duties, none of which is proved here:

1. It has the runs of a program with a consistent graph, such as the sets `g` with `object_reach P g`, or the runs of a program of `model/yair/raw`
2. It says which events are of which operation: a memory model leaves the fields 20 to 22 free, and with any marking allowed nothing holds
3. It bounds the number of threads, where an operation takes effect before it is complete. In the Michael-Scott queue each of `k` other threads can link its node and stop before its last event: the thread `t` then makes a number of steps that grows with `k`, and no operation becomes complete. With no end to the threads this is no lock freedom in the usual statement either
4. An operation is in a graph from its first event. A call that waits without an event, as for a lock of the system, is not seen, so the first event of an operation has to be its call

## Limits of the Definitions

| Definition | Limit |
|---|---|
| `linearizable` | The set of the operations in the order is finite: a history with infinitely many complete operations is not linearizable. A graph with `ex_wf` and `co_wf` has finitely many |
| `co_rt`, `co_linearizable` | The order of the operations of 1 thread is kept only when `H` has `ex_po G` in it, as the happens-before of each model here has. With an empty `H` there is no real time at all |
| `co_extends` | `G` is a prefix of `H` in `po`. A read of `G` with no write to read from may get one in `H` that `G` lacks: a model with `ex_complete` has no such read |
| `co_steps` | It counts all new events of the thread, also those of no operation |

## What Is Proved

| Theorem | Content |
|---|---|
| `lin_sequential`, `lin_empty` | A history in a total order that is a run of the specification is linearizable, and so is the one with no operations |
| `lin_spec_mono`, `lin_order_weaker` | More transitions, or less real-time order, keep it |
| `lin_needs_step` | The result of a complete operation is one that `D` can give its call, when `I` is a set. A pair with a proper class as its first part is not a pair, so for another `I` the first transition says nothing |
| `lin_prefix` | A part `P` of the operations with a part of the results is linearizable, when each operation that is complete in it is before each operation left out |
| `co_rt_irreflexive`, `co_rt_mono`, `co_linearizable_weaker`, `co_linearizable_needs_step` | The same of graphs |
| `co_extends_refl`, `co_extends_trans`, `co_solo_trans` | Extensions; the first for a graph with `ex_wf` and `co_wf` |
| `wait_free_bounded_wait_free`, `wait_free_lock_free`, `lock_free_obstruction_free`, `wait_free_obstruction_free` | The order of the guarantees; from lock free with `co_runs X` |
| `obstruction_free_finishes`, `lock_free_finishes` | With `co_runs X`, a pending operation has an extension, by its thread alone, where it is complete |

A state of `queue_spec` is a sequence of `logic/seq`, the oldest value first.
`queue_enq`, `queue_deq_empty` and `queue_deq_some` say what the steps of a call are, and that there are no others: `enq v` puts `v` at the end,
`deq` gives the first value, and `q_empty` from the empty queue alone. `queue_fifo_1`: after `enq v` from the empty queue, `deq` gives `v`.
`queue_one_op`: a history of 1 complete `enq v` is linearizable; `queue_one_op_not`: one of 1 complete `deq` that gives a value is not

That a prefix of a graph is linearizable when the graph is, is not proved: `lin_prefix` asks more than `co_extends` gives, as an operation that the prefix lacks need not be after the complete ones in happens-before

## Not Here

| Missing | Why |
|---|---|
| Deadlock free, starvation free | They need a fair scheduler |
| Locality of linearizability | Its proof needs real time to be an interval order, which happens-before is not |
| The Michael-Scott queue as linearizable for `queue_spec` and lock free | It needs atomic updates in the machine of `model/yair/raw` |
| The fields that a memory model adds, in `co_extends` | A model says what an extension keeps of them |
