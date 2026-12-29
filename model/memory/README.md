# Memory Models

Axiomatic memory models: a run is an execution graph, and a model says which graphs are consistent and which have undefined behaviour.
Each model is a directory with a main file `NAME/NAME.mm0`. In `NAME.mm0` is what each unit defines and proves

`exec/` is what all models share, built on [relations](../../logic/relation/README.md)

| Unit | Content |
|---|---|
| `exec/operator` | `value F a`, what a class of pairs gives at `a`, with `value_defined` and `function_on C F`. More operators of relations: `identity_on C` (`[C]`), `cross_class A B`, `minus_class A B`, `optional R` (`R?`), `star R` (`R*`), `immediate R` |
| `exec/exec` | A graph `G` and its fields: `ex_E`, the functions `ex_tid`, `ex_kind`, `ex_loc`, `ex_ord`, `ex_val` of an event, `ex_label`, the relations `ex_po`, `ex_rf`, `ex_mo`, `ex_rmw`. The kinds `kind_read`, `kind_write`, `kind_fence` and the orders `ord_na` .. `ord_sc`, with `at_least_acq` and `at_least_rel`. `ex_R`, `ex_W`, `ex_F`, `ex_access`, `ex_thread G t`, `ex_init`. `ex_wf G`, a well formed graph, and `ex_complete G` |
| `exec/derived` | `ex_same_loc`, `ex_same_tid`, `ex_other_tid`; `internal G R` and `external G R`; `ex_po_loc`, `ex_fr`, `ex_eco`, `ex_rfi`, `ex_rfe`, `ex_moe`, `ex_fre`. `ex_race G H a b` and `racy G H`, for the happens-before `H` of a model |
| `exec/trace` | `thread_trace G t s`: `s` is the sequence of the labels of a thread; `runs P G`: `G` is a run of the program `P` |

A graph is 1 class of pairs of a number and a member, and `field G N` is its part with the number `N`: so a graph of finitely many events is a set,
a model adds fields with the numbers from 10 on, and the empty class is the graph with no events (`ex_wf_empty`).
A function on events is a class of pairs, read by `value`; `wf_labels` says that each event has exactly 1 thread, kind, location, order and value.
What the location and the value of a fence are is not said, so `ex_same_loc` and `ex_race` are of accesses alone

`internal` and `external` go by threads, and the init events are a thread: `rf` from an init write is external.
Kinds and orders are numbers of `logic/nat`: a model may take kinds from 3 on. A sequence of `trace` is one of `logic/seq`

`elab/corpus/check.sh --test memory` proves all of it, by `tests/memory`
