# Memory Models

Axiomatic memory models: a run is an execution graph, and a model says which graphs are consistent and which have undefined behaviour.
Each model is a directory with a main file `NAME/NAME.mm0`. In `NAME.mm0` is what each unit defines and proves

`exec/` is what all models share, built on [relations](../../logic/relation/README.md)

| Unit | Content |
|---|---|
| `exec/operator` | `value F a`, what a class of pairs gives at `a`, with `value_defined`, `function_on C F` and `domain_in C F`. More operators of relations: `identity_on C` (`[C]`), `cross_class A B`, `minus_class A B`, `optional R` (`R?`), `star R` (`R*`), `immediate R` |
| `exec/exec` | A graph `G` and its fields: `ex_E`, the functions `ex_tid`, `ex_kind`, `ex_loc`, `ex_ord`, `ex_val`, `ex_excl` of an event, `ex_label`, the relations `ex_po`, `ex_rf`, `ex_mo`, `ex_rmw`. The kinds `kind_read`, `kind_write`, `kind_fence` and the orders `ord_na` .. `ord_sc`, with `at_least_acq` and `at_least_rel`. `ex_R`, `ex_W`, `ex_F`, `ex_access`, the exclusive `ex_Rex` and `ex_Wex`, `ex_thread G t`, `ex_init`. `ex_wf G`, a well formed graph, and `ex_complete G` |
| `exec/derived` | `ex_same_loc`, `ex_same_tid`, `ex_other_tid`; `internal G R` and `external G R`; `ex_po_loc`, `ex_fr`, `ex_eco`, `ex_rfi`, `ex_rfe`, `ex_moe`, `ex_fre`. `ex_race G H a b` and `racy G H`, for the happens-before `H` of a model |
| `exec/trace` | `thread_trace G t s`: `s` is the sequence of the labels of a thread; `runs P G`: `G` is a run of the program `P`; `runs_from P M G`: also from the initial memory `M`, which no model asks for yet; `prefix_closed P`: a thread of `P` may stop anywhere. `object` adds 1 event at a time, and for a `P` that is not so a thread of 2 events or more may be out of its reach |
| `exec/eco`, `exec/within` | `ex_eco_into_write`: `eco` into a write is 1 step of `mo` or `fr`; rules for a chain of relations inside a transitive one |
| `exec/finite_graph` | Graphs that are written out, 1 event and 1 pair at a time: `put_event`, `put_po`, `put_rf`, `put_mo`, and what their fields and labels are |

A graph is 1 class of pairs of a number and a member, and `field G N` is its part with the number `N`. The fields here have the numbers
up to 10, a model adds fields with the numbers from 11 on, and the empty class is the graph with no events (`ex_wf_empty`).
The events and the 4 relations of a well formed graph are sets (`ex_po_is_set`); that the functions are sets is not proved.
A function on events is a class of pairs, read by `value`; `wf_labels` says that each event has exactly 1 thread, kind, location, order and value,
is exclusive or not, and that these functions have nothing but pairs from events.
`sc` is an order of fences only: no access of a well formed graph has it (`wf_orders`, `access_not_sc`).
`value` of what has no pair is the empty class, which is 0: so `ex_kind G e = kind_read` says nothing of an `e` that is not an event of a well formed graph.
What the location and the value of a fence are is not said, so `ex_same_loc` and `ex_race` are of accesses alone

An atomic update that succeeds is an exclusive read and the exclusive write right after it, a pair of `ex_rmw`; each exclusive write is in such a pair.
An exclusive read with no write is an update that failed. `ex_label` has the kind, location, order, value and whether the event is exclusive

`internal` and `external` go by threads, and the init events are a thread: `rf` from an init write is external.
Kinds and orders are numbers of `logic/nat`: a model may take kinds from 3 on. A sequence of `trace` is one of `logic/seq`

`elab/corpus/check.sh --test memory` proves it, by `tests/memory`; `eco` and `within` are proved with `memory-targets`

## The Models

| Model | Follows | Gate |
|---|---|---|
| `object/` | XC20 of Moiseenko, Meluzzi, Meleshchenko, Kabashnyi, Podkopaev, Chakraborty, "Relaxed Memory Concurrency Re-executed", POPL 2025. Ours: locations of objects, ranges of octets, `new`, freshness, UB on mixing | `memory-object` |
| `raw/` | IMM of Podkopaev, Lahav, Vafeiadis, "Bridging the Gap between Programming Languages and Hardware Weak Memory Models", POPL 2019. Ours: `na` accesses with UB on a race, publication | `memory-raw`, `memory-paths` |
| `tso/` | x86-TSO of Owens, Sarkar, Sewell, "A Better x86 Memory Model: x86-TSO", TPHOLs 2009, in the form of `TSOConsistent` of the Coq of IMM | `memory-tso` |
| `single/` | Ours: 1 thread, for targets such as WASM without threads | `memory-tso` |
| `lower/` | Ours: no model, the lowering of objects to raw memory for objects that stay in place | `memory-lower` |
| `opt/` | Ours: no model, optimizations as a source graph and a target graph without 1 of its events | `memory-opt` |

| Unit | Content |
|---|---|
| `object/object` | Slots and octets of objects (`loc_slot`, `loc_octet`) and ranges of octets (`loc_range`, `range_ok`), with `loc_of` and `overlap`; words and refs (`val_word`, `val_ref`), the kind `kind_new` with `ex_N` and `makes`; `wf_new`, `typed`, `mixed`, `fresh` |
| `object/c20` | `object_sw`, `object_hb`, `object_rpo`, `object_rhb`; `object_coherent`, `object_atomic`, `object_consistent` |
| `object/step` | `add_event`, `execute`, `config_wf`, `guided_step`, `commit_embedded`, `thread_ordered`, `re_execute`; `object_reach P G`, `object_ub P`: a race or mixing |
| `object/imm` | Objects over IMM, gate `memory-object-imm`: `object_imm G`; `object_sw`, `object_hb` and `object_rhb` are in `imm_sw` and `imm_hb`, and an IMM-consistent graph is C20-consistent (`imm_coherent_object`, `imm_atomic_object`, `object_imm_consistent`) |
| `raw/imm` | IMM as the paper has it. The dependencies `imm_data`, `imm_addr`, `imm_ctrl`, `imm_casdep` and the strong writes `imm_Wstrong`, fields 11 to 15. The relations `imm_rs`, `imm_release`, `imm_sw`, `imm_hb`, `imm_eco`, `imm_bob`, `imm_deps`, `imm_ppo`, `imm_detour`, `imm_psc`, `imm_ar`. `imm_wf G` and `imm_consistent G` |
| `raw/ppo` | The dependencies and `imm_ppo` are in `po` |
| `raw/paths` | Paths of IMM, gate `memory-paths`. `imm_ar_addr_ar`: a path of `ar` and of address dependencies that ends in a write or in a fence is a path of `ar`, or stays in place; `raw_no_loop`: so no barrier reaches a write that is before it in its thread; `imm_fence_hb_ar`: happens-before from a fence to a fence is a path of `ar`. `path_at` and `path_from` are the invariants of these paths |
| `raw/raw` | `raw_barrier`, `raw_publication G`, `raw_consistent G`, `raw_ub G` |
| `raw/reuse` | Octets under 2 locations: `raw_overlap O L M`, the order of reuse `raw_seen G`, `raw_mixed G O`, `raw_stale G O`, `raw_reuse G O`. `raw_seen_hb`, `raw_seen_published`: it has happens-before and publication; `raw_seen_no_rf`: in a consistent graph it is never against `rf`; `raw_published_no_mix`, `raw_published_fresh`: what a thread did before a barrier is not mixed with what the barrier reaches, and a read there is not stale when the thread wrote its location between; `raw_fresh_between`, `raw_mixed_ordered`, `raw_apart_no_reuse` |
| `tso/tso` | `tso_ppo`, `tso_fence`, `tso_implied`, `tso_hb`; `tso_consistent G`. No UB |
| `single/single` | `single_consistent G`, with `rf`, `mo`, `fr` and `eco` inside `po`. No UB |
| `single/tso` | `single_tso`: a graph of 1 thread is a graph of TSO |
| `tso/raw` | `tso_raw`: raw memory allows each graph of TSO, where each event is an access or a fence (`tso_events`), and all fences are `mfence` |
| `litmus/raw` | Litmus tests of raw memory, gate `memory-litmus`: 12 shapes that no consistent graph has. Load buffering with dependencies (`lb_data_forbidden`, `lb_addr_forbidden`, `lb_ctrl_forbidden`) and with 2 release writes (`lb_rel_forbidden`), coherence (`co_ww_forbidden`, `co_wr_forbidden`, `co_rw_forbidden`, `co_rr_forbidden`), `mp_forbidden`, `sb_sc_forbidden`, `rmw_twice_forbidden`, `publish_forbidden` |
| `litmus/object` | The same of the model of objects, 6 shapes: `obj_co_ww_forbidden`, `obj_co_wr_forbidden`, `obj_co_rw_forbidden`, `obj_co_rr_forbidden`, `obj_mp_forbidden`, `obj_rmw_twice_forbidden` |
| `litmus/plain` | `plain_graph G`: a well formed graph with no dependencies, updates or fences, each event `rlx` and not exclusive. There `sw` is empty, `hb` is `po` (`plain_hb`), `ar` is from writes to reads and has no cycle (`plain_ar_acyclic`); `plain_consistent`: such a graph is consistent when it is complete and `eco` goes nowhere back along `po`; `plain_no_ub` |
| `litmus/graph` | The checks of a graph that is written out with `put_event`, `put_po`, `put_rf`, `put_mo`, by event and by pair (`lg_wf_po`, `lg_wf_init`, `lg_wf_rf`, `lg_wf_mo`, `lg_plain_of`, `lg_complete`, `lg_no_eco`, `lg_allowed`). `litmus-plain` of `graph.scm` writes the proofs of a test from the list of its events and pairs |
| `litmus/lb` | A litmus test that raw memory allows, gate `memory-litmus-allowed`: load buffering without dependencies, the graph `lb_graph` of 6 events. `lb_shape`, `lb_reads_one`, `lb_allowed` |
| `litmus/sb` | Allowed too, the same gate: store buffering, the graph `sb_graph` of 6 events, both reads after the write of their thread read the init value. `sb_shape`, `sb_reads_zero`, `sb_allowed` |
| `litmus/mp` | Allowed too, the same gate: message passing without ordering, the graph `mp_graph` of 6 events, the reader sees the 2nd write and then not the 1st; `mp_forbidden` of `litmus/raw` is this shape with a release write and an acquire read. `mp_shape`, `mp_reads`, `mp_allowed` |
| `litmus/w22` | Allowed too, the same gate: 2+2W, the graph `w22_graph` of 6 events with no read, in `mo` the 2nd write of each thread is before the 1st write of the other one. `w22_shape`, `w22_writes_one`, `w22_allowed` |
| `litmus/iriw` | Allowed too, the same gate: independent reads of independent writes, the graph `iriw_graph` of 8 events in the threads 1, 2, 4 and 8, the 2 readers see the 2 writes in opposite orders. `iriw_shape`, `iriw_reads`, `iriw_allowed` |
| `litmus/eval` | The checks of a graph that is written out with all that IMM has: orders, fences, dependencies, updates. `put_node`, an event that may be exclusive, `put_rmw`, `put_data`, `put_addr`, `put_ctrl`, `put_casdep`. Each relation of IMM is bounded from above by a relation written out pair by pair: `hb` (`le_hb`), the closure in `ppo` (`le_ppo`), `ar` (`le_ar`); coherence from `hb` (`le_coherent`), no cycle of `ar` from a bound that is a strict order (`le_acyclic`), `le_atomic`, `le_publication`, `le_no_ub`, and `le_race` for undefined behaviour. `litmus-graph` of `eval.scm` writes the proofs of a test; it bounds `sw` by its parts (`le_release_in`, `le_sw_in`): from a write at least `rel`, or from a fence at least `rel` to a write after it, along `po|loc` to writes and along `rf ; rmw`, in any order, then along `rf` to a read at least `acq` or to a fence at least `acq` after the read. That is more than `sw` only where an `rf` inside `po` comes after `rf ; rmw` and then `po|loc`, and a graph that is consistent only without such pairs is rejected. That 2 accesses do not race it proves by `hb` from below: `po`, and `sw` by its parts (`le_rs_none`, `le_rs_more`, `le_release_write`, `le_release_fence`, `le_sw_read`, `le_sw_fence`), from a write or a fence at least `rel`, along `rf ; rmw`, to a read at least `acq` or to a fence at least `acq` after a read; a graph that has no race only by a step of `po|loc` inside `sw` is rejected. A location or a value is a numeral or a class given as text with the proof that it is a set; 2 locations that are not both numerals differ by a proof that the description lists, and a test without it is not written. A description may put more after the graph, in fields from 16 on, which no model reads: `model/concurrent/tests/msqueue` puts the operations of a concurrent object so |
| `litmus/mp_sync` | Allowed, gate `memory-litmus-allowed`: message passing done right, the graph `mp_sync_graph` of 6 events, non-atomic accesses of the data ordered by a release write and an acquire read of the flag. `mp_sync_shape`, `mp_sync_orders`, `mp_sync_threads`, `mp_sync_reads_one`, `mp_sync_allowed`: consistent and no undefined behaviour |
| `litmus/race` | The same gate, the 1st test with undefined behaviour: `mp_sync` with a `rlx` flag, the graph `race_graph`. `race_shape`, `race_orders`, `race_threads`, `race_unordered`, `race_reads_one`, `race_ub`: consistent, and the 2 non-atomic accesses race |
| `litmus/cas_ok` | Allowed, the same gate: a compare and swap that succeeds, the graph `cas_ok_graph` of 1 thread: an update in `rmw` and a read after it that reads from it. `cas_ok_shape`, `cas_ok_exclusive`, `cas_ok_values`, `cas_ok_allowed` |
| `litmus/cas_fail` | Allowed, the same gate: a compare and swap that fails, the graph `cas_fail_graph`: an exclusive read of the write of another thread, and no update. `cas_fail_shape`, `cas_fail_exclusive`, `cas_fail_reads_one`, `cas_fail_allowed` |
| `litmus/sb_fence_one` | Allowed, the same gate: store buffering where 1 of the 2 threads has an `sc` fence, the graph `sb_fence_one_graph` of 7 events; `sb_sc_forbidden` of `litmus/raw` has 2 fences. `sb_fence_one_shape`, `sb_fence_one_fence`, `sb_fence_one_reads_zero`, `sb_fence_one_allowed` |
| `litmus/lb_dep_one` | Allowed, the same gate: load buffering where 1 of the 2 writes depends on the read before it, the graph `lb_dep_one_graph`; `lb_data_forbidden` of `litmus/raw` has 2 dependencies. `lb_dep_one_shape`, `lb_dep_one_deps`, `lb_dep_one_reads_one`, `lb_dep_one_allowed` |
| `litmus/update_ok`, `litmus/update_fail` | Allowed, the same gate: 1 thread on 1 location after its init write, an update alone (`update_ok_graph`) and an exclusive read alone (`update_fail_graph`). `update_ok_shape`, `update_ok_exclusive`, `update_ok_values`, `update_ok_allowed`, `update_fail_shape`, `update_fail_exclusive`, `update_fail_reads_zero`, `update_fail_allowed` |
| `litmus/sb_fences` | Allowed, the same gate: store buffering with an `sc` fence in both threads, the graph `sb_fences_graph` of 8 events, where 1 read gets 0 and the other 1; `psc` orders the 2 fences 1 way. `sb_fences_shape`, `sb_fences_fences`, `sb_fences_reads`, `sb_fences_allowed` |
| `litmus/lb_addr_one`, `litmus/lb_ctrl_one` | Allowed, the same gate: `lb_dep_one` with an address dependency (`lb_addr_one_graph`) and with a control dependency (`lb_ctrl_one_graph`) for that of the value; `lb_addr_forbidden` and `lb_ctrl_forbidden` of `litmus/raw` have 2. `lb_addr_one_shape`, `lb_addr_one_deps`, `lb_addr_one_reads_one`, `lb_addr_one_allowed`, `lb_ctrl_one_shape`, `lb_ctrl_one_deps`, `lb_ctrl_one_reads_one`, `lb_ctrl_one_allowed` |
| `litmus/mp_fence` | Allowed, the same gate: message passing through fences, the graph `mp_fence_graph` of 8 events: a non-atomic write, a `rel` fence and a `rlx` write of the flag; a `rlx` read of it, an `acq` fence and a non-atomic read. `sw` is from fence to fence. `mp_fence_shape`, `mp_fence_orders`, `mp_fence_fences`, `mp_fence_threads`, `mp_fence_reads_one`, `mp_fence_allowed` |
| `litmus/mp_update` | Allowed, the same gate: `mp_sync` where the flag is written by an update with a release write, the graph `mp_update_graph` of 7 events. `mp_update_shape`, `mp_update_orders`, `mp_update_exclusive`, `mp_update_threads`, `mp_update_values`, `mp_update_allowed` |
| `litmus/mp_chain` | Allowed, the same gate: message passing through a release sequence, the graph `mp_chain_graph` of 8 events in the threads 1, 2 and 4: a release write of the flag, a `rlx` update of it by another thread, and an acquire read of what the update wrote. `sw` is from the release write through `rf ; rmw`. `mp_chain_shape`, `mp_chain_orders`, `mp_chain_exclusive`, `mp_chain_threads`, `mp_chain_values`, `mp_chain_allowed` |
| `litmus/wrc` | Allowed, the same gate: write-to-read causality, the graph `wrc_graph` of 7 events in the threads 1, 2 and 4, all `rlx`: a write, a read of it and a write that depends on the read, a read of that write and then a read that doesn't see the 1st write. `wrc_shape`, `wrc_deps`, `wrc_threads`, `wrc_reads`, `wrc_allowed` |
| `litmus/publish_ok` | Allowed, the same gate: publication, the graph `publish_ok_graph` of 6 events: a write, a release write of its address, a read of the address and a read at it, which sees the 1st write; `publish_forbidden` of `litmus/raw` is the outcome where it doesn't. `publish_ok_shape`, `publish_ok_orders`, `publish_ok_reads_one`, `publish_ok_allowed` |
| `litmus/acqrel_fence` | Allowed, the same gate: `mp_fence` with an `acqrel` fence for the `rel` one and an acquire read of the flag for the `rlx` read and its fence, the graph `acqrel_fence_graph` of 7 events. `sw` is from the fence to the read. `acqrel_fence_shape`, `acqrel_fence_fence`, `acqrel_fence_orders`, `acqrel_fence_threads`, `acqrel_fence_reads_one`, `acqrel_fence_allowed` |
| `litmus/acq_then_rel` | Allowed, the same gate: an acquire read before a release write in each of 2 threads, the graph `acq_then_rel_graph` of 6 events, where the read of the thread 1 reads from the write of the thread 2, and the read of the thread 2, after that write, from the write of the thread 1. `sw` is from each write to its read alone. `acq_then_rel_shape`, `acq_then_rel_orders`, `acq_then_rel_threads`, `acq_then_rel_reads_one`, `acq_then_rel_allowed` |
| `litmus/mp_fence_acqrel` | Allowed, the same gate: `mp_fence` with an `acqrel` fence for the `acq` one, the graph `mp_fence_acqrel_graph` of 8 events. `sw` is from fence to fence, and not from the fence of the reader to itself. `mp_fence_acqrel_shape`, `mp_fence_acqrel_orders`, `mp_fence_acqrel_fences`, `mp_fence_acqrel_threads`, `mp_fence_acqrel_reads_one`, `mp_fence_acqrel_allowed` |
| `litmus/fresh` | Allowed, the same gate, with `raw/reuse`: fresh memory that is shaped and published, the graph `fresh_graph` of 8 events: a write of the octets, a write of the word over them, a release write of the address; a read of the address and a read of the word at it, all but the release `rlx`. `fresh_overlap` says that the octets and the word overlap. `fresh_shape`, `fresh_orders`, `fresh_reads_one`, `fresh_overlaps`, `fresh_threads`, `fresh_unordered`: `hb` doesn't order the write of the octets and the read of the word; `fresh_allowed`, and `fresh_no_reuse`: no undefined behaviour of reuse. The generator knows nothing of reuse, so that is proved by event and by pair in the unit |
| `single/raw` | `single_raw`: raw memory allows each graph of 1 thread; `single_no_ub`: which has no race |
| `lower/lower` | `keep K R`, `lowers H G`: `G` is the graph of objects in the graph `H` of raw memory. Each relation of IMM of `G` is in that of `H` (`lowers_hb`, `lowers_eco`, `lowers_ar`), so `G` is an execution of IMM and consistent where `H` is (`lowers_wf`, `lowers_consistent`), and `object_imm G` where `H` is `raw_consistent` and `G` has `wf_new`, `typed` and `fresh` (`lowers_object`); `lowers_race`. The operators of relations keep `⊆` (`compose_mono` and the like) |
| `opt/raw` | `erases S T e`: `T` is the graph `S` without the event `e` (`erases_events`); `load_twice S T a b` and `store_twice S T a b`: 1 `rlx` load for 2 (the control of the 2nd may depend on the 1st, its address may not), 1 `rlx` store for 2. Proved, not `pub`: where each edge of `S` at `e` has a matching edge of `T` at a twin of `e` or is the pair of twins in `po` (`tw`), `T` consistent in raw memory makes `S` consistent (`td_sound`; where the pair of twins is in `mo`, it asks of `T` that happens-before of 2 `sc` fences is a path of `ar`, `fence_ar`, and `no_loop`) and `hb` between kept events is kept (`td_hb`) |
| `opt/erase` | What `erases S T e` gives: each relation of `T` is the kept one of `S` (`erases_po`, `erases_rf`, `erases_mo`, `erases_rmw`), labels are equal (`erases_label`), the classes are those of `S` without `e` (`erases_R`, `erases_W`, `erases_F`, `erases_access`), `erases_hb`: `imm_hb T ⊆ imm_hb S`. No `imm_wf T` from `imm_wf S`: false where `e` is the exclusive read of an update |
| `opt/load` | `load_twice_sound`: `S` is consistent in raw memory where `T` is; `load_twice_hb`: `hb` between kept events is the same; `load_twice_ub`: undefined behaviour of `T` is that of `S` |
| `opt/store` | The same 3 of `store_twice`: `store_twice_sound`, `store_twice_hb`, `store_twice_ub`, with `raw_no_loop` and `imm_fence_hb_ar` of `raw/paths` |
| `opt/object` | The same 2 optimizations in the model of objects, where `S` needs `ex_wf` and not `imm_wf`: `obj_load_twice_sound`, `obj_store_twice_sound`: `S` with `wf_new`, `typed` and `fresh` is `object_consistent` where `T` is; `obj_load_twice_race`, `obj_store_twice_race`: a race of `T` is a race of `S`. Not `pub`: the interface `ow` (the part of `tw` without dependencies, with the order of the twin) keeps `sw`, `hb`, `rpo`, `rhb` and `eco` up to the pair of twins (`tx_maps`) |

So what is proved of all graphs of `raw` holds of each graph of `tso` with `imm_wf` and `tso_events`, and of `single` with `imm_wf`; the gate is `memory-targets`.
For machine code more is needed, which is not proved here: the program has no `raw_ub`; each access is 1 event of the machine, whole, with the same location and value;
the program has no `raw_reuse` for the locations that overlap; an update is 1 locked instruction; each fence, also `acq`, `rel` and `acqrel`, is an `mfence`. On amd64 a fence that is not `sc` could cost nothing, but no theorem covers that

`raw` compares locations by equality, and a read takes its value from 1 write of its own location. Octets may still be under 2 locations, such as an octet and a word:
`O` of `raw/reuse` says which locations have a common octet, and `raw_reuse G O` is undefined behaviour of 2 kinds. `raw_mixed`: 2 accesses of threads, of overlapping
locations, 1 of them a write, that the order of reuse doesn't order. `raw_stale`: a read after a write of an overlapping location, with no write of the read's own location
between them, both in that order. The order of reuse is `raw_seen G`, `hb ∪ po ; [B] ; (ar ∪ addr)*` with the barriers `B` of publication: happens-before, and from what a thread did
before a barrier to each event that the barrier reaches by `ar` and by address dependencies, which is what the publication condition orders. Happens-before alone would make a normal
program undefined: a thread shapes fresh memory, zero octets and then a word, and publishes its address by a release write; another thread loads the address by a `rlx` read and
reads the word through the address dependency. `hb` orders nothing between the 2 threads there (`fresh_unordered`), and publication does (`litmus/fresh`). So memory that was freed can get another shape, where the accesses are ordered and a write comes before the first read; in the same shape it needs neither.
A value doesn't pass from 1 location to another. That the models of hardware, which also compare locations by equality, say what a machine does for a program
without `raw_reuse` is not proved

An object of `object` consists of slots and octets. A location of an object is a slot, an octet or a range of octets, and no 2 of these at once (`sorts_disjoint`).
A range is no 3rd part of an object: `loc_range O A N` is the location of an atomic access of the `N` octets from the offset `A`, which is 1 event.
Each access is of a location of an object (`typed`, `typed_located`), and no init event is (`wf_new`). Init events are writes,
so a consistent graph of objects has no init events (`object_no_init`), and a read reads from a write of the program.
`execute` asks `ex_complete`, each read has a write to read from: a program stores to a location before it loads from it,
and a load of a location with no write has no step, which is not undefined behaviour.
An access of a slot may be atomic or not: `typed` asks of the orders only that an access of an octet is `na`, and that an access of a range is not `na`
and is of 1, 2, 4 or 8 octets from an offset that is a multiple of that size (`range_ok`).
Mixing is undefined behaviour (`mixed`, in `object_ub`): 1 location with an `na` access and an atomic one, or 2 accesses of locations that `overlap`,
an octet and a range that has it or 2 ranges with a common octet. It does not go by happens-before

`fresh`: each access that mentions an object, by its location or by a ref as its value, is after the `new` of the object in `(po ∪ rf)+`,
and is not before it in `po`. `(po ∪ rf)+` may have cycles (load buffering), so only `po` is forbidden backwards.
Thread creation is not modelled, so a ref reaches a thread only through memory: a graph where the first event of a thread is a write
to an object has no `(po ∪ rf)+` path from the `new` to that write, and `fresh` leaves such graphs out

In `raw` and `tso` internal and external go by `po`, not by threads, as their sources have it: `rf` from an init write is internal there.
An `na` access counts as `rlx` in the relations of `raw`.
In `tso` every fence is an `mfence`. The kind 3 is `new` of `object`, whose start graph is the empty class

That machine code has only graphs of `tso`, and code lowered from objects only graphs of `object`, is not proved here
