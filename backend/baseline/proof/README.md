# Towards a proof of the baseline compiler

- `records.{mm0,scm}`: which octets are the records of which program, for the input in rank 0
- `code.{mm0,scm}`: the compiler itself as a program of `model/yair/raw`, all macros expanded. **Written by `../tests/code.sh YA-ELAB --write`**; without `--write` that says
  whether they still are what the source gives, as `../tests/check.sh` does too
- `terms.scm`: how a block becomes a term, for both `code.scm` and the tool
- `walk.scm`: makes a theorem of what a block does from its entry in `compiler-blocks`; its head says how to call it and how to read the theorems. It puts together `words`, `steps`,
  `shifts` and `lists` (1 theorem for each op, a deduction under what is known on the path), `bounds` (of indices), `calls` (words that are blocks, and Linux), `octets` (the first
  octets of a word whose others were overwritten), and `number-proofs.scm` with `digits` for the constants
- `rank-0.scm`: what the walks take as given for an input of rank 0 whose output is an ELF: the fields of the arena that have 1 value then, and the parameters that are addresses in
  the arena
- `walk-*.{mm0,scm}`: these theorems, by groups of blocks. **Each `.mm0` is written by `../tests/walks.sh YA-ELAB --write`**
- `contracts.{mm0,scm}`: what procedures do for all their callers, from their walks: `assign`, and `evict` behind its first block, which calls `assign`. The judgements are those of
  `model/yair/raw/compose.mm0`
- `regs*.{mm0,scm}`: the registers as those of `bl-select`. `regs` has the relation `rl_regs`; `regs-calls` has `evict`, `take` and `given` whole, of words and memories alone;
  `regs-steps` says that they are `bl-evict` and `bl-take`; `regs-contracts` puts both together, also for `assign`, for callers. `regs-octets` has the relation of the output to a list
  of octets, `regs-code` that of a word that is stored to one, `regs-parts` has REX, ModRM and numbers of 4 octets, and `regs-emits` the instructions. `regs-spill`: `evict` and `take`
  write `bl-spill`. `regs-words` and `regs-queue`: sums as words, and the ring as a list
- Those that write instructions: `regs-ops`, `regs-const` and `regs-puts` have the octets, as words and as what the old compiler puts for `bl-rr`, `bl-ri`, `bl-shift`, `bl-low` and
  `bl-const`. `regs-adds` has the relation of 1 step, which adds octets and leaves the registers as they are, and how steps come together. With it `regs-moves` has `emit-constant`,
  which writes `bl-const`, `regs-narrow` has `narrow` with `bl-mask`, `regs-fetch` has `fetch` with `bl-load` and `move` with `bl-mov`, and `regs-alu` has `alu` with `bl-alu`. The
  contract of `emit-label` is a premise of the last 3, in the form that `regs-labels` gives it: where a label is, the octets have holes. `ll_lab` of `labels-lab` is this premise
- Those for `free`: `regs-frees` and `regs-left` have its loop `each` as lists, `regs-rooms` the room for several `evict`s, `regs-during` the memory in the middle of the loop, and
  `regs-end` that behind it. `regs-back` has the loop `back`, which writes the ring anew, and `regs-rest` the new queue by its indices. `regs-each` puts them together: `free` writes
  `bl-spills` and leaves the registers of `bl-free`. It takes `abl_regsOk`, which all steps of the old compiler keep, and `rl_order_ok`: the table `order` is as `fill-order` writes it.
  On its way all states are in `ob_K`; `regs-inside` has that for the blocks of `free` and for the classes of states of all other calls
- Those for the start of a block, where the registers are those of `bl-enter`: `regs-entry` has its queue as a list, and `regs-enter` the loop `queue`, which writes that as the ring;
  `regs-seats` has its places as a list, and `regs-params` the loop `parameters`, which writes those. `regs-start` puts both loops together. **It takes as given that all names are in
  cells** (`rl_places M A sx_noPlace`), as they are for a new generation, that no arm is open, and `rl_item_ok`: where the item is and how many parameters it has
- `labels*.{mm0,scm}`: the addresses of blocks that aren't known yet, see below
- `shape.scm`: what holds at the start of each block between the first record and the end of a run: tables by hand, and the search for the rest. `facts.scm` reads the theorems of
  `walk-*.mm0` as data and decides sums. `shape-facts.scm` is the result, **written by `../tests/shape.sh YA-ELAB --write`** in 3 minutes; without `--write` that says in 1 whether
  these facts follow at all jumps, calls and returns, and give all that the walks ask for. A check on the host, not a proof

## Layer 1: never stuck, never wrong

The proof that these facts are kept. The `.mm0` of `targets`, `invariant`, `members`, `safe-*`, `whole` and of all units of the 2nd table are **written by
`../tests/safe.sh YA-ELAB --write`**

| Unit | |
|---|---|
| `linear`, `certificates.scm` | Sums of multiples, and proofs of linear goals by the multipliers of the simplex in `facts.scm`: no search, 1 step for each fact that is needed |
| `state`, `ops` | Parts of memory, the words in them and what a store leaves of these; words as sums, and the ops whose value is no sum |
| `tables`, `low` | The entries of tables, and the lowest octet of a word |
| `args` | The parameters of a block as the names of its body |
| `targets` | `yv_target_BLOCK`: the word of a block is one to go to |
| `formulas.scm`, `invariant` | The rows of `shape.scm` as definitions: `yv_state`, `yv_at_BLOCK` and, for what a procedure returns to, `yv_back_PROCEDURE`; what keeps each |
| `safe.scm`, `safe-*` | `yv_BLOCK`: a walk whose hypotheses all come from these facts, and whose ends have them again. `shape-calls.scm` has the budgets of calls. `waiting` in a unit are its blocks without a proof. `share.scm` makes equal parts of a proof 1 object: `whole` has all of them in memory |
| `states.scm`, `members` | `yr_I L J`: the states at the start of each of the 362 blocks, by a tree of 20 groups, and the class `J` for other blocks. `yr_at_BLOCK` puts a state in it without a look at the other blocks |
| `closed.scm`, `whole` | `yr_R L J RUN` and `yr_D L RUN`: the states of all blocks, and of those with a proof, in 1 run: the arena, the input, the parts of the output and the memory `Source` at the start. `yr_keeps_run`: from `yr_D` only to `yr_R`. `yr_I L J` and `yr_W L` are the same of any run. `yr_keeps`: `yk_safe P L (yr_W L) (yr_I L J) yg_all`, i.e. from `yr_W` the compiler isn't stuck, does nothing wrong and goes only to `yr_I` |

The premises of `yr_keeps`: the program `P` has the blocks of the compiler (`blb_has P`); each name has 1 body in `P` and 1 word in `L`, and no 2 names share a word (`yw_links P L ∧ yw_alone L`).
`yr_next`: a state at the 1st `next` that has the shape (`yv_state`) is in `yr_W`. `start-whole`, below, leads to such a state

What holds beside `yr_R`, in the same run:

| Unit | |
|---|---|
| `record-forms.scm`, `kept` | The formulas: `yj_tables`, the parts of the arena that nothing writes behind the 1st `next`; `yj_same`, these and the records of the open branches and of the changes; `yj_rows`, what the table `rows` has |
| `keep-*` | `yj_BLOCK`: a walk again, whose ends say what is still as at its start, or what was written to a record |
| `safe-records`, `keep-records` | `yv_BLOCK` and `yj_BLOCK` of the 6 blocks that need more than `yv_at_BLOCK`: a hypothesis `g` on the records, or `rw` on the table `rows` |
| `rows` | The rows of a table that is as at the start |
| `read` | `yj_J1 A Source`: the states whose tables are as in `Source`, and whose item has an op, unless the text of a refusal is there. **`yj_reads`, for proofs on what the compiler reads: in such a state of `yr_any` the tables and the input are as in `Source`** |
| `rowed`, `read-blocks` | `go` and `finish_34` go only to `yr_R`, where `rows` is right at the start (`yj_rows`); they and the 352 blocks of `yr_D` stay in `yj_J1` |
| `read-all` | `yj_part`: `yk_part P L (yr_D ∩ yj_J1) yj_J1 yg_all`. `yj_keeps_rows`: from the 354 blocks, `yr_D` and `yr_E`, in `yj_J1` only to `yr_R ∩ yj_J1` |
| `log` | `yj_log`: the open branches and the changes. Each branch has its `quad` in the output, registers in its ring, and a `mark` that is a whole number of changes; the marks don't fall, and none is behind the last change. Each change has the place of a name and what may go back there |
| `logged` | `yj_J2 A Count Opens Opens_end Out End`: the states where `yj_log` holds up to `open` and `change`, and at `save`, `first_arm_82`, `undo`, `restore` and `sink_arm` what they need of their parameters |
| `recorded`, `logged-blocks` | `second_arm`, `undo`, `sink_arm` and `restore`, the class `yr_G`, go only to `yr_R`, and stay in `yj_J1` and `yj_J2`; the 354 other blocks stay in `yj_J2` too |
| `logged-all` | **`yh_keeps_all`: from the 358 blocks, `yr_D`, `yr_E` and `yr_G`, in `yj_J1` and `yj_J2` only to `yr_R`, `yj_J1` and `yj_J2`** |

`yj_rest J`: the 5 blocks of `rows` without a walk are in `J`

This isn't yet that the compiler is never stuck: a state of `yr_R` may be at 1 of the other blocks. Some of these need what the shape of memory doesn't say. The class
`ob_K A Out End` has that, and it is a premise of their states, never shown for a state they go to:

| Blocks | What `ob_K` asks for |
|---|---|
| `resolve`, `sink_block_246` | `ob_at_resolve`, `ob_at_entry`: the site that the link leads to has 8 octets in front of `End` |
| `free_43` | `ob_at_spare`: a slot that is kept has a place in `spare`, and one whose register is lost is behind this place |
| `to_a_page`, and `sink_image`, `sink_float_1`, `sink_float_2`, `sink_float_compare`, `sink_float_to`, which have no walk and are in `J` | `ob_beyond`: the state isn't there. They are for images and floats |

| Unit | |
|---|---|
| `open-walks`, `open-blocks` | `yv_BLOCK` and `yj_BLOCK` of the first 3, the class `ob_G`; `ob_K`; and that these 3 go only to `yr_R`, `yj_J1` and `yj_J2` from their states in `ob_K` |
| `open-all` | **`ob_safe`: from each state of `yr_R` in `yj_J1`, `yj_J2` and `ob_K` nothing is stuck or undefined, and the compiler goes only to states of the first 3. `ob_program`: so the program is safe if the loop comes from a class `N` back to it by way of states of `I`, where `N` and `I` are in `ob_K`** |
| `open-links` | What the labels and the registers say of these 3 blocks, in words of memory |
| `open-fill` | `ob_resolve_in` by `ll_during`, `ob_entry_in` by `ll_state`, `ob_spare_in` by `rl_left`: these blocks have what `ob_K` asks for, and by `ob_K_there` a state that has it is in `ob_K`. By `ob_K_block` all states of any other block are. `ob_sink_block` is `ll_sink_block` with the states in between in `ob_K` |
| `open-to` | `ob_to`: `lc_to` for a class that the program keeps only from its states in a 2nd class `G`, in which the run has to stay, with the same rules for a block, a call and a loop |
| `open-layer` | `ob_states`, the states of layer 1. `ob_layer`: they have the premise `lc_layer` of the loop. `ob_layer_keeps`: the program keeps them from those in `ob_K`. **`ob_compiler`: the program is safe if from each state of a class `N` the run comes to `N` in `ob_to`, with `ob_K` for `G`** |
| `open-loop` | Layer 1 and the invariant of the loop go into 1 unit |

Left for the loop: the premise `part` of `ob_compiler`, for which the ops of the loop are to be joined, and that the output so far ends 4 octets or more in front of `End`


## Labels

A ghost set `S` has the sites: `pair p (pair l f)` for 4 octets at `p` that wait for the block `l`, with 1 for `f` where they get the distance. The site of an open branch has a number behind
the blocks for `l`. `ll_state M A O B C Z S` says that the memory `M` has the links of `S`: from the entry of a block to its last site, and from each site to the one before it.
`ll_fits` says which finished files are possible, and `ll_less` that a step left only files that fitted before

| Unit | |
|---|---|
| `labels`, `labels-state`, `labels-file` | The definitions, and the lemmas without the compiler: a site more, a site less, writes elsewhere, the end |
| `labels-words`, `labels-writes`, `labels-put` | Links as words, `ll_state`, and what 4 octets for a label do to it, with the address known or not |
| `labels-emit`, `labels-calls`, `labels-lab` | `ll_emit_label`, the contract of `emit-label`, and `ll_lab`, as `fetch`, `move` and `alu` ask for it |
| `labels-still` | `ll_still`: writes that touch no entry, no octet of the output and not `out`, `bias` and `blocks` (`ll_spared`) leave all as it is |
| `labels-halves`, `labels-resolve`, `labels-loop`, `labels-blocks` | A store to the low half of a word, 1 round of `resolve`, the memory in the middle of it, and `ll_resolve`, the contract of the loop. In `ll_resolve_by` the states in between are in any class that has those of the blocks |
| `labels-arms`, `labels-branch` | The site of a branch: `ll_first_arm` up to `save`, `ll_saved` for the end of `save`, and `ll_sink_arm` up to `restore` |
| `labels-end` | `ll_start`, `ll_sink_block`, i.e. `resolve` from `ll_state` to `ll_state`, `ll_sink_block_by`, the same by `ll_resolve_by`, and `ll_all_known`: with all entries odd and no open branch a file that fits has the octets of the memory |

`ll_state` is only for output of less than 2^31 octets. `emit-label` goes on behind that, and `ll_put` says that it writes nowhere else then. The other blocks don't get there: they come
behind `enter`, which refuses output that is longer than `longest`, and `ll_short` says that this is enough. That they come behind it is read off the source, not proved

Taken as given: 8 octets at each site are mapped, also at the last one (4 behind the output); the item isn't in the output and not in the entry; the address of a block is below 2^32; and
for `sink-arm`, that the record of the branch has a site of `S`. **Nothing is said of paths that don't end**: `yk_until` is partial correctness

## The arguments of a jump

The way to a contract of `arguments` with the code of `bl_args`. In the middle of each loop the rest of that code is a function of the lists the loop has, so each round says: what was
written, and behind it the rest, is the same as before. Of the loops only `clear-reads` has its invariant yet, and the contract itself isn't proved

| Unit | |
|---|---|
| `args-lists` | The functions for the rest: `ag_first` and `ag_again` in `sort` and `sort-late`, `ag_pend` for `unkeep`, `ag_tally` for the table `reads`, `ag_at` for `moves` and `late`, each with its equations |
| `args-steps` | 1 round of `sort`, `sort-late`, `keep` and `unkeep`, and the ends of the loops, on the lists |
| `args-tally` | `ag_sum`: what `reads` holds while the moves are sorted. It changes as the code changes it, and it is 0 just where `bl_sort` does a move in its turn |
| `args-cells` | Stores to `reads`, `moves` and `late`: what is in the cell, and that the other cells stay. `ag_tables`, all that the loops write beside the output, and what the tables have of a list |
| `args-to` | `ag_in`, the states of a call, and generators for blocks and loops in `ob_to`, where a loop may have an invariant beside layer 1 |
| `args-walks` | Each block but `bring`, which returns: `ag_u_BLOCK`, that its state is in `ob_to` if those it goes to are |
| `args-paths` | `round-theorems`: a loop over several blocks, with the invariant at its start, after a round and where it is left as premises |
| `args-clear` | `ag_clearing`, the invariant of `clear-reads`: it holds at the start and is kept by the store of a round; `ag_r_clear_reads`, the rule for the loop with it, where these are still premises |

## From the input to the code

`loop-state` has the invariant of the loop, `lc_next`. It says what holds at the start of `next` beside layer 1: the input that is left as a
part of `br_program`, the registers and labels as `rl_regs` and `ll_state`, the open branches by their records, and the open statement `lc_open`: in each finished file that fits the output
so far, all blocks that were seen have their `rbe_row`, if what is still to be written gets its `rbe_Code`

That an op keeps it, from `go` with the record read (`lc_go`) to `next` in an open body when no comparison waits, is `lc_const`, `lc_add`, `lc_sub`, `lc_and`, `lc_or` and `lc_exit`, in the form `ob_to` with `ob_K` for its class. Their premises
`lc_layer` and `keeps` are `ob_layer` and `ob_layer_keeps`. The units `loop-*`, each with its theorems in its first lines:

- **The form without the compiler:** `open`, `read`, `octets`; `fork`: the open statement where a body splits in 2 arms, and where the 2nd one starts; `arms`: what `lc_rest` says of the open branches, with 1 more or the last one less
- **From `next` to a row, for all ops:** `to`, `inside`, `walks`, `steps`, `known`, `path`, `item`, `way`, `row`, `kinds`, `words`
- **What a row leaves as it was:** `loose`, `calm`, `was`, `past`, `rest`, `facts`, `writes`, `quiet`, `gone`, `marks`, `slots`
- **What a row writes:** `fronts`, `sizes`, `label`, `told`, `piece`, `grow`, `calls`, `ran`, `does`
- **The invariant behind a row:** `let` and `after` for any `let`, `ending` and `close` for the end of a body, `split` for a new open branch, whose record `fresh` has
- **At `go` and `flush`, for all ops:** `go` has the invariant where the record is read, `lc_go`. `enter`: from `next` the run comes to `go`, where no comparison waits or the record is the branch on it, or to `flush`, where one waits, and `lc_go` holds there
- **The ops:** `ops`, `forms`, `binary`, `codes`, `sum`, `body`, `add`; `const-walk`, `const-next`, `const`; `exits`, `leave`, `exit-walk`, `exit`; `test`: the octets of the test of a branch, `branch-walk`: from the row of a branch that isn't fused to `first-arm`, `save`: the loop that puts the ring into the record of a branch, `jump`: the octets of its jump in each file that fits, `opened`: the record and the output behind the blocks from `first-arm` to `next`, without the compiler, `arm-walk`: the run through these blocks, `stays`: what these blocks leave as it was, `branched`: the state at `next` with the 1st arm open, `parted`: what the record of a branch says of its arms, `branch`: a branch that isn't fused, from `go` to `next` in its 1st arm; for the 2nd arm `undone`: what `undo` gives back of each place and time, `arm-steps`: what its blocks do, `undo`: the loop that takes the changes back to the mark, `restore`: the one that puts the ring of the record back, `rejoined`: the registers, the labels and where the jump lands behind these blocks, without the compiler

## From `compile` to the 1st `next`

For an input of rank 0 whose output is an ELF. The same generator, with the state `ys_state` instead of `yv_state`: the arena is zeros from `mmap`, which each store of the start keeps within
what `yv_tables` says. The `.mm0` are written by `../tests/safe.sh` too

| Unit | |
|---|---|
| `start-shape.scm`, `start-state` | What holds at each block of the start, a table by hand: `ys_state` and `yv_at_BLOCK`, among them how far each loop that clears or fills is |
| `start-blocks` | `yv_BLOCK`: a walk whose ends have these facts again |
| `start-keeps` | `ys_until`: from these states (`ys_D`) the compiler comes to the 1st `next` (`ys_N`), or exits with 1. On no way it is stuck or does anything undefined |
| `start-entry` | `ys_given M A In N Room`: what `compile` needs of its arguments. `ys_entry`: then `ys_state` and `yv_at_compile` hold |
| `start-next` | At the 1st `next`: `yv_state` with the memory there for `Source`, the input as it was given, `yj_rows`, `yj_all`, the op 0 of the item, and `ys_header M Out`, the octets of `head` |
| `start-arena` | `ys_arena`: the tables `order`, `gen` and `places` there, in words of memory |
| `start-tables` | From `ys_arena`, for the proofs on registers: `rl_order_ok`, and `rl_places M A sx_noPlace`, i.e. no name has a place |
| `start-registers` | `ys_ready_registers`: both hold in a state of `ys_first`. It imports the walks and the units on registers, whose names must differ |
| `joined` | Only imports: the units on the compiler and `raw-elf-final`, on its output, in 1. A name that both sides declare shows up here |
| `start-memory` | For the blocks in front of `compile`: `ys_reads`, the events of the reads and the octets they gave in all, which each `read` of the loop makes longer; and a word of a new area is 0 |
| `start-way` | **`ys_to_next`: from `compile` with `ys_given` the compiler comes to the 1st `next` in a state of `ys_first`, or exits with 1.** `ys_first` is `ys_ready`: all of `start-next`, and `ys_arena` |
| `start-whole` | `ys_ready_goes`: such a state is one that `yh_keeps_all` starts from |

`ys_header` has all words of the ELF header, of its 2 program headers and the first 2 moves of the code but those at 152 and 160, the sizes that `sink-finish` writes. It is no `elf_file` yet.

## From `start` to `compile`

For any input. Its octets are what the calls of `read` gave, and they may give anything, so nothing is asked of them but at `compile`

| Unit | |
|---|---|
| `start-areas` | Areas from `mmap`, which may be at address 0: what was there before is beside them, and keeps its octets |
| `start-front` | `ys_front_safe`: from `start` the compiler comes to `compile`, or exits with 2: an area isn't given, a `read` fails, or the input has 2^32 octets or more. There `ys_input T M In N H` holds: the input in memory is what the reads gave, and `H` is the trace `T`, these reads, and a last one that gave nothing. If the input has a header (`ys_headed`: at least 64 octets, rank 0, an ELF), `ys_given` holds too |
| `start-trace` | `ys_trace_safe`: between `compile` and the 1st `next` no block adds to the trace, but those of a refusal |
| `start-program` | **`ys_from_start`: from `start` the compiler comes to the 1st `next` in a state of `ys_begun`, or to `compile` with an input that has no such header (`ys_foreign`), or exits with 1 or 2, or doesn't end.** `ys_begun` is `ys_ready` with the trace of the reads. `ys_start_safe`: it is never stuck on the way |

What the compiler does with an input of `ys_foreign` isn't proved here. Of the trace at an exit nothing is said

`ys_foreign` is empty if each input that may be read is a program for an ELF, in the sense of `br_program` (`ob_given T`):

| Unit | |
|---|---|
| `open-count` | `ob_count D N C`: `D` has `C` of the numbers below `N`; and what 1 block more does to it |
| `open-kept`, `open-places` | `ob_blocks_room`, by the induction over `br_rule`: between the 2 places of `br_is_blocks` there are 64 octets for each block that was seen |
| `open-header` | **`ob_headed`: where the octets of a program of `n` blocks for an ELF are, `ys_headed` holds and `ys_count` is `n`. `ob_from_start`: `ys_from_start` without the end `ys_foreign`, by `ob_given`** |

`ob_given T` is left to who says what the reads of the trace `T` may give

## What holds at a block

The facts of `shape-facts.scm` are on sums of the parameters, the words of memory at such a sum (`(W . SUM)`) and the ends of the parts of memory: the arena, `Blocks`, `Opens`,
`Opens-end`, `Out`, `End`, the input from `In` to `Stop`. In a procedure `octets` and `changes` are what its caller still needs behind the return.

By these facts an item with `e` more names needs at most the larger one of 161 and 34e + 56 octets behind `enter`, with what `flush` writes, and `enter` asks for 34e + 172.

Taken as given, not checked:

- `to-a-page`: a page ends where the offset has 12 zeros
- The rows 117 to 120 and 140, which have no walk

`free+43` is taken as given by `shape.sh` too, and is proved from `ob_K`. That the loop in `save` writes all of an entry of `opens` is in `yj_J2`

## The blocks that are walked

All that an input of rank 0 whose output is an ELF gets to, 401, and the 20 of `next-record` that only higher ranks do.

| Unit | Blocks | |
|---|---|---|
| `walk-start` | 39 | `start` to `loaded`, `compile` with its loops up to the first item, `head` |
| `walk-next` | 63 | `next`, `next-record`, `unused`, `types`, `enter`, `flush`, `go`, `second-arm`, `undo`, `ended`, `finish`, `compiled`, `drain`, `refused`, `digits` |
| `walk-places` | 51 | The procedures `emit-label`, `emit-constant`, `assign`, `fetch`, `move`, `alu`, `narrow`, `evict`, `take`, `given`, `free`, `compare`, `signed`, `locked` |
| `walk-numbers` | 118 | The rows for constants, addresses, arithmetic, bits, shifts, comparisons and widths |
| `walk-control` | 150 | The rows for memory, Linux, branches, jumps, the exit and `sink-block`, `op-arm`, the procedure `arguments`, `sink-finish` |

Not walked: the rows for floats (117 to 120), the image (140), WASM, those of ranks 1 and 2, and of the start `clear-arities`, `wasm-start`, `compile` at +1297, +1305, +1310, +1315,
+1318 and +1560, and `write-` with `behind`, `others`, `rows`, `wasm-atomics`, `wasm-floats` and `wasm-rows`.

## What the walks ask for

These are the hypotheses `r*`, `o*`, `b*`, `i*`, `t*` and the fixed `w*` of the theorems, each under the conditions of its path. `A` is the arena; a name in capitals is the word that
the field of this name has; sizes are in octets. † is a block that only higher ranks get to. A hypothesis that can't hold makes a theorem say nothing, and `ya-prove` doesn't see that:
a parameter that is an address in the arena needs an entry in `rank-0.scm`.

| Field | Kind | Fact | Blocks |
|---|---|---|---|
| all | area | `A`, all of the arena | 302 |
| `item` | area | `Item`, a `work` | 140 |
| `item` | apart | `Item`, a `work`, and the arena from `blocks` to its end: it is on the stack, in `current` or elsewhere | 20 |
| `pos` | area | `Pos`, 8; or 10 to 16 for several stores, 168 in `sink-finish-entries+47` | 54 |
| `pos` | apart | the same octets and all of the arena | 54 |
| `pos` | apart | the same octets and `Item`, a `work` | 16 |
| `pos` | area, apart | an earlier `Pos`, 8, and the arena; `Item` (`update-loop+126`); the octets at `Pos` (`locked+44`, `sink-finish+80`) | 4: `emit-label+29` `locked+44` `update-loop+126` `sink-finish+80` |
| `out` | area, apart | `Out`, 192, 168 or 64, and the arena; `Pos`, 168 (`sink-finish-entries+47`) | 3: `head` `sink-finish` `sink-finish-entries+47` |
| `out` | area | 8 in the output where an address is missing | 2: `resolve` `sink-arm` |
| `out` | area | the rest of the output, from the offset that is written up to its size | 1: `drain` |
| `blocks` | area | `Blocks` + 8 · a block's number, 8 | 6: `emit-label` `sink-block+246` `sink-block+225` `sink-block+216` `resolve` `clear-blocks` |
| `blocks` | apart | the same octets and the arena; `Pos`, 8 (`emit-label`); `Item` (`resolve`) | 2: `emit-label` `resolve` |
| `open` | area | the `branch` at `Open` or 1 before it, or a part of it | 5: `first-arm` `sink-arm` `restore` `second-arm` `undo` |
| `open` | apart | the same octets and the arena; `Pos`, 8 (`first-arm`) | 3: `first-arm` `restore` `undo` |
| `change` | area, apart | `Change`, or 1 before it, 24, and the arena | 2: `assign` `undo` |
| `next` | area | the record at `Next`, or a part of it, and its words | 6: `next-record` `next-record+136` `next-record+248` `unused` `types` `next-record+186`† |
| `next` | apart | the same octets and the arena | 2: `next-record` `next-record+136` |
| `list` of an item | area | `Work_list` + 8 · (i - `Work_front`), 8 | 7: `out` `gather` `loads` `bring` `parameters` `transfer` `transfer+201` |
| `list` of an item | apart | the same octets and the arena | 1: `gather` |
| `places` | bound | a name, below 4096 | 21: `alu` `alu+190` `arguments+96` `arguments+226` `arguments+233` `arguments+470` `arguments+591` `copy+85` `evict+75` `fetch` `fetch+107` `given+41` `move` `move+60` `save` `restore` `sink-cas+234` `sink-cas+246` `sink-update+263` `sink-lshr+133` `sink-shl+150` |
| `places` | inside | the address of a name's place, 16 | 3: `assign` `assign+14` `undo` |
| `ring` `spare` `order` `moves` `late` | bound | an index, `Head` too, below 12 | 10: `take` `given` `free+43` `queue` `sort` `sort-late` `keep` `unkeep` `arguments+226` `arguments+463` |
| `ring` | area | an entry, by its address as a parameter, 8 | 3: `first-arm+82` `free+48` `free+67` |
| `reads` | bound | a register, below 16 | 3: `sort` `sort-late` `arguments+226` |
| `fronts` of an item | bound | an index, below 3 | 5: `out` `gather` `loads` `bring` `parameters` |
| `rows` `used` | bound | an op, below 141 | 3: `go` `unused` `next-record+259` |
| `shapes` | bound | an index, below 512 | 1: `sink-finish+80` |
| `stack` | inside | `Top`; and for a `work` that is taken 128 before it | 2: `enter` `next` |
| `current` | area, inside | the octets of `current`, by its address as a parameter; a sum without a carry (`digits`) | 3: `digits` `refused+18` `next-record+127` |
| `head`, 7 fields of the header | inside | the address of the field as a parameter | 8: `given+41` `compile` at +1657 +1654 +1651 +1648 +1646 +1643 +1624 |
| `rows` | target | the word of a row is a block that takes `A` | 3: `go` `undo` `finish+34` |
| the frames of procedures | target | the word that a procedure returns through is a block that takes `A`, and for `fetch` and `take` a word too | 18: the last block of each procedure, `fetch+30` and `signed+36` |
| all | links | `L` has a word for each block (`links`), where a block stores the address of one | 131 |
| `rank` `lowest` `shift` | fixed | 0 | 4, 3, 3 |
| `ops` `final` | fixed | 37 | 2, 2 |
| `heap` `stage` `lambda` `lambda-end` | fixed | 0 | 1 each, in `next-record`† |
| the input | area | its header or a part of it, up to 64 | 6: `loaded` `clear-header` `compile` `compile` at +1664 +1638 +1629 |
| the input | apart | words of the header that are changed and the arena | 3: `compile` `compile` at +1638 +1629 |
| the input | area | the rest of the 2^32 octets, behind those that were read | 1: `fill` |

Each access has the word that it loads as a variable (`w*`), so that the ends say what is in memory by these names.

## Names in `code.mm0`

`-` and `+` of the source are `_` here: the block `loaded+61` is `loaded_61`.

| Name | |
|---|---|
| `bln_NAME`, `blb_NAME` | The number and the body of a block. Bodies name other blocks by their `bln_` |
| `blb_has P` | The program `P` has all blocks. `blb_at_NAME` takes 1 of them out, with the types of its parameters |
| `blb_row K B`, `blb_record_row K B`, `blb_wasm_row K B` | The table `rows`, `record-rows` or `wasm-rows` has the block `B` for `K` |
| `blc_NAME` | A `define` |
| `blf_FIELD`, `blf_STRUCT_FIELD`, `blc_size_STRUCT` | The offset of a field of the arena or of another struct, and the size of a struct |

A body has the numbers themselves, not these names, as the text of YAIR does. Its own names are those of the records: the parameters from 1 on, then each `let`. Each access of
memory is a plain one with the alignment 1.

For a proof on the host `code.scm` also has `compiler-numbers`, `compiler-tables` and `compiler-blocks`, the same as lists.
