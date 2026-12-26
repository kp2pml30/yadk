# The reader of the Lisp in M-YAIR

From core text, which `../expand` writes, to the records of rank 2 that `backend/baseline` compiles. It is written in M-YAIR (`frontend/myair`) and
stands where `../push` with `backend/baseline/records.scm` stands today. Nothing here is proved yet; the tests compare it with `../push`.

	cat RUNTIME PROGRAM.core | reader | baseline >PROGRAM
	cat RUNTIME PROGRAM.core | both >PROGRAM

`both` is the reader and the baseline as 1 program, which compiles the records where they lie. It has 0 as its exit, 1 for a text that is refused, with
nothing on stdout, and 2 if Linux fails or the input has 2^32 octets or more.

## Build

From the root of the repository, with `r=frontend/lisp/reader` and `b=backend/baseline`:

	ya-elab -I elab -I . $r/runtime.scm RUNTIME
	ya-elab -I elab -I . frontend/myair/main.scm $b/start.myair $r/{parts,arena,main,write,text,records,forms}.myair >reader.yair
	ya-elab -I elab -I . cmd/yc.scm reader.yair reader
	ya-elab -I . frontend/lisp/expand/main.scm frontend/lisp/library/{list,io}.scm PROGRAM.scm >PROGRAM.core

`both` has the files `$b/{parts,arena,start}.myair $r/compile.myair $b/{main,loop,amd64,objects,lisp}.myair $r/{parts,arena,main,text,records,forms}.myair`, in
this order: the first block is where a program starts, and the blocks of the baseline have the same numbers as alone, by which its proofs hold.

## The input

The blocks of the runtime, then the text. In front are 8 words of 8 octets: 1, the number of blocks, 1 (their rank), 0, how many octets their records
have, and 3 times 0. The records follow, and all behind them is the text.

**That the blocks are those of `../lower/runtime.yair` is a premise**, of the theorem to come too. The reader copies them without a look: with others the
output may do anything. `runtime.scm` writes the right ones.

The text is that of `../push/read.scm` and `text.scm`, so one that these refuse is refused here. More is taken only for the word `#let`, as a
form and, as any other word, in a quoted datum. `(#let NAME VALUE BODY)` means `((#lambda (NAME) BODY) VALUE)`. It is op 100, `bind`: no closure and no call.

## How

- **`text.myair` reads the text once**, an octet at a time, to a node for each datum. What is being read and the class of the octet say what to do. Words are
  numbered by a tree with 4 steps for each octet, whatever the words are: there is no hash and so no bad case
- **`forms.myair` goes through the nodes once.** The top item of a stack writes its records and pushes its items. A name is found with 1 load, as its symbol has
  where it is bound; what it hid is on a list and comes back behind the scope
- A block that isn't complete grows at the low end of the output. When it is, it goes in front of those at the high end, so each record moves once
- An expression or a form that starts with more than 64 names goes to a new block with only the environment and the continuation, as an op may cost
  a word for each name

2 loops and not 1: a lambda of a `#letrec` or at the top may use names that come later in the text.

## Limits

A text beyond one is refused, with reason 28. Those of `docs/spec/yair`, Y14, count as follows:

| Limit | |
|---|---|
| 400 | Arguments of a call. If operand `N` is no name, `#quote` or `#lambda`, those before it and the procedure are 397 at most |
| 250,000 | Blocks, with the runtime's |
| 2,000,000 | Records and words of their lists, with the words of the runtime's records |
| 2^27 - 1 | Octets of the text |
| 400 | Environments between a name and its use |
| 30 bits | An integer (reason 23) |

**Why 400 environments.** The op for a variable has a word for each environment that it goes out, as each is a load when the program runs, and Y14 allows 400
names in a list. Without the limit `N` nested `#let`s and `N` uses of the outermost name would give `N` times `N` words, so neither the output nor
the time would be linear in the text; with it a use costs at most 400 words. A lambda, a `#let`, a `#letrec`, and at the top each value and each run of
lambdas side by side make 1 environment. So a file is refused that changes between values and lambdas at its top more than about 400 times and
uses the first names at its end. The most seen is 17, in the compiler that compiles itself.

## Refusals

17 octets on stderr: 16 hexadecimal digits and a newline. The last 2 digits are the reason, those before it how many octets of the text are before
the place.

| Reason | |
|---|---|
| 20 | The head or the blocks of the runtime aren't there |
| 21, 22 | An octet that can't stand there; a word behind `#` that is none, or `+i` and the like |
| 23 | A large integer, or in `#u8(` anything but 0 to 255 |
| 24 | A `(`, `)`, `.` or `'` without what belongs to it, or the end inside of a datum |
| 25 | A form without its shape, or no expression |
| 26, 27 | A name that can't be bound there, or that isn't bound |
| 28 | Beyond a limit |
| 29 | A part of the arena is full, which `parts.scm` rules out |

`both` gives 1 to 0b too, the reasons of the baseline.

## The arena

When the input is there, all memory is asked for at once, as much as `parts.scm` counts from the rows: 640 octets for each one of the text, and 6,196 more
or 128 MiB for the records, whichever is less, with about 125,000 octets and the runtime on top. Only what is used is touched. `parts.scm` refuses if a row
pushes, writes or makes more than the count knows; write `parts.myair` again when it does.

## Files

- `arena.myair`: input, nodes, symbols, items, reasons, limits, sizes of the parts
- `text.myair`, `forms.myair`: the 2 loops; `records.myair`: what the second one writes
- `main.myair`: from the input to the first loop, and refusals; `write.myair`: the end of `reader`; `compile.myair`: that of `both`. Stdin is read by
  `backend/baseline/start.myair`
- `parts.scm`: the words that the reader knows, and the shares; it writes `parts.myair`
- `runtime.scm`: what goes in front of a text
- `proof/`: the first loop against `lr_step`, without its blocks. A block needs `turns.mm0` and `octets.mm0` (the arena and the text, from an octet to the
  next one), `whole.mm0` (the end) and `ledger.scm` (what is used). The steps of the machine alone, `lrnAt…` of `table.scm`, and the generated `lrn_paid` steps
  of `ledger.scm` have statements with local definitions: import them from the `.scm`. So do the start, `lrn_begun` and `lrn_left` of `begins.scm`: the own words
  get the numbers from 0 to 57; that the runtime's names are among them is `lrc_begunKnows` there. `loops.mm0` is the induction for the `'` that a datum
  completes. The constants of the second loop, also without blocks: `names.mm0` (the numbers of symbols), `smalls.mm0`, `texts.mm0` and `listed.mm0` (the
  words and octets in a record), `moved.mm0` and `slots.mm0` (records and constants, also where they are moved to), `grows.mm0` (1 constant more),
  `firsts.mm0` (the 10 of the runtime), `data.mm0` (the loop over a quoted datum, by what each turn does). Runs of blocks: `arena.mm0` (where the parts of the
  arena start; `by-parts` of `arena.scm` has the proofs about regions), `smallway.scm` with `lrw_small` (`constant` for a record without words) and `puts.mm0` (that
  its 8 words are the record). A quoted datum in memory: `holds.mm0` (the state of the arena: `lrc_ready`, `lrc_consts`, `lrc_count`, `lrc_waits`), `kept.scm`,
  `frees.scm` and `quoted.scm` (what stays when it changes), `constant.scm` and `octetsof.scm` (the calls of `constant` and `octets-slot`), `stack.mm0` (the items
  that wait), `plainrows.scm`, `stringrow.scm`, `octetsrow.scm` and `itemrows.scm` (1 turn for each row), `worlds.scm` (the places from which all goes well, the set
  of `data.mm0`), and `datum.mm0` with `lrc_datum`: the whole datum of a node. `lifts.scm`, `climbs.scm` and `orders.scm` write lemmas.
  `copydown.scm` has `lrw_rowLoop`, `lrw_constsLoop` and `lrw_runtimeLoop` (`goes-in-front`, whose words go as `copies.mm0` says). The blocks of the first loop: `loopstate.mm0` has its state in the arena, `lrt_loop`, and `rowstate.mm0`

  that before a row, `lrt_rowAt`; `lrw_addRuns` of `addruns.scm` and `lrw_walkRuns` of `walks.scm` are `add` and `walk` as a whole, `lrw_marks…Runs` of
  `marksruns.scm` and `lrw_dot…Runs` of `dotruns.scm` are `closes-marks` and `without-dot`. The rows: `rowtokens.scm` has those that only change the token, and
  `rowwalks.scm` those that spell a word; `rowrests.scm`, `rowlinks.scm`, `rowopens.scm`, `rowcloses.scm` and `rowdots.scm` have those of `row-nothing` that
  change the tree. `octetfacts.mm0` and `rowtakes.scm` are what `next-octet` finds and leaves, `lrw_octetRuns` of `octetruns.scm` is 1 octet, and
  `lrw_textRuns` of `textruns.scm` the loop, both from hypotheses: that each of the 9 rows, `lrwRowRuns`, goes on with the loop or jumps to `unreadable`. The
  rows are not yet proved in that form. With them the loop ends for each text, at `text-ends` or `unreadable`; that the reader refuses all that `push/read`
  refuses is not claimed: `tests/check.sh` tests it. The bound of the steps is quadratic in the length of the text. That the first loop is linear is only measured, and argued:
  `closes-marks` and `without-dot` take 1 turn for each mark and each node of a list, and each list is completed once
- `tests/check.sh [YA-ELAB [COUNT [SEED]]]`: all tests; with `SHAPES=1` how much of the arena the worst texts use. Each compiled program runs with
  1 GiB of memory (`elab/limited.sh`), as those that are tested have no collector. So it needs `systemd-run --user` and refuses to run without it
