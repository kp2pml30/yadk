# Objects to the bottom subset

`lower.scm` takes a program of YAIR with objects (`model/yair/object`) to one of its bottom subset (`model/yair/bottom`), in 1 pass.
The head comment of the file has the layout of an object and of the names.

## What it refuses

`ol-program` gives `'None` for a program that:

| Program | Why |
|---|---|
| has `oKind`, `oSlots` or `oOctets` | The octets of an object do not hold its kind and counts. Each object has 1 word for them, reserved and left 0 |
| has a `bWord` or `bCode` | They are of `code_ptr`, and a `code` value has no word in the source |
| has an op without a value in an `oLet`, or one with a value in an `oDo` | The source has no step there |
| reads or writes other than 1 or 8 octets at once, in an object or in raw memory | The source has no step there, and the backend takes no other size |
| sets the name 0 | The code of the ops keeps an address there |
| has a `ref_new` that uses a name from 4093 on | That name would become 4095 or more, and `ref_new` keeps an octet count in 4095 |
| has no block 0, or one with parameters | It has no run, or none from the start |
| has 2^64 - 1 blocks or more | A `code` value is a word, and there is 1 block more in the output |

To take `oKind`, `oSlots` and `oOctets`, `ref_new` will have to write the reserved word.

It checks no types. It takes a program that uses a name which is not set or has another type than the op asks for, such as an
`oToAny` of a word, an `oSet` of a word or a jump with other arguments than the block has. The source has no step there,
so the output may do anything from there on. To refuse those takes a type check, a pass of its own: in the YAIR compiler it is
`frontend/yair/text/check.scm`.

## What the proof does not say

`obl_lower` (`proof/correct.mm0`): if `ol_program` gives a program for a well-formed one, that is well-formed too, and each history of
it is one of the source, where a source without a step may do anything. Well-formed is that the SX data has the shape of a list of
blocks (`sx_isList sxt_OBlock`), not that it is typed. That leaves open:

- **The backend.** That it takes the output is not said. It has limits of its own, such as names below 4096
- **Silence.** `refines` (`model/trace.mm0`) compares histories only. An output that runs on forever in silence is allowed. If every
  run of the source comes to its end, that is excluded by `obl_halts` (`proof/halts.mm0`)
- **Refusals.** It is about the programs that the pass takes. A pass that refuses all of them satisfies it
- **Allocation.** `ref_new` may always take its second target, but for an object of 0 slots and 0 octets. So a pass whose `ref_new`
  never finds room satisfies it too. That one succeeds while the arena has room is a theorem of its own, not stated yet

## Limits of `ref_new`

- It takes its second target from 2^32 slots or 2^32 octets on, however much room there is
- The arena only grows. `ol-program` gives it 2^40 octets, `ol-program-in` any number of them: `obl_lowerIn` and `obl_haltsIn` hold
  from 2^12 + 1 to 2^48 - 1. A smaller one breaks the test for an `mmap` that failed.
  If `mmap` refuses it, every `ref_new` of something takes its second target
- The arena is mapped with `MAP_NORESERVE`. When physical memory runs out, Linux may kill the process instead, which the model of
  the machine does not have
