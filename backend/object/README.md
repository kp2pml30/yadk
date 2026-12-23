# Objects to the bottom subset

`lower.scm` takes a program of YAIR with objects (`model/yair/object`) to one of its bottom subset (`model/yair/bottom`), in 1 pass.
The head comment of the file has the layout of an object and of the names.

## What it refuses

`ol-program` gives `'None` for:

| Program | Why |
|---|---|
| has `oKind`, `oSlots` or `oOctets` | The octets of an object do not hold its kind and counts. Each object has 1 word for them, reserved and left 0 |
| sets the name 0 | The code of the ops keeps an address there |
| has a `ref_new` that uses a name from 4093 on | That name would become 4095 or more, and `ref_new` keeps an octet count in 4095 |
| has no block 0, or one with parameters | It has no run, or none from the start |
| has 2^64 - 1 blocks or more | A `code` value is a word, and there is 1 block more in the output |

To take `oKind`, `oSlots` and `oOctets`, `ref_new` will have to write the reserved word.

## What a proof of it does not say

`obl_lower` (`proof/correct.mm0`): if `ol_program` gives a program for a typed one, that is typed too, and each history of it is one
of the source, where a source without a step may do anything. That leaves open:

- **Silence.** `refines` (`model/trace.mm0`) compares histories only. An output that runs on forever in silence is allowed
- **Refusals.** It is about the programs that the pass takes. A pass that refuses all of them satisfies it
- **Allocation.** `ref_new` may always take its second target, but for an object of 0 slots and 0 octets. So a pass whose `ref_new`
  never finds room satisfies it too. That one succeeds while the arena has room is a theorem of its own, not stated yet
- **Memory.** The arena is 2^40 octets and only grows. If `mmap` refuses it, every `ref_new` of something takes its second target
