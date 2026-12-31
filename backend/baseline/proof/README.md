# Towards a proof of the baseline compiler

- `records.{mm0,scm}`: which octets are the records of which program, for the input in rank 0
- `code.{mm0,scm}`: the compiler itself as a program of `model/yair/raw`, all macros expanded. **Written by `../tests/code.sh YA-ELAB --write`**; without `--write` that says
  whether they still are what the source gives, as `../tests/check.sh` does too
- `terms.scm`: how a block becomes a term, for both `code.scm` and the tool
- `walk.scm`: makes a theorem of what a block does from its entry in `compiler-blocks`; its head says how to call it and how to read the theorems. It puts together `words`, `steps`,
  `shifts` and `lists` (1 theorem for each op, a deduction under what is known on the path), and `number-proofs.scm` with `digits` for the constants
- `walk-*.{mm0,scm}`: these theorems, by groups of blocks. **Each `.mm0` is written by `../tests/walks.sh YA-ELAB --write`**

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
