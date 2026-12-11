# R3.3.1 Progress

Brief: `.local/roadmap/tasks/R3.3.1.md`. Writer sources in `writer/`; `writer/writer.mm0` is the public interface

## Frozen interface (2026-11-27)

`writer/writer.mm0` (defs + public theorems), imports R2.1.1 `loader/loader.mm0`, `cpu/decode.mm0` and R1.2.1
`bytes/closure.mm0`. Names are final; consumers may build against it now

- Instruction list: tags `T`, values `V`, relocation flags `F`, length `N`, all read with `x_at` at indexes `k < N`.
  Tag = second opcode octet (`x_movRax`, `x_movRdi`, `x_movRsi`, `x_movRdx`, `x_syscall`). Effective immediate
  `wr_imm T V F N K = V[K] + F[K] * wr_rip T N`, i.e. `F[K] = 1` makes `V[K]` an offset into the data `D`.
  Syscalls must have `V[K] = F[K] = 0`
- `wr_off T K`: code offset of instruction `K` (prefix sum of `wr_insLen`, 2 or 10), `wr_rip T K` its address,
  `wr_rip T N` the data base
- `wr_image T V F N D`: the octets; `wr_size T N D = 120 + wr_off T N + |D|`
- `wr_ok T V F N D`: supported input (valid nonempty list, `x_seq D`, size at most 2^31, every immediate < 2^64)
- Public theorems: `wr_imageSeq`, `wr_imageElf` (R2.1.1 `x_elf`), `wr_decode` (exact `x_decode` at `wr_rip T K`,
  next RIP `wr_rip T (ms K)`), `wr_fetch`, `wr_data` (`x_byte` at `wr_rip T N + I` is `D[I]`), `wr_entryRip`,
  `wr_ripNext`, `wr_offZero`, `wr_offSucc`, `wr_insLenSys`, `wr_insLenMov`, `wr_imageLen`, `wr_noEntry`

## Module status

Chain `divmod -> le -> list -> code -> image -> writer` (`.mm1`). Unproved statements are `axiom` stubs with the
final statement; replacing a stub must not change its statement

| Module | Content | Status |
|---|---|---|
| `divmod.mm1` | `wr_lo`, `wr_hi` | proved |
| `le.mm1` | `wr_le64`, LE round trip, ELF quad grouping | proved |
| `list.mm1` | `wr_ite`, `wr_insLen`, `wr_off` fold | proved |
| `code.mm1` | encoding, code prefix `wr_code`, list validity | proved |
| `image.mm1` | header, image, `x_elf` | proved |
| `writer.mm1` | decode, fetch, data, entry | proved |

## State (end of session)

All modules proved; `hello/` closed evaluation of both fixtures proved. Source: the committed `.scm` files, transpiled once from the `.mm1` at `a968574b0795`; the `.mm1` stay as long as unmigrated tasks import them. Gate: `ya-elab/corpus/check.sh --test R3.3.1`
(log `check.log`, replay `build/replay.7O87gz`). Report: `../../roadmap/reports/R3.3.1.md`. Dev copies `dev[A-E]/`
are scratch only
