# R3.2.1 Progress — Lower And Simulate

Brief: `.local/roadmap/tasks/R3.2.1.md`. Work dir `.local/work/R3.2.1/`

## Frozen interface (2026-11-27)

`lower/defs.mm1` (all definitions; names final) and the headline statements in `lower/main.mm1`:

- Lowering: `lw_T G L X`, `lw_V G L X`, `lw_F G L X`, `lw_N L` (= 5k + 3) are R3.3.1 writer inputs; instruction
  `5 j + q` is given by `lw_ins` (writes: rax=1, rdi=1, rsi=base+offset (F=1), rdx=count, syscall; exit: rax=60,
  rdi=bit, syscall). `lw_image D G L X = wr_image ...`; supported input `lw_ok` = `quote_accepted` and
  `wr_size < 2^31 + 1` in naturals (same bound as `wr_ok`)
- Target run: `lw_step Mi` on configurations `<rip, <bank, remaining trace>>` (a `x_movStep`, or a `x_emitStep` whose
  event heads the trace); `lw_reach`, `lw_trun` (run consuming the trace, then `x_exitStep`)
- Headline: `lw_refines`, `lw_bound`, `lw_inCode`, `lw_live`, `lw_imageElf`, `lw_startExists` (`main.mm1`), `lw_wrOk`
  (`table.mm1`), `lw_okIff`/`lw_helloOk`/`lw_swapOk` (`size.mm1`), `lw_every` (`complete.mm1`: a run for every
  call-position host `lw_hostOk`). Early statement review: `lw_writable` got `sys_fits rdx` (was vacuous over the
  cap), `lw_sizeReject` dropped (subsumed by `lw_okIff`), `lw_every` added

## Staging

`stage.py OUT` builds one tree: R2.3.2-hello's closure rule (R1.1.1's yair copy redirected to R2.3.2/yair, sum adapter
in R1.1.1/model) plus R2.1.1, R3.3.1, R2.5.1 (from the read-only snapshot `snap/R2.5.1`, taken after R2.5.1b landed).
Pins: `stage.sha256` (`--snap --pin` to refresh). The target side compiles unchanged on the patched R1.1.1 (checked)

Dev: `./mc.sh <module>` compiles `lower/<module>.mm1` with `-W` in a private copy of `build/stage`

## Host responses

The source run is `quote_run quote_anyHost`: the trace is a parameter and `yAnyT` admits every event, so each call
may carry its own response. The refinement builds the source run from the target trace, so no call-indexed host is
needed (R2.5.1 section 5 item 1 does not block this task)

## Module status

Chain `defs -> arith -> list -> table`, `defs -> step`, `table + step -> inv -> main`, `table -> size`; root `r321.mm1`. Stubs are `axiom`s with the
final statement

| Module | Content | Status |
|---|---|---|
| `defs.mm1` | definitions | done |
| `arith.mm1` | `lw_idx` arithmetic | proved |
| `list.mm1` | statement lists of accepted blocks | proved |
| `table.mm1` | instruction table, `lw_wrOk` | proved |
| `step.mm1` | generic target steps on any `wr_ok` image | proved |
| `inv.mm1` | invariant start/step/exit/live | proved |
| `main.mm1` | headline | proved |
| `complete.mm1` | `lw_every` | proved |
| `size.mm1` | size in source terms (`lw_okIff`), `lw_helloOk`, `lw_swapOk` | proved |

All modules proved; `bash check.sh` ends `OK` (log `build/check.log`). Report `../../roadmap/reports/R3.2.1.md`. `wip/` holds agent scratch copies only
