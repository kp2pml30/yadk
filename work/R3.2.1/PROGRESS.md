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

R2.3.2-hello's world (R1.1.1 on R2.3.2's yair): R2.5.1 is work/'s, and `stage/` holds R2.1.1's slice and R3.3.1's
writer closures with their imports repointed to it and to R2.3.2-hello's stage, files of R3.2.1's own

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

All modules proved. Source: the committed `.scm` files, transpiled once from the `.mm1` at `970aedb02225`. Gate: `ya-elab/corpus/check.sh --test R3.2.1`. Report `../../roadmap/reports/R3.2.1.md`. `wip/` holds agent scratch copies only
