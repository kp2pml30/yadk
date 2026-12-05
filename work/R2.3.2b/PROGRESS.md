# R2.3.2b Progress

Started as a copy of `../R2.3.2` (sources, lib, contract controls). Brief: `.local/roadmap/tasks/R2.3.2b.md`

## Design (frozen interface)

- **Deep program term** (`yair/irDefs.mm1`, all definitions): a program is a class of blocks `ir_block v S B`
  (code value, signature, body). Bodies are class-level trees (`ir_pair`) of `ir_op F A K`, `ir_eff F A K`,
  `ir_br I B C`, `ir_jmp I A`, `ir_exit I`; operands are de Bruijn indices (unary `ir_s` numerals) into an
  environment that starts as the entry and gets each result in front. Argument lists are pushed in order onto
  a list that starts with the world, so a jump builds `x1 .. xn st` from args listed last first
- **Catalog**: fixed instantiated ops (`ir_fConst1/64`, `ir_fEq64`, `ir_fAdd64`, `ir_fSub64`, `ir_fZext8`,
  `ir_fLoad8`, `ir_fGet E`, `ir_fAddr v S`, `ir_fMem h`, `ir_fTable h E`; effects `ir_eStore8`, `ir_eSet E`).
  `ir_opTy` is the static signature, `ir_opG`/`ir_opR` the R2.3.2 guard/transition, `ir_gate` the run-time
  result typing (a result outside its type is UB)
- **Value machine**: `ir_state p b g w q` (phase, code, env, world, arg list); `ir_step`/`ir_term`;
  `ir_out` = reachable ending outcome; `ir_den V P` runs a block on entries `ir_typed` by its signature, from
  `ir_start` (world = last entry cell)
- **Validation** `ir_valid P`: the type machine (`ir_tstate`, `ir_tstep`, `ir_tdone`) started on every block's
  signature never gets stuck. No `V`, no laws, no proofs needed to state it
- **Machine** `ir_machine V P = {t | ir_valid P /\ t ec. ir_den V P}`
- **M1 choice (a)**: `yBad` counts *no outcome* as UB (core change, statements below)

## Modules and owners

| Module | Content | Status |
|---|---|---|
| `irDefs` | all ir definitions | done |
| `irData`, `irWalk` | class pairs, setness, walks, lookups, typed lists, last | done |
| `irSem` | value machine characterizations | done |
| `irTsem` | type machine characterizations | done |
| `irTyping` | `ir_jumpTyped`, `ir_typedJump`, `ir_rejectNoRun` | done |
| core (a) | `core`, `bridge`, `stateCore`, `sum`, `progress` cleanup | done |
| `sumProg` | sum term, ill-typed variants, table programs | done |
| `sumValid`, `irNegative`, `irTables` | validity / rejection proofs | done |
| `sumDen` | `sum_den` (deep = shallow under laws), `sum_dom`, `sum_codeRet` | done |
| `sumLaws`, `sumDefs` | split out of `sum.mm1`, text unchanged | done |

Core (a) target statements: `yBad c := ~ yHas D c \/ E. o (yRun Pc c o /\ yU o) \/ ~ E. o yRun Pc c o`;
`yChecksL` adds `E. o yRun P1 c o`; `yLink`/`state_link` get `b1 b2: yHas Di c -> yRun Pi c o -> yRun Pc c o`
and `a1 a2` restricted to `c ec. Ci`; aim: `sumSafe` without `hne`

## Next

Fill stubs (sub-agents), then: staging of R1.1.1 `word_sumLaws`, `verified.mm1` with `sumVerified` and
`word_sumVerified`, `check.sh`, controls, report

## Status

**Complete.** `check.sh` prints `OK` (`replay.log`). All stubs proven; `sum_den` got a `yHas` guard (unguarded form was false
for non-pair configurations, `den_cex`). Added `sumTransfer`, `irReject`, `verified` (`sumVerified`, `word_sumVerified`,
`word_sumNonvac`). Removed `pack16`, `wide`, old shallow typing modules, Python elaborator. Report:
`.local/roadmap/reports/R2.3.2b.md`
