# R3.4b Progress

- 2026-12-08 C: Common R2.3.2b unsigned comparison and 5 closed result contracts; all 5 pinned consumers replay unchanged apart from generated snapshots and hashes
- 2026-12-08 C: `budget.mm0` exports exact unsigned budget arithmetic and the static capacity definition; normal/stripped certificates kernel-checked. No lowering changes or finite-prefix simulation yet
- 2026-12-08 F1: frontend and R3.4a migrated to the scalar budget cell; `budget.mm1` follows the 2-conjunct `fg_roomCost`; repinned; `bash check.sh` -> OK
- 2026-12-08 N2 (partial): `bkt.mm1` exports B1.B definitions and `bkt_termOf`, the exact `bk_term` statement from one per-node `step` obligation (outer `reachInd` composition, slot-distance induction, block-entry bridge, native entry `mov rax, 0`); repinned with `R3.4a/a64fwdRun`; `bash check.sh` -> OK. Deduction-form ISA steps (move, load, store, nop, padding run, syscall, final run) and the `exit` template `bkt_stepExit` done; the other node templates and the per-node dispatcher open
