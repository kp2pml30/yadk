# R3.4b Progress

- 2026-12-08 C: Common R2.3.2b unsigned comparison and 5 closed result contracts; all 5 pinned consumers replay unchanged apart from generated snapshots and hashes
- 2026-12-08 C: `budget.mm0` exports exact unsigned budget arithmetic and the static capacity definition; normal/stripped certificates kernel-checked. No lowering changes or finite-prefix simulation yet
- 2026-12-08 F1: frontend and R3.4a migrated to the scalar budget cell; `budget.mm1` follows the 2-conjunct `fg_roomCost`; repinned; `bash check.sh` -> OK
