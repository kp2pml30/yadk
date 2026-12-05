# R2.3.2 Progress

**Complete.** Started from a copy of R2.3; the authoritative build entry point is `yair/verified.mm1`, not the inherited `build/sum.mmb`

- Trusted replay: `bash .local/work/R2.3.2/check.sh` from the root; `replay.log` ends in `OK`. Normal and stripped certificates passed, all 5 trusted-checker mutations rejected, actual ill-typed SSA programs rejected. Final digests: `build/verified.sha256`
- Proof map: `stateCore`/`sum` for stateful linking, `progress`/`sumProgress`/`sumLive` for raw and validated progress, `sumJumps`/`sumTyping` for jump closure and source identity, `frame` for aliasing, `storeProgram`, `pack16` and `tableCall` for the executable examples and 2-octet witness
- Measurements and review: `build/metrics.log`, `build/word-audit.log`, `build/state-audit/`, and `build/theorems.txt`. The independent semantic review found no remaining blocker after unique-octet lookup and explicit nonvacuity checks
- Handoff: see `../../roadmap/reports/R2.3.2.md` for choices and nine word-model obligations. `word.mm1` remains unchanged. The result is conditional; no word model or general YAIR checker was built here
