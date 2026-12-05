# R0.2c Progress

Run from the repository root with `export RUST_MIN_STACK=67108864`. Report: `.local/roadmap/reports/R0.2c.md` (its Reproduce section is the full replay list)

## Checked by mm0-c (sorry-free; only "Unused hypothesis" warnings tolerated)

- `interpretation.{mm0,mm1}` — 26/26 peano.mm0 axioms as `I<name>`; `check26.py` also token-compares the joined primitive/axiom list with R0.2b `basis/set.mm0`. Negative: `interpretation.wrong.mm0` (Iadd0 RHS) exits 255
  - `python3 -B .local/work/R0.2c/check26.py > .local/work/R0.2c/check26.log 2>&1`
  - fix applied: `named` tactic for unassigned dummy metavariables; `-W` dropped (uniform guards)
- `signature/all` — all 104 peano.mm0 defs translated (plus mm1-only defs, 158 total)
- `transport/ring`, `transport/wordops` — `transport/audit-final.log` (accepted 182,323 / 189,132 B, basis identical)
- `transport/blowup.tsv` — tree 1.89×, DAG 1.48× over 38 lemmas
- `transport/closure.log` — `%` endpoint closure: 305 theorems, 11 transported
- `word/guard-*` and `word/slim-*` — `word/guard-final.log`, `word/slim-final.log`; mul 763,894 B/op vs PA 335,733 (2.28×)
  - `bash .local/work/R0.2c/word/test_guard.sh <base|add1|add8|mul1|mul8>`; `SLIM=1` for the small-spec variant
  - fix applied: `guarded.py` lacked `self.lits` init (crashed); regenerated sources are byte-identical to the checked ones

## Superseded

- `word/{base,add1,add8,mul1,mul8}` — successor-iterator attempt; `word/guard-red.log`, `transport/audit.log` — stale failures

## Next (not started)

- General deduction-context translator (design in report, "What Does Not Map Directly"); first target: the 305-theorem closure of `muladdmod1lt`/`modeq1`, then prove `paMod (pMul a b) M = r` for the word batch
