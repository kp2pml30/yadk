# T5 notes: bk_stepJmp done (integrated, bk/stepCtl.mm1 has no axioms)

Compile: `wip/T5/tools/c.sh bk/stepCtl` (errors only in `wip/T5/tools/err.txt`); overlay `wip/T5/bk` = stepK/stepMem/stepOp/
stepJA/stepCtl, `bk/stepCtl.mm1` is a copy of `wip/T5/bk/stepCtl.mm1`.

DV pitfall, confirmed by test: MM0 counts bound occurrences, so `iald x` / `eex x` / `put x` / `opsUse x` fail when `x` occurs
anywhere (even bound, e.g. in `A. X P` or `E. m0 P`) in the context or goal. Workarounds used:
- eliminate an `E.` hypothesis in a lemma where it is the LAST antecedent: `(Lsyl (!! bkK_al2ex v) (!! iald v (exp body)))`
  (`bkP4_j2`, `bkP4_j4`, `bkP4_jFA`, `bkP4_jFB`, `bkP4_jArgE`, `bkP4_jEnt`);
- hide an `E. i` behind a local def (`bkP4_fA`/`bkP4_fB`) and pass it to such a lemma;
- prove `E. X P` in a lemma without `X` in the context (`bkP4_jxI`), rename binders with `bkP4_jxR`;
- instantiate a statement-level `A. t A. X` with `get` (`bkP4_jBat`), transform it with `alimd`/`alimi` (`bkP4_jstA`/`jstB`).
