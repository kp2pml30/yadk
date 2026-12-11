# R2.5.1 Progress — Source As Data

**Done incl. R2.5.1b** (`quote/link.mm1`: `quote_*IsLets`, `quote_*IsBlock`, `quote_*Every`, `quote_badType/Bv32Rejected`). Open: generic every-response progress, finite bindings (report section 5). Source: the committed `quote/*.scm`, transpiled once from the `.mm1` at `484fc8db0e75`; `stage/` and `source/` were copies of R2.3.2-hello's and collapsed into its units; their `.mm0` stay for the verdict. Gate: `ya-elab/corpus/check.sh --test R2.5.1`. Report: `../../roadmap/reports/R2.5.1.md`

Interface:
- `quote/ast.mm0`: AST constructors, `quote_accepted` (validator), `quote_run` (denotation), `quote_host`,
  `quote_world`, `quote_anyHost`
- `quote/progress.mm0`: `quote_progress`, `quote_listRuns`, `quote_anyHostOk`, `quote_safe`, `quote_worldExists`
- `quote/denote.mm0`: `quote_srcWrite` (one step = R2.3.2-hello `src_write`)
- `quote/fixtures.mm0`: hello and two-writes quotes, `*Accepted`, `*Run` (nested `src_write`), 3 `*Rejected`

Inputs: R2.3.2-hello's `source/` and `stage/`, as copies.

Gotcha: mm0-rs DV check is conservative: a variable eliminated with `eex`/`opsUse` must not occur even bound in the
context or goal. Use prenex defs, `quote_useN`, folded defs in goals, and bi-chains (`exeqd` + `quote_onePtD`)

Helper: `./mc.sh <module>` compiles `quote/<module>.mm1` strictly into the scratchpad
