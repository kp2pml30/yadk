# Common rules for R2.3.2b proof agents

Work dir: `/home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b` (below: `W`). Design: `W/PROGRESS.md`.
All definitions of the deep core are in `W/yair/irDefs.mm1`; read it first.

## Writing

- Write only: the module files you own (named in your task), and scratch files under `W/wip/<your-name>/`
- Never write outside `W` except the session scratchpad
  `/tmp/claude-1000/-home-kp2pml30-work-personal-ya-yadk/32f31836-6daa-4d40-a1eb-6643e784244c/scratchpad`.
  Never bare `/tmp`, `$HOME`, `.claude/`; no sudo; no git commands that change state. If something needs
  approval, skip it and say so
- Other agents edit other modules in `W/yair/` at the same time. Keep **your** module compiling at all times:
  develop in `W/wip/<your-name>/` (copy the module there, fix the relative imports to `../../yair/...`) and copy
  back into `W/yair/` only versions that compile
- Use the Edit tool for edits, not python string replacement scripts

## Frozen statements

- Stubs have the form `theorem name ...: $ stmt $ = '?;` (`?` is a sorry). Replace `'?` by a proof
- Never change a stubbed statement (name, binders, hypotheses, conclusion, `pub`). Add helper theorems
  freely (above their use, not `pub`), named with your module's prefix
- You may use any statement of any imported module, including stubs that other agents are proving now
- If a stubbed statement looks false or unprovable as stated, stop working on it and report it with the reason
  or counterexample; do not weaken it

## Building

From `W`: `../../tools/bin/mm0-rs compile -W yair/X.mm1 build/X.mmb 2>&1 | sed 's/\x1b\[[0-9;]*m//g'`.
`error: |- ...` lines are the goals of remaining `?` proofs, `warning: theorem T contains sorry` counts them.
Real errors are other `error:` lines. Tee long logs into `W/wip/<your-name>/`. `W/ck.sh yair/X.mm1` shows only
errors. Done means: your module compiles with `-W` and none of **your** theorems contains sorry (sorries
inherited from imported stubs are fine and expected)

## Proof style

MM1 in the style of the existing files: proof terms with the combinators of `W/lib/library/logic.mm1`
(`Lsyl`, `Lmpd`, `sylc`, `exp`, `imp`, `iand`, `anl`, `anr`, `eor`, `bitrd`, `mpbid`, ...), `W/lib/library/sets.mm1`
(`get`, `put`), `W/yair/base.mm1` and `W/yair/core.mm1` (congruences, `clabE`, `reachInd`, `reachCons`, ...),
class equality in `W/lib/machine/core.mm1` and `bridge.mm1` (`mEqId`, `mEqTr`, `mEqTrd`, `mAbsCong`,
`mAbsCond`, `mMember`, `mSetEq`). `(fresh '(...))` names dummy variables; `!! thm x y` fixes bound
variables; `@` is right-nested application; lisp `do { (def (f x) ...) };` blocks may generate proofs.
R2.5.1 proved a similar pair library: `.local/work/R2.5.1/quote/pair.mm1` (read only, uses lemmas staged from
other tasks, so adapt rather than import)

## Report

Final message, at most 15 lines: what is proven, helper lemmas worth knowing, any statement you believe false,
anything left open
