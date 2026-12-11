# R2.3 Progress

Foundation: `lib/` is a verbatim copy of R0.2b `basis/`, `library/{logic,sets,omega}`, `pairs/*` (set.mm0 minus ax_ac).

## Checked (mm0-rs compile -W, no sorry, no warning; mm0-c on joined `build/sum.flat.mm0`, 23 axioms)

- `yair/base.mm1`: outcome encodings yU/yJc/yX/yA, tag distinctness, pair congruences
- `yair/core.mm1`: class-level machine, `yBlockRule`, `yCodeOf`, `yLink`
- `yair/bridge.mm1`: `yCheckWff` (per-block formula obligation -> class check), `yRunAgree` (module restriction)
- `yair/word.mm1`: word interface over a class `V` (accessors + laws), numerals
- `yair/ops.mm1`: core ops (decode, yRes op form, const, addr, choose, assume, have, branch, jump, exit, load, store) + wp rules
- `yair/mem.mm1`, `yair/slots.mm1`: memory congruences; span lemmas `rdHead`, `rdStep`, `ld1Exists`
- `yair/int.mm1`: int dialect (add sub eq ltu zext mul and or xor shl lshr ashr divu remu conv)
- `yair/sum.mm1`: `sumCheck`, `retCheck`, `sumSafe` (through `yLink` -> `yBlockRule`), `sumRetCode`, `sumNonvac`
- Statement audit done (subagent); its finding (wLawLtOne lacked `wW n`) fixed. Report: `.local/roadmap/reports/R2.3.md`

## Replay

`bash ya-elab/corpus/check.sh --test R2.3` (prints OK; includes 2 negative controls). Since the switch the source is `yair/*.scm`, transpiled once from the `.mm1` at 4f711e0a82fc; `lib/` keeps only the `.mm0` the verdict imports, its `.mm1` copies collapsed into R0.2b (`canon.txt`)

## Next / open

- Construct a word structure `V` satisfying `sumLaws` (R0.2c ω arithmetic or bit planes) — until then sumSafe is conditional
- Non-vacuity witness (an admitted entry and a real step), progress (no stuck live state)
- wp rule for store needs existence of the updated memory; multi-octet load existence
- Abstract-interface conformance check (compile core against opaque accessors)

## Lessons

- MM0 forbids a quantified variable occurring anywhere (even bound) in the context of `eex`/`iald`, and def dummies
  may not coincide with bound vars inside args. So programs/contracts are classes in the core; formulas enter only
  through `yProg`/`yCtr` and the bridge theorems, where the substitution needed is done on `Good o` (cheap congruence)
- Hide binders of concrete program/contract classes in defs with dummies (`sumPc`, `sumCA`) so they can instantiate class variables
- MM1 quote `'(...)` supports `,` unquote: lisp helpers `pj`/`pjL`/`ealN`/`law` generate projections
