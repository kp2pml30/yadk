# R2.3.4 Progress

Brief: `.local/roadmap/tasks/R2.3.4.md` (+ `M-hello-common.md` rules 1-8). Started as a copy of `../R2.3.3` sources
(`yair lib stage controls`, scripts); baseline `check.sh` printed `OK` before any change (`logs/baseline.log`).
`logs/R2.3.3.flat.mm0` is the R2.3.3 joined spec (for `iface.diff` and the no-weakening audit). Never edit `../R2.3.3`.
Compile with `taskset -c 0` (mm0-rs import race), fail on any panic.
Source: the committed `.scm` files, transpiled once from the `.mm1` at `2e9842bb916d` (the `.mm1` are deleted); the
files R2.3.3 has up to import paths, with the same imports, are its, `lib/` and the other `stage/` files those of the
base and R1.1.1 (`canon.txt`). Gate: `ya-elab/corpus/check.sh --test R2.3.4`, with the spec controls of the old `controls.py`
in `ya-elab/corpus/R2.3.4.controls`.

## Design (frozen interface)

Value model: an `any` value is the pair `ir_pair T y` of the static type `T` given to `to-any` and the payload `y`.
`is` and `cast` read only `T`, so types are compared structurally (set equality of type terms), values never.
Appended to `yair/irDefs.mm1` (existing text unchanged except trailing `\/` on the old last disjuncts):

- `ir_n14`, `ir_n15` (tags)
- `def ir_tAny: class = $ ir_pair ir_n4 cz $;` (new type head 4)
- `def ir_opq (T: class) (.s .w .e: set): wff = $ E. s T = ir_tCode s \/ E. w T = ir_tMem w \/ E. w E. e T = ir_tTable w e $;`
  the opaque types of the core; `any` itself and words are not in it (dialect types would be appended here)
- ops, `T` the type operand: `ir_fToAny T = ir_pair ir_n13 T`, `ir_fIs T = ir_pair ir_n14 T`, `ir_fCast T = ir_pair ir_n15 T`
- `def ir_anyVal (P: class) (x .e .w .s .b: set): wff =
  $ E. e E. w (x = ir_pair e w /\ ir_opq e /\ A. s (e = ir_tCode s -> E. b ir_block w s b e. P)) $;`
  (`ir_val` takes a set type, so `ir_val V P ir_tAny x` is not a term; this names the `any` values)
- `ir_val` new last disjunct: `(t = ir_tAny /\ ir_anyVal P x)`
- `ir_opTy` new disjuncts:
  - `E. l (f = ir_fToAny l /\ q = ir_l1 l /\ r = ir_tAny /\ (ir_opq l \/ l = ir_tAny))` (R2.3.4b: `any` accepted)
  - `E. l (f = ir_fIs l /\ q = ir_l1 ir_tAny /\ r = ir_tWord ir_w1 /\ ir_opq l)`
  - `E. l (f = ir_fCast l /\ q = ir_l1 ir_tAny /\ r = l /\ ir_opq l)`
- `ir_opG` (to-any, is total; cast guard = the obligation):
  - `E. l E. a E. w (f = ir_fToAny l /\ q = ir_l2 a w)`
  - `E. l E. a E. w (f = ir_fIs l /\ q = ir_l2 a w)`
  - `E. l E. a E. w (f = ir_fCast l /\ q = ir_l2 a w /\ E. b a = ir_pair l b)`
- `ir_opR`:
  - `E. l E. a E. w (f = ir_fToAny l /\ q = ir_l2 a w /\ ir_wrap l a x)` with
    `def ir_wrap (T: class) (a x: set): wff = $ T = ir_tAny /\ x = a \/ ~ T = ir_tAny /\ x = ir_pair T a $;`
    (R2.3.4b: `to-any` of an `any` is the identity)
  - `E. l E. a E. w (f = ir_fIs l /\ q = ir_l2 a w /\ (E. b a = ir_pair l b /\ wNum V c1 c1 x \/ ~ E. b a = ir_pair l b /\ wNum V c1 cz x))`
  - `E. l E. a E. w (f = ir_fCast l /\ q = ir_l2 a w /\ a = ir_pair l x)`
- Tables of `any`: `ir_tTable W ir_tAny` needs no change (element types were never restricted); `ir_eSet ir_tAny`
  checks `ir_val .. ir_tAny` of the stored value like any element type

Public lemmas:
- `irCat` (done, compiled): `ir_valAny` (`t = ir_tAny -> (ir_val V P t x <-> ir_anyVal P x)`), `ir_tyToAny`, `ir_tyIs`,
  `ir_tyCast`, `ir_semToAny`, `ir_semIs`, `ir_semCast`, `ir_gateToAny`, `ir_gateIs`
- `irAny` (frontend lemmas, sub-agent A): `ir_gateCast`, `ir_valAnyPair`, `ir_isOne`, `ir_isWord`, `ir_isTotal`,
  `ir_isCast`, `ir_castToAny`, `ir_isToAny`, `ir_castTyped`, `ir_toAnyTyped`; `wordAny`: `word_` instances without laws
- example: `anyProg` (done, definitions), `anyValid` (`any_valid`, sub-agent A), `anyDen`/`anyEval` (sub-agent B)

Example `yair/anyProg.mm1` (frozen): blocks `f1` at `a1` (sig `any_sig1 = (bv 1)`), `f2` at `a2` (sig
`any_sig2 = (bv 1) (bv 1)`), both `exit` their first argument; `main` at `a0` (sig `(bv 64)`, index `i`): table handle
`th` of `any`, store `to-any (addr f1)` at 0 and `to-any (addr f2)` at 1, `x = get th i`, `c = is (code any_sig1) x`,
`br c [k = cast (code any_sig1) x; jump-indirect k (c)] [exit c]` (trap = exit with the 0 of `is`).
`a1 = a2` is allowed: then only the type in the `any` tells them apart.
Evaluation in `word_V` (B): `a0` distinct from `a1`, `a2` (a 1-bit word is also a 64-bit word in R1.1.1, so a shared
code value would merge entries); entries whose world has cells 0, 1 of `th` present with `any` values: `i = 0` jumps
exactly to `a1` with argument the bit 1; `i = 1` exits exactly with 0.

## Status

- [x] irDefs catalog extension
- [x] irCat (tyTab/vTab/gTab/rTab rows, sizes 16/7/14, `ir_valMem`/`ir_valTable` positions), irTsem `ir_tsOpTyC`,
  irWalk `ir_valCong`, irTyping `irt_codeVal` (+ `irt_codeNeAny`, `irt_noAny`) adapted; old build green
  (`logs/step1.log`, check.sh OK with the 25 R2.3.3 controls); check.sh now uses `taskset -c 0`, `timeout`, panic check
- [x] irCat per-op lemmas
- [x] controls.py: 10 new controls for the catalog / irCat lemmas, all rejected (`logs/step2.log`, 35 total, OK)
- [x] irAny + wordAny + anyValid (sub-agent A, done): all frozen statements proved unchanged; imported in
  verified.mm1; 7 more controls; `logs/step3.log` OK with 42 rejected
- [x] anyDen + anyEval (sub-agent B, done): `any_runEnt` (any `V`, `sumLaws`, `ir_valid` hyp), `word_anyOk`,
  `word_anyTrap`, `word_anyNonvac`; I removed unused binders (strict `-W` rejects "Unused variable")
- [x] imported in verified.mm1; 47 controls rejected; `logs/step4.log` OK; `iface.diff` (OLD vs NEW joined spec,
  2008 -> 2225 lines, 4 old lines changed: trailing `\/`)
- [x] report `.local/roadmap/reports/R2.3.4.md` written, `replay.log` OK
- [x] independent review: no weakening, 23-axiom basis exact (in report)

**Complete.**

- 2026-12-07 (R2.3.4b): `to-any` of an `any` is the identity (ADR11.5, Y6.10). `ir_opTy` accepts
  `ir_opq l \/ l = ir_tAny`, `ir_opR` gives `ir_wrap l a x`. New `ir_opqNeAny`, `ir_wrapAny/Ne/Opq`, `ir_semToAnyOpq`,
  `ir_semToAnyAny`, `ir_toAnyAny`; `ir_castToAny`, `ir_isToAny`, `word_isToAny` gain `ir_opq`; `ir_toAnyTyped` covers
  `any`. 56 controls (9 new); check.sh OK (`replay.log`); `iface.diff` regenerated against `../R2.3.3/build/verified.flat.mm0`
  (`logs/` is gone), 2008 -> 2240 lines, still 4 old lines changed
