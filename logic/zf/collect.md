# Collecting facts in a proof term

Import `(logic zf collect)` alongside `(core file)` and `(only (core tactic) refine)`.
Import the logic unit as usual, e.g. `(import-unit F logic:F)` with
`(prefix (only (logic zf logic) F) logic:)`. No additional proof unit is needed.

```scheme
(theorem F rearrange ((a b c wff)) #"a /\ (b /\ c) -> (c /\ a) /\ b"
  (refine collect))
(theorem F applyFact ((a b c wff) (h #"b -> c")) #"a /\ b -> c"
  `(Lsyl h ,collect))
```

Use `(refine collect)` for the whole proof. Inside a quasiquoted term use
`,collect`, not the symbol `collect`. The second example supplies `h` first,
so the requested implication is already `a /\ b -> b` when collect runs.

Collect indexes G in `G -> T` breadth first. An exact subtree match wins:
shallowest first, then left before right at the same depth. If absent it
tries to assemble T with `iand`, left first, stopping at whole matches. Facts
can be repeated. It follows transparent conjunction wrappers without bound
arguments or dummies, not implications, quantifiers or arbitrary conversions.
The input limit is 4096 symbol occurrences. Collect visits at most 256 nodes
on each side, counting roots and repeated occurrences even when shared. At
each node it tries at most eight head unfoldings, each requiring the product
of application and definition-body symbol counts to be at most 4096. A
wrapper stopped by these limits remains a fact. A partial G index can still
prove T. On a miss with a truncated index or blocked target, `conjunction
search limit reached` means to split the proof or project manually.

For a nested example see `backend/baseline/tests/collect.scm:15`. The final
area fixes `B`, `K` and the memory `blm_put (blm_put N Q V) R W`. It says
nothing about the agreement set `S` or original memory `M`. With `hB` and
`hK` supplied to `blm_sameArea`, the proof pins `S M` on the second store
with `(! blm_samePut S M)`. Its conclusion matches the required agreement,
so the intermediate memory `blm_put N Q V`, address `R` and value `W` follow.
The first store now has a fully specified agreement goal, so plain
`blm_samePut` infers `S M N Q V`. The three `,collect` calls retrieve the
initial agreement and first permission together, the second permission,
then the original area.
If `blm_sub S R` replaces `blm_sub S Q` in either theorem, the first
store lacks its permission and reports `collect: not found in G: blm_sub S Q`.

T must be known now. Unresolved parts of G can be ignored, not guessed.
For `Lmpd` the first premise may still have an unknown consequent. Give
explicit arguments or change proof order so a known premise fixes the target first.
Here `La1i` lifts `h` into the context `a /\ b`:

```scheme
(theorem F collectExplicit ((a b c wff) (h #"b -> c")) #"a /\ b -> c"
  `(! Lmpd (wa a b) b c ,collect (La1i h)))
```

If a fact is missing,
prove it separately or use a manual projection such as `anr` instead. For
bound contexts the enclosing theorem must introduce the binder, e.g.
``(with-dummies () `(!! alimi x ,collect))`` for `A. x (a /\ b) -> A. x b`.
Rename hypotheses shadowing emitted names (`Lid`, `anl`, `anr`, `anwl`,
`anwr`, `iand`). All results go through ordinary proof elaboration.

## Disjunctions

Use `(refine collect-or)` or `,collect-or` inside quasiquote, e.g.

```scheme
(theorem F swap ((a b wff)) #"a \/ b -> b \/ a" (refine collect-or))
```

This keeps the ordinary search, including transparent wrappers. Only on
an ordinary miss with both G and T known does it try the same fallback
as `(by gather or)`. The fallback sees explicit `wa` and `or` only, with
no unfolding. Collect still uses only G. Plain collect suggests the option
only if this search finds a complete local proof plan; it never tries
elaboration for the suggestion.

Keep whole facts and index conjunctions breadth first. Try to assemble
all of T before splitting G: prefer exact facts, then build conjunctions
or try disjunction choices left first. On failure, split the first pending
disjunction and retry all of T in each branch. Both retain the original
facts; each adds only its own alternative. Thus `a \/ b -> a` still fails.
The proof uses `orld` or `orrd` for choices and `Lmpd` with `eorda` for
cases, weakening inherited proofs with `anwl`.

The fallback counts 512 visits across indexing and target attempts,
including failed choices and both branches, with at most 32 splits and
8 nested splits. It checks availability and shadowing of the emitted
construction theorems and allows 4096 proof symbol occurrences. A cut or
blocked plan gives no hint; the explicit option reports the obstruction.
