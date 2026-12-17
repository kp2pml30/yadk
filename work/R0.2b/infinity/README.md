# Unconditional Omega Existence

`diagonal.mm0` exports `omegaExists {O: set}: $ E. O zOmega O $` with no hypotheses. `zOmega O` means `∀n (n∈O ↔ ∀D (zInd D → n∈D))`

| Module | Checked step |
| --- | --- |
| `bound` | A partial functional decoding relation on a set covering all `finiteNat` indices yields an inductive set: inverse Replacement, then Separation to retain exactly `finiteNat`. Apply `omegaFromInductive` |
| `peel` | Let `F(u)={a∈X : a∩X⊆u}`. Separation and extensionality make this a total function; it is monotone. If `X∖u` is nonempty, regularity gives a minimal member in `F(u)∖u`. Seriality gives a member of `X∖F(u)` |
| `stages` | Relational finite fold from the empty set along `F` reaches some stage for every finite index. Every stage is a subset of `X`; `ax_pow` supplies a single set containing them. Hence it suffices that a stage decodes to at most one index |
| `separation` | Define `S(u,v)` by `F(u)⊆v`. It holds from the empty set to every successor stage and is preserved by synchronous iteration. Every stage leaves an unused member of `X`, so no stage is related to itself by `S` |
| `diagonal` | `library/compare` gives equal indices or `S` in one of the two directions. On equal stages, both alternatives contradict the preceding invariant. `ax_inf` at the empty set supplies the inhabited serial `X`; no choice of an infinite chain is required |

## Gate

The source is the committed `.scm` of each module. `ya-elab/corpus/check.sh --test R3.1.1` proves every declaration of their `.mm0`, `omegaExists` included, on the 23 axioms of `../basis/set.mm0`

## Roadmap Impact

Unconditional existence of the set of natural numbers is no longer a missing assumption on the fixed 23-axiom basis
