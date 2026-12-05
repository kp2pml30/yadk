# Unconditional Omega Existence

`diagonal.mm0` exports `omegaExists {O: set}: $ E. O zOmega O $` with no hypotheses. `zOmega O` means `∀n (n∈O ↔ ∀D (zInd D → n∈D))`

| Module | Checked step |
| --- | --- |
| `bound` | A partial functional decoding relation on a set covering all `finiteNat` indices yields an inductive set: inverse Replacement, then Separation to retain exactly `finiteNat`. Apply `omegaFromInductive` |
| `peel` | Let `F(u)={a∈X : a∩X⊆u}`. Separation and extensionality make this a total function; it is monotone. If `X∖u` is nonempty, regularity gives a minimal member in `F(u)∖u`. Seriality gives a member of `X∖F(u)` |
| `stages` | Relational finite fold from the empty set along `F` reaches some stage for every finite index. Every stage is a subset of `X`; `ax_pow` supplies a single set containing them. Hence it suffices that a stage decodes to at most one index |
| `separation` | Define `S(u,v)` by `F(u)⊆v`. It holds from the empty set to every successor stage and is preserved by synchronous iteration. Every stage leaves an unused member of `X`, so no stage is related to itself by `S` |
| `diagonal` | `library/compare` gives equal indices or `S` in one of the two directions. On equal stages, both alternatives contradict the preceding invariant. `ax_inf` at the empty set supplies the inhabited serial `X`; no choice of an infinite chain is required |

## Reproduce

From the repository root, using the existing executables:

```sh
d=.local/work/R0.2b/infinity
t=.local/tools/bin
"$t/mm0-rs" compile -W -s "$d/diagonal.mm1" "$d/diagonal.mmb"
"$t/mm0-rs" join "$d/diagonal.mm0" "$d/diagonal.flat.mm0"
"$t/mm0-c" "$d/diagonal.mmb" < "$d/diagonal.flat.mm0"
```

Both checks returned 0; the independent C checker produces no output on success. The stripped MMB is 133129 bytes, SHA-256 `8d2f748a664075eca10c98ccdca295fdc6c7e817894ce7bd4cf8f4b556d5631b`. The flattened spec's 23 axiom declarations match `../basis/set.mm0` in order and content after whitespace normalization. The negative control changes only the exported conclusion to `~ E. O zOmega O`; `mm0-c` rejects it at `omegaExists` with exit 255 (`wrong.log`)

## Roadmap Impact

Unconditional existence of the set of natural numbers is no longer a missing assumption on the fixed 23-axiom basis
