# Relations

Binary relations, their transitive closure, strict orders and finite sets. In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `class` | `empty_class`, `union_class`, `inter_class`, `single_class a`, `adjoin_class C a` (`C` with `a`), `remove_class C a`, `A ⊆ B` and `A ⊂ B` |
| `basic` | `related R a b`: the pair of `logic/algebra/pair` is in `R`. `relation x y P`, the relation of a formula; `relation_on C R`; `inverse`, `compose`, `restrict`; `irreflexive`, `transitive`, `total_on C R`; `domain_class`, `range_class` |
| `closure` | `reaches R a b` (by steps of `R`, also by none), `closure R` (by 1 step or more), `acyclic R` |
| `within` | A chain of relations that are each inside a transitive relation is inside it |
| `order` | `strict_order C R`; `down_closed C R D`, a prefix; `maximal C R a` and `minimal C R a`; `before R a` |
| `finite` | `finite C`, with `finite_induction` and `finite_ind`; parts and unions are finite, and there are last and first members. `parts_class C`, the class of the parts |
| `size` | `has_size C n` |
| `strong` | `finite_strong_induction` over proper parts, and `down_closed_induction` over the prefixes of a relation |
| `linear` | `linear_extension`: a total order around a strict one; `total_greatest` and `total_least`; `down_closed_extension` |

A member of a class is a set, and most theorems take it as a set variable. A relation is a class of pairs, and `relation_on C R` says
that `R` has nothing else: so `R ⊆ T` is about pairs alone, and a relation on a set is a set (`relation_on_is_set`)

`reaches R a b` is the fold of `logic/nat` over the steps of `R`, from `a`. `finite C` is that the empty set reaches the set `C`
by the steps of `adjoins`, each of 1 new member: so `finite_induction` is the induction of the fold, and no natural is in a proof of `finite`, `strong` and `linear`.
`has_size C n` is the same with the number `n` of the steps; that a set has 1 size is not proved

The strong inductions are by what `finite_sub_minimal` states: a class of parts of a finite set, when not empty, has a member
with no proper part in the class. They are over proper parts, not over sizes. `linear_extension` takes a last member `m` of the class, the order of the rest, and puts `m` after all

`tactic.scm` has what the proofs are written with: `(by taut H ..)` for a step that follows by propositional logic, `(by inst H a ..)`
and `(by exi H a ..)` for `∀` and `∃`, also through definitions, and `(by subst)`; `(by congr)` is of `logic/nat/peano/logic/cong`.
An H of `taut` may be `(F A ..)`, what the definition F says. The units of graphs and relations have congruence lemmas of their definitions, by
`congr-lemmas`: these tactics stop at such a term, else a proof through many definitions has more dummies than MM0 takes
