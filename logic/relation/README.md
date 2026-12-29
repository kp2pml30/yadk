# Relations

Binary relations, their transitive closure, strict orders and finite sets. In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `class` | `empty_class`, `union_class`, `inter_class`, `adjoin_class C a` (1 more member), `remove_class C a`, `A ⊆ B` and `A ⊂ B` |
| `basic` | `related R a b`: the pair of `logic/algebra/pair` is in `R`. `relation x y P`, the relation of a formula; `relation_on C R`; `inverse`, `compose`, `restrict`; `irreflexive`, `transitive`, `total_on C R` |
| `closure` | `reaches R a b` (by steps of `R`, also by none), `closure R` (by 1 step or more), `acyclic R` |
| `order` | `strict_order C R`; `down_closed C R D`, a prefix; `maximal C R a` and `minimal C R a`; `before R a` |
| `finite` | `finite C`, with `finite_induction` and `finite_ind`; parts and unions are finite, and there are last and first members |
| `size` | `has_size C n` |
| `strong` | `finite_strong_induction` over proper parts, and `down_closed_induction` over the prefixes of a relation |
| `linear` | `linear_extension`: a total order around a strict one; `total_greatest` and `total_least`; `down_closed_extension` |

A member of a class is a set, and theorems take it as a set variable. A relation is a class of pairs, and `relation_on C R` says
that `R` has nothing else: so `R ⊆ T` is about pairs alone, and a relation on a set is a set (`relation_on_is_set`)

`reaches R a b` is the fold of `logic/nat` over the steps of `R`, from `a`. `finite C` is that the empty set reaches the set `C`
by the steps of `adjoins`, each of 1 new member: so `finite_induction` is the induction of the fold, and no natural is in a proof.
`has_size C n` is the same with the number `n` of the steps; that a set has 1 size is not proved

`finite_sub_minimal` is behind the strong inductions: a class of parts of a finite set has a member with no proper part in the
class. `linear_extension` takes a last member `m` of the class, the order of the rest, and puts `m` after all

`tactic.scm` has what the proofs are written with: `(by taut H ..)` for a step that follows by propositional logic, `(by inst H a ..)`
and `(by exi H a ..)` for `∀` and `∃`, also through definitions, and `(by subst)`; `(by congr)` is of `logic/nat/peano/logic/cong`
