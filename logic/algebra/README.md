# Algebra

Algebraic structures over classes, for any operation, and a tactic that uses them. In `NAME.mm0` is what a structure is and what holds in it

| Unit | Content |
|---|---|
| `pair` | Ordered pairs of classes, equal by their parts |
| `operation` | An operation is a class of `<<a, b>, c>`, used as `op F a b`; `operation x y C V` is the one that gives `V` |
| `semigroup`, `monoid`, `group`, `ring` | The structures: any 2 members have exactly 1 result, and it is a member. `ring` has `semiring` too. `commutative C F` is a property of its own |
| `partial` | Partial commutative monoids: `op_defined F a b` says whether there is a result. Each commutative monoid is one |
| `tactic` | `(by algebra)` |

Instances are next to their data: `logic/nat/algebra` has `add_nat` and `mul_nat` with `semiring_nat`, `logic/word/ring` has `add_word M` and `mul_word M`, modulo `M`, with `ring_word`, `logic/rat/algebra` has `add_rat` and `mul_rat` with `semiring_rat`. An operation that exists as a definition, like `pAdd`, needs a class (`add_nat`) and a theorem that joins them, `op add_nat A B = pAdd A B`

## The Tactic

`(by algebra)` proves `G → S = T` where `S` and `T` differ by parentheses, units and, where the operation commutes, the order of operands. It proves `G → S ∈ C` too

- It finds the structure as a fact, `monoid C F E` and `commutative C F` in `G` or a hypothesis, or by name for an operation `f ..`: the theorems `monoid_f` and `commutative_f`. Where such a theorem has a premise, as `monoid_add_word` has `paLT mz M`, that is to be a fact too
- That each operand is in `C` must be a conjunct of `G` or a hypothesis
- It works on 1 operation at a time and on `op F A B` alone: no distributive laws, no inverses, and `pAdd A B` isn't rewritten to `op add_nat A B`
