# Rationals

The non-negative rationals. In `NAME.mm0` is what each unit defines and proves

| Unit | Content |
|---|---|
| `fraction` | `frac A B` is the pair of the numerator and the least denominator of `A / B`, so fractions of the same value are equal |
| `rational` | The class `rat`; `num X` and `den X`, the parts of a rational |
| `algebra` | `add_rat` and `mul_rat` with `semiring_rat`, and what `(by algebra)` needs for each of the 2. `of_nat_rat N` is the natural `N` as a rational |
| `order` | `X <rat Y`, a strict total order; inverses and halves |
| `difference` | `X <rat Y` is that something not 0 added to `X` gives `Y`; cancellation; `of_nat_rat` keeps sums, products and the order |
| `compare` | `X ≤rat Y`; sums and products keep the order |

An equality of fractions is one of naturals, by `frac_eq`. Those are mostly sums and products multiplied out, which `(by poly)` of `logic/word/polynomial` proves
