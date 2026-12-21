# Checked Set Recursion

The source is the committed `.scm` of each module; `elab/corpus/check.sh --test wasm-instr` proves every declaration of their `.mm0` files here. No choice, Peano axioms, primitive arithmetic, or unproved public theorem. `logic` and `sets` are in `../zf/`, with the axioms (`set`) and pairs (`pair`) all of it uses

| Module | Result |
|---|---|
| `logic` | Proof-only classical predicate calculus over sets, ported once from pinned `examples/peano.mm1`: **theorems only**, symbols renamed, 3 disjunction-congruence lemmas added, MP hypothesis order adapted to `set.mm1`. |
| `sets` | Replacement implies unrestricted formula separation *on a set*, giving an empty set |
| `omega`, `induction` | Least inductive-class predicate; given an actual inductive set, separate ω and prove class induction. This is not an assertion that the nonstandard infinity axiom directly supplies one |
| `finite` | Equivalent intended finitary presentation: there exists a **local** set carrier in which the number is reachable from empty by von Neumann successors. Widening that carrier by adjunction gives zero and successor closure. Separation within it yields unconditional induction for arbitrary class parameters; **no** assumption that all such numbers already form a set |
| `unique`, `noconfusion` | Empty and successor outputs unique; successor cannot be empty and is injective. Regularity on the unordered pair excludes membership 2-cycles |
| `recursion` | Any set carrier and seed set with a class step graph have a set-sized least forward closure; explicit biconditional unfolding |
| `fold` | Arbitrary initial set `z` and class transition graph `R`. Encode `(n,v)` with Kuratowski pairs, construct least closure in a local carrier, and existentially hide the carrier. A growing carrier gives zero and successor introductions; induction on `finiteNat` proves `totalEdge R → ∀n∈finiteNat. ∃v. foldVal z R n v` |
| `invariant`, `equations` | Eliminate `foldVal` against any inductive binary predicate. Separate its ordered-pair graph in each local carrier, using pair injectivity. Case analysis then proves both zero **and** successor biconditionals, not only one-sided introduction |
| `function` | If `R` is single-valued then each `finiteNat n` has at most one folded value. Together with `foldTotal` this is total functional iteration. This module already suffices for unary set-state iteration. A step depending on the index can carry it in a pair; a separate packaged index-dependent recursion theorem is not claimed |
| `compare` | Under a root comparison and synchronous preservation of `S`, two fold values have equal indices or their values are related by `S` in one direction. Supports a separate infinity-to-ω proof |

**Boundary:** The separate proof that these finite ordinals actually form a set from `ax_inf` lives in `infinity/` and uses `foldCompare`. No program runtime, literal interpretation, or baseline claim is inferred from the recursion certificates
