# Checked Set Recursion

Run `bash check.sh` **from this directory** after `.local/tools/READY`; `verification.log` is the final run. Each module has its own joined public spec and certificate. MM1 is always compiled with `-W`; the independent C verifier parses the joined spec. No choice, Peano axioms, primitive arithmetic, or unproved public theorem. The proof path uses the shared `basis/`, `pairs/`, and for a global graph `infinity/`. The word-bound extension additionally reuses `machine/bridge` and the untrusted normalization generator

| Module | Result |
|---|---|
| `logic.mm1` | Proof-only classical predicate calculus over sets. `port.py` retargets existing pure logical proofs from pinned `examples/peano.mm1`; it selects **theorems only**, renames symbols and supplies 3 disjunction-congruence lemmas. MP hypothesis order is adapted to `set.mm1`. The compiler/checker, not this script, validate every output |
| `sets` | Replacement implies unrestricted formula separation *on a set*, giving an empty set |
| `omega`, `induction` | Least inductive-class predicate; given an actual inductive set, separate ω and prove class induction. This is not an assertion that the nonstandard infinity axiom directly supplies one |
| `finite` | Equivalent intended finitary presentation: there exists a **local** set carrier in which the number is reachable from empty by von Neumann successors. Widening that carrier by adjunction gives zero and successor closure. Separation within it yields unconditional induction for arbitrary class parameters; **no** assumption that all such numbers already form a set |
| `unique`, `noconfusion` | Empty and successor outputs unique; successor cannot be empty and is injective. Regularity on the unordered pair excludes membership 2-cycles |
| `recursion` | Any set carrier and seed set with a class step graph have a set-sized least forward closure; explicit biconditional unfolding |
| `fold` | Arbitrary initial set `z` and class transition graph `R`. Encode `(n,v)` with Kuratowski pairs, construct least closure in a local carrier, and existentially hide the carrier. A growing carrier gives zero and successor introductions; induction on `finiteNat` proves `totalEdge R → ∀n∈finiteNat. ∃v. foldVal z R n v` |
| `invariant`, `equations` | Eliminate `foldVal` against any inductive binary predicate. Separate its ordered-pair graph in each local carrier, using pair injectivity. Case analysis then proves both zero **and** successor biconditionals, not only one-sided introduction |
| `function` | If `R` is single-valued then each `finiteNat n` has at most one folded value. Together with `foldTotal` this is total functional iteration. This module already suffices for unary set-state iteration. A step depending on the index can carry it in a pair; a separate packaged index-dependent recursion theorem is not claimed |
| `compare` | Under a root comparison and synchronous preservation of `S`, two fold values have equal indices or their values are related by `S` in one direction. Supports a separate infinity-to-ω proof |

| `graph` | `omegaFoldExists`: replacement over the actual ω gives the set of **all and only** ordered pairs `(n,v)` with finite ordinal `n` and value `v`, assuming only that the transition is single-valued. `omegaFoldUnique`: that set is unique. `omegaFoldLookup`: membership of the pair is equivalent to `finiteNat n ∧ foldVal z R n v`. A total transition makes its domain all of ω; partial single-valued transitions need not be total |

`graph`: 220,592 bytes normal, 142,952 stripped, 15,954 joined spec, 23 axioms, 73 public theorem declarations. `function`: 168,824 bytes normal, 106,789 stripped, 11,283 joined spec; `compare`: 179,816 / 114,969 / 11,857. Both specify the 23 shared axioms; `compare` has 49 public theorem declarations (including the original basis). Validation of a derivation is not independent proof of the axioms' meaning. No `mm0-hs` or Lean build: upstream `mm0-lean/README.md` gives a filtered `from-mm` route, but the generated theorems over class equality/membership are not direct imports of this set-sort interface. This directory instead uses direct MM1 derivations

**Boundary:** The separate proof that these finite ordinals actually form a set from `ax_inf` lives in `../infinity/` and uses `foldCompare`. No program runtime, literal interpretation, or baseline claim is inferred from the recursion certificates

## Strict Word Bounds

`order.mm0` proves in the pinned basis that a set equal to a class belongs to its successor and that membership persists across a successor. `bounds.py` composes these proofs over the positive gap `2^width-r`; the checked equality normalizer from `../word/ordinal/ordgen.py` identifies the endpoint with `w64 mz`. The final `ordBound*` statements use **set membership**, not a host comparison. No assumed arithmetic rule. Reproduce from this directory:

```sh
b=../../../tools/bin
python3 bounds.py --width 4 b4   # all 16 residues
python3 bounds.py b64           # 32 corpus residues plus 0, 1 and 2^64−1
for d in b4 b64; do
  "$b/mm0-rs" compile -W -s "$d/b.mm1" "$d/b.mmb"
  "$b/mm0-rs" join "$d/b.mm0" "$d/b.flat.mm0"
  "$b/mm0-c" "$d/b.mmb" < "$d/b.flat.mm0"
done
```

35 unique full-width bounds, 2,841,563 stripped bytes **including the shared equality library**. These are strict-bound results, not 35 additional arithmetic instances. For the integrated experiment call `add_bound_basis` once, and `add_bound` per concrete residue, on the same `Emit` instance
