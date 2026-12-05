# Generic Set-Arithmetic Checksums For Concrete 64-Bit Words

**Dense cost, 8 distinct operand pairs, above common baseline: 146,701 B / 0.433 ms per add; 3,309,774 B / 10.241 ms per multiply.** This includes the independent set-arithmetic operation, generic quotient-times-modulus, generic addition of the residue, its strict bound, and natural-number representatives. It is stronger than [iterator equality alone](../RESULTS.md)

## Public Theorem

For each operation and each fixed input, `wordResultK` proves **both** an existential and an all-representatives theorem. Let `A,B,M,Q,U,R,T` be literal von Neumann numerals, `M=2^64`. `actualP` (addition) / `actualT` (multiplication) asserts there exist sets `a,b,m,q,u,r,t`, each a `zNat` and equal as a class to its designated literal, that **simultaneously** satisfy

```
zPlus a b t   [or zTimes a b t]
zTimes m q u
zPlus u r t
r es. m
```

`certP` / `certT` proves those same 4 claims for *all* 7 representatives with the given tags. The existential is constructed in the object theory, so the universal statement is not vacuous. `zNat(n)` means membership in every inductive set. `zPlus` and `zTimes` are the generic relational folds defined in `arithmetic/arith.mm0`, not abbreviations for the word generator's circuit or iterator. This proves a positive Euclidean decomposition with a specific quotient and genuine ordinal strict bound for each selected input. It does not define a remainder function for arbitrary inputs or prove generic quotient/remainder existence and uniqueness, commutativity, machine-op refinement, or a universal 64-bit ALU specification

Example: `A=0x808aaea22c29342f`, `B=0x90f19e106511d84d`. `mul1` proves the generic product with `Q=0x48c7542772b56e40`, `R=0x0247d14d0e8b5a23` and the above 3 reduction facts. `add1` proves `Q=1`, `R=0x117c4cb2913b0c7c`. Both 8-pair corpora are the R0.3 inputs; see [operand manifest](../operands.tsv)

## Proof Structure

- `lift.mm1` transports `plusZero`/`plusSucc` through existentially selected class representatives. Repeated squaring of the successor rule advances operand 2 and the result by `2^i` in one derived theorem application. A concrete `W_b(W_a(mz))` result is normalized by certified adjacent swaps and carries, not accepted from Python
- `mult.mm1` transports `timesZero`/`timesSucc`. The difficult case is agreeing on a representative used by the generic addition step: two witnesses of the same class numeral are extensionally equal as sets (`mSetEq`); `foldL` transports the generic addition. For fixed operand `a`, `runP` proves the add-`a` step at every symbolic starting class. Doubling that rule and normalizing the selected rows certifies the full product. This encoding iterates `add a` **`b` times** to match the independent `zTimes` recursion. The [iterator-only run](../RESULTS.md) iterated `add b` `a` times, which allowed much more reuse when `b=UINT64_MAX`; its cheaper all-ones number cannot be carried over
- `checksum.py` also proves `zTimes(M,q,u)` and `zPlus(u,r,t)` by the same algorithms. `library/bounds.py` builds a membership proof by entering at the first successor power in the positive gap `M-r`, preserving membership through the rest, and normalizing back to `M`. `mod-cert/certificate.mm1` transports the separate relations to any common tagged representatives. `realize.mm1` eliminates the 7 `mNZ` witnesses to produce the joint existential. The final 9 joined specs were compared to `basis/set.mm0`: identical text of all 23 axiom declarations, no `ax_ac`, no added axioms

## Measurements

`final.mmb`, stripped, checked with full joined spec on stdin. Wall time is median of 11 fresh `mm0-c` processes after 1 warm-up; cases sequential on a shared host. RSS measured separately via GNU `time -v`. Common zero-operation baseline includes all shared generic, order, materialization and 128-power commutation infrastructure. `(B8−B0)/8` is a batch average, not a marginal price independent of sharing

| Corpus | Op | N | Total B | Check ms | Peak C KiB | Compile ms |
|---|---|---:|---:|---:|---:|---:|
| Baseline | — | 0 | 1,275,586 | 4.633 | 2,976 | 483 |
| Dense | Add | 1 | 1,424,793 | 5.136 | 3,116 | 562 |
| Dense | Mul | 1 | 5,559,403 | 16.723 | 7,160 | 2,173 |
| Dense | Add | 8 | 2,449,193 | 8.099 | 4,248 | 973 |
| Dense | Mul | 8 | 27,753,778 | 86.559 | 28,832 | 11,269 |
| `a,UINT64_MAX` | Add | 1 | 1,531,949 | 5.937 | 3,228 | 693 |
| `a,UINT64_MAX` | Mul | 1 | 6,644,631 | 21.336 | 8,156 | 2,868 |
| `a,UINT64_MAX` | Add | 8 | 2,573,625 | 8.962 | 4,244 | 1,059 |
| `a,UINT64_MAX` | Mul | 8 | 27,466,589 | 87.923 | 28,872 | 11,240 |

For the all-ones family, `(N=8 − baseline)/8` is **162,255 B / 0.541 ms per add; 3,273,875 B / 10.411 ms per multiply**. Dense mul8 compilation required 4,267,884 KiB vs 28,832 KiB for the verifier. `summary.tsv` and `*/final.tsv` give exact raw figures. Intermediate costs before combining the 4 facts into a common-witness theorem are in `bench.log`/`*/o.tsv`, including baseline 1,261,057 B, dense add8 2,408,490 B and dense mul8 27,690,175 B

## Reproduction And Controls

From this directory:

```sh
set -euo pipefail
python realize.py
python -m unittest -v test_generic
cases=(base add1 mul1 add8 mul8 minus1-add1 minus1-mul1 minus1-add8 minus1-mul8)
python bench.py "${cases[@]}"          # Produce the checked operation/decomposition/bound proofs
python bench.py --final "${cases[@]}"  # Attach and check shared-witness theorems
tool=../../../../../tools/bin
"$tool/mm0-c" mul8/final.mmb < mul8/final.flat.mm0
```

For each of the 8 nonempty final artifacts the harness changed **only the residue argument** to `certP/T` on the final theorem, wrapping it in `w0` (+1). The joint existential and every other argument were unchanged. The original binary passed with original spec and failed with altered spec, exit 255 (`expression mismatch`). `*/final-wrong.log` records these checks. Separate 3-bit regression cases include zero on either side, no overflow, exact modulus and maximal product. All compiled without warnings using `mm0-rs compile -W -s`, and the kernel checked each. In particular, the zero multiplicand requires an explicit, checked identity conversion for the projected iteration function

## Roadmap Impact

Use the final rather than iterator-only or Boolean circuit costs when the goal is a concrete checksum against independent generic set arithmetic. This establishes such a path without Choice or an arithmetic oracle, not its viability at compiler-trace scale. Dense generic multiply dominates proof bytes, and reusing the opposite multiplicand changes the price. Measure real trace operand distributions, amortization and any alternative modular identities before extrapolating
