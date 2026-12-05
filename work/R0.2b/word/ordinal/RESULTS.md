# Closed 64-Bit Ordinal Arithmetic On Set Without Choice

**Stronger endpoint:** [Generic set arithmetic](generic/RESULTS.md) certifies the same words against independent `zPlus`/`zTimes`, strict remainder membership and shared natural witnesses. The iterator-only measurements below isolate the cost before that connection

For the 8 unrelated dense pairs from R0.3, this exact successor-iterator encoding cost **80,640 B / 0.273 ms per add** and **3,139,522 B / 10.251 ms per multiply** above a shared 1,118,526 B baseline. These are exact high-and-low halves of concrete computations, not a Boolean circuit or a general set-arithmetic library

## What The Kernel Checked

- `machine/core.mm1` defines the empty class `mz` and von Neumann successor `ms(A) = A ∪ {A}` (membership or equality). Define `w0(x) = ms(x)` and `w[i+1](x) = w[i](w[i](x))`. For a fixed numeral `v`, `W_v(x)` is the descending composition of `w[i]` for its set bits; `W_0(x) = x`
- For each add, the public `actionK(x)` is `W_a(W_b(x)) = Cycles_q(W_r(x))`. Here `Cycles_q` composes `w[64+i]` for set bits `i` of `q`; by the doubling definitions these are powers of the `2^64`-successor iterator. Addition itself is actual composition of the two operand programs. `closedK` is its closed instance at `mz`
- For each multiply, the public definitions give `p[K,0](x) = W_b(x)` and `p[K,i+1](x) = p[K,i](p[K,i](x))`. The LHS composes these for the set bits of `a`, i.e. executes `W_b` exactly `a` times. The RHS and the 2 public theorems have the same form as addition. The proof certifies each doubled row equals `W_(b<<i)` by certified addition of the previous row to itself, then adds the selected rows. Example: `0x808aaea22c29342f * 0x90f19e106511d84d` has `q=0x48c7542772b56e40`, `r=0x0247d14d0e8b5a23`; see `operands.tsv` for all 16 distinct pairs and both operations
- The generator uses candidate bits from Python, but writes proofs, not arithmetic axioms. The baseline proves 128 congruences and 8,128 adjacent-swap lemmas indexed by the 2 distinct powers being swapped. An adjacent exponent pair commutes definitionally; larger gaps use transitivity, congruence and the preceding swap lemma twice. The normalizer splits high/low bit intervals, exchanges the 2 middle blocks by repeated swaps, recursively merges the low parts, propagates carry and merges the high parts. `w[i](w[i](x)) = w[i+1](x)` is definitional. Balanced composition aliases, congruence and memoized subproofs amortize repeat work, especially when the full operand `b` repeats
- Separately, `nat.mmb` for each 8-goal batch proves **set-natural witnesses** for every `a,b,q,r,a+b` or `a,b,q,r,a*b`. For the canonical class numeral `A`, `mNZ(A)` literally means `∃n. zNat(n) ∧ n = A`; `zNat` means membership in every inductive set. `machine/bridge.mm1` proves `mNZ(mz)` and successor closure, from which `w[i]` closure follows by doubling. The supplementary artifacts include the original arithmetic proofs. All 4 verified; witness-inclusive sizes: dense add/mul 1,817,207 / 26,304,041 B, all-ones add/mul 1,888,382 / 6,293,570 B. Their joined specs have only the 23 axiom names of `basis/set.mm0`, no `ax_ac`

## Costs

Full stripped `.mmb` bytes and fresh-process `mm0-c` wall time. Median of 11 after 1 discarded warm-up per case, full joined spec on stdin; not CPU-pinned or interleaved. RSS is a separate GNU `time -v` run, not Python child accounting. All timed figures exclude the optional sethood supplement

| Family | Op | N | Total B | Check ms | Peak C KiB | Compile ms |
|---|---|---:|---:|---:|---:|---:|
| Shared baseline | — | 0 | 1,118,526 | 3.814 | 2,516 | 375 |
| Dense | Add | 1 | 1,190,246 | 4.067 | 2,828 | 396 |
| Dense | Add | 8 | 1,763,645 | 6.002 | 3,384 | 578 |
| Dense | Mul | 1 | 5,123,855 | 15.161 | 6,476 | 1,823 |
| Dense | Mul | 8 | 26,234,701 | 85.822 | 27,348 | 9,530 |
| `a,UINT64_MAX` | Add | 1 | 1,290,433 | 4.155 | 2,736 | 408 |
| `a,UINT64_MAX` | Add | 8 | 1,828,348 | 5.841 | 3,516 | 636 |
| `a,UINT64_MAX` | Mul | 1 | 3,444,511 | 10.386 | 4,900 | 1,221 |
| `a,UINT64_MAX` | Mul | 8 | 6,221,008 | 17.933 | 7,740 | 2,236 |

Average incremental cost `(N=8 − baseline)/8` for all-ones: **88,728 B / 0.253 ms per add; 637,810 B / 1.765 ms per multiply**. Identical algorithm, no `UINT64_MAX` shortcut. Python generation took 1.24 s for dense mul8 and MM1 compilation peaked at 3,616,976 KiB; the verifier did not need comparable memory. Absolute bytes include statements, definitions and executable proofs; byte deltas are more stable than timing deltas

## Reproduction And Controls

From this directory with shared tools available:

```sh
set -euo pipefail
python -m unittest -v
python measure.py base add1 mul1 add8 mul8 minus1-add1 minus1-mul1 minus1-add8 minus1-mul8
tool=../../../../tools/bin
export RUST_MIN_STACK=67108864
for d in add8 mul8 minus1-add8 minus1-mul8; do
  family=dense; [[ $d != minus1-* ]] || family=minus1
  t=${d#minus1-}; python witness.py "$d" "${t%8}" 8 "$family"
  "$tool/mm0-rs" join "$d/nat.mm0" "$d/nat.flat.mm0"
  "$tool/mm0-rs" compile -W -s "$d/nat.mm1" "$d/nat.mmb"
  "$tool/mm0-c" "$d/nat.mmb" < "$d/nat.flat.mm0"
  env time -v "$tool/mm0-c" "$d/o.mmb" < "$d/flat.mm0"
done
```

`measure.py` retains all commands' stdout/stderr by phase, plus raw samples and exit status in each `samples.tsv`. In each of the 8 nonempty timed artifacts it also changes the final closed RHS **only**, wrapping it with `w0` (+1), and checks the original binary against the changed joined spec: originals exited 0, all changes exited 255, `unify failure at term`. Small-width kernel tests include zero, identity, carry, all-ones product and a nontrivial uneven pair

## Formal Limits

No generic independently defined addition, multiplication, modulus, ordinal-order predicate, division relation or Euclidean uniqueness/bound theorem is established here. The operands and `q,r` are fixed, the radix split is in the public syntax, and `r` has only positions below 64. Thus equality certifies exactly the requested decomposition *for these iterator programs*, not implementation correctness for arbitrary inputs against an independently defined arithmetic operation. No compiler/machine opcode correspondence, workload frequency or optimality claim

## Roadmap Impact

R0.2b can now price a concrete 64-bit computation directly over von Neumann successors, with genuine set-natural representatives. For R1/R4, do not substitute circuit cost or special all-ones frequency for dense exact multiplication; test actual input reuse and compare a truncated-result proof. Independent generic set arithmetic and a refinement theorem remain separate work
