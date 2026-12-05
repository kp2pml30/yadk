# 64-Bit Words on the Choice-Free Set Basis

**Checked:** unsigned low-64 addition and multiplication on the same 32 operation instances as R0.3. **Different theorem:** the result is an exact bit vector computed by an audited circuit, not `(a OP b) mod 2^64 = r` on ZF natural ordinals. A separate proof realizes one dense product's bit pattern as a *set*, without claiming that this set is its ordinal value

## What the Certificate Says

`circuit.py` emits transparent MM0 wire definitions. The only closed logical inputs to the net are the 2×64 operand bits and zero; intermediate wires name formulas of earlier wires, never supplied truth values. A full adder uses `sum=(a↔b)↔carry`, `carry'=(a∧b)∨((a∨b)∧carry)`. Each multiplication row ANDs the multiplicand bits with the selected multiplier bit, adds them shifted left by its lane number, wires the already-final lower bits through, and drops wires at or above lane 64. This is schoolbook multiplication modulo `2^64` in the usual external low-bit interpretation, not a lookup of the answer. `wResult` is a balanced conjunction of 64 signed output-wire propositions; both false bits **and** true bits must check. Operand pins and outputs are little-endian by lane. The MM1 producer derives the truth-table cases once from the foundation's logical rules, checks each carry and parity proposition, and composes their proofs. Public circuit definitions use no axioms, opaque symbols, host-evaluation rule or imported PA proof

`pack.py` additionally proves `productAsSet` for the first dense multiplication, importing the separate checked bounded-separation lemma from `../library/sets.mm1`. For any bounding set D and 64 labels tᵢ there is a single set W whose members are exactly those z∈D equal to a label with a true circuit bit, **and simultaneously** those with a true bit of literal `0247d14d0e8b5a23`. It uses every lane of the proved circuit result, rewrites the tagged mask and applies separation. With distinct labels in D this is a faithful positional set of bits; if labels collide or lie outside D, the statement says only what the two identical bounded masks select. It does not produce 64 distinguished ordinal tags, an ω-value, positional weights, natural addition/multiplication or the division algorithm. `packed/pack.mmb` = 701,351 stripped bytes; parser-enabled check passed; a different output mask was rejected (255)

**Numeric bridge outstanding:** `basis/set.mm0` ends with class abstraction/membership. No set-based evaluator for ω-arithmetic, power or remainder was available here. Neither circuit weights nor a general simulation relating word addition/multiplication to ordinal arithmetic are axiomatized or claimed. A genuine numeric comparison needs proved ω-recursion, `val(bits)=Σbᵢ2ⁱ`, numeric addition/multiplication and a truncation or division lemma, then checks of the *same arithmetic statements* as R0.3. More precisely, the missing all-input lemmas are `val(add64(x,y)) = (val(x)+val(y)) rem 2^64` and the analogous multiplication lemma. One proof factors addition through `carryIn+bitA+bitB = outBit+2·carryOut` and induction on the number of lanes; multiplication needs a shift/AND row lemma and induction on the multiplier prefix. At each step these are statements about *existing numeric operations* with proved recursion/uniqueness, not new axioms or the same Boolean circuits renamed “ordinal addition.” Even existence of actual von Neumann ordinals 0..256 and a proven byte carrier supplies neither those operations on the 64-bit operand values nor these inductions. The packing lemma is not a substitute for either missing statement

## Measurements

R0.3 seeds `0xC0FFEE64` (dense pair) and `0xB164` (`x,UINT64_MAX`), all operands have bit 63 set. The native R0.3 `bench_word.cases()` and Python integer arithmetic agreed with every `(a,b,result)` in `final/operands.tsv` (32/32). E.g. `808aaea22c29342f` and `90f19e106511d84d` give sum `117c4cb2913b0c7c`, low product `0247d14d0e8b5a23`

| Family / op | Distinct ops | Stripped MMB B | Generate / compile ms | Median C ms | Extra B/op | Extra C ms/op |
|---|---:|---:|---:|---:|---:|---:|
| Empty, shared helpers | 0 | 9,352 | 0.33 / 5.34 | 0.8934 | — | — |
| Dense add | 8 | 198,929 | 4.04 / 43.11 | 2.0005 | 23,697 | 0.138 |
| Dense mul | 8 | 5,262,074 | 104.30 / 1,086.02 | 25.6177 | 656,590 | 3.091 |
| All-ones add | 8 | 194,646 | 3.97 / 39.31 | 1.9899 | 23,162 | 0.137 |
| All-ones mul | 8 | 5,160,373 | 92.61 / 1,087.44 | 25.5287 | 643,878 | 3.079 |

Elapsed time includes process startup; 1 warmup then 11 shuffled, fresh-process C checks per case. Unpinned shared host; generator/compile once. See `final/{summary,check,operands,controls}.tsv`. Normalization subtracts the common empty artifact before dividing by 8; reported costs include public netlist and circuit duplication per input. `mm0-c` reads the full joined `.mm0`. Linux `wait4` peak checker RSS across 3 fresh launches (KiB, range): empty 1,612–1,676; dense add 2,180–2,244; dense mul 12,180–12,564; all-ones add 2,176; all-ones mul 12,204–12,464. See `final/checker-rss.tsv`; `rss.c` is a small launcher to avoid inheriting Python's high pre-exec RSS floor (the flat Python-only observations in `final/rss.tsv` are **not** usable checker memory measurements). All-ones data get no algebraic simplification in this implementation. For a same-host comparison, `compare.py` also rechecked the original R0.3 bit-numeric MMBs alongside these circuits (11 shuffled fresh processes, same checker, both specs as files on stdin). Median PA numeric / ZF circuit ms: baseline 3.8031 / 0.7687, dense add 4.4273 / 1.7976, dense mul 11.5812 / 23.8785, all-ones add 4.5675 / 1.6727, all-ones mul 18.7823 / 23.4952 (`matched/{summary,samples}.tsv`). Baseline-subtracted dense add bytes/op are close (22,637 versus 23,697); dense mul uses 335,733 versus 656,590. Different theorem, representation and amount of repeated public circuit: not an apples-to-apples verdict on foundations or on R0.3's numeric cancellation route

**Checks and limits.** Four flipped public output bits failed in C (255). On both dense batches the original MM1 proof also failed to elaborate against the flipped goal (`-W`, exit 1). Six additional 64-bit edge cases include `MAX+1`, high-bit carry to zero, `0*MAX`, `MAX²`, `1*1` and `0+0`; all passed. Flipping an input pin in the MM1 artifact while keeping the proof failed for both ops. No checker was patched. Eight copies of the first multiplier with long decimal lane labels hit the C parser's 2^16-node term trie (`results/dense-mul/warm.log`); a denser label alphabet let the final 8-case artifacts pass unchanged logically. A separate trial of a large-arity generic witness-table relation (`c64`) hit the C unification-stack limit. Neither failed artifact is counted. Public specs for dense 8-op batches were 105,276 B (add), 2,153,333 B (mul): the audit/format cost of one transparent circuit per concrete input is material

## Reproduce

From the repository root using Python 3.12+ and `.local/tools/READY`; choose nonexisting output directories. `final/` contains all checked sources, stripped artifacts and run diagnostics. The optional `pack` run depends on `../library/sets.{mm0,mm1}`. No tools or other tasks' files were changed

```sh
w=.local/work/R0.2b/word
python3 -m unittest discover -s "$w"
python3 "$w/bench.py" "$w/replay"          # mm0-rs compile -W -s, join, mm0-c; 4 negative specs
python3 "$w/check_edges.py" "$w/replay-edges"
python3 "$w/pack.py" "$w/replay-pack"
python3 "$w/compare.py" "$w/replay-matched"    # recheck existing PA and ZF MMBs on same host
.local/tools/bin/mm0-c "$w/final/dense-mul/circuit.mmb" < "$w/final/dense-mul/flat.mm0"
nix shell nixpkgs#gcc -c gcc -O2 -Wall -o "$w/rss-repeat" "$w/rss.c"
for d in "$w"/final/*/; do for i in 1 2 3; do "$w/rss-repeat" .local/tools/bin/mm0-c "${d}circuit.mmb" "${d}flat.mm0"; done; done
```

## Roadmap Impact

The choice-free basis supports precise, independently checkable closed i64 circuit results now, and bounded separation can pack those results as sets. It does not yet support the requested verified word-to-natural evaluation path for R1.1/R0.3. Retain the numeric-bridge gate; do not transfer the cancellation speedup or infer R4.2 feasibility from Boolean artifacts
