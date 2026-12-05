# ZF INC/JUMP Machine

**Headline result:** `generic.mm0` proves `zDouble k f → zExec0 f k` for every doubled fuel by graph induction. `rel-ind-100b/rel.mm0` applies this theorem to a separately proved doubling fact for finite set ordinals 50,000,000,000 and 100,000,000,000. A second benchmark below measures literal replay against finite binary summaries

**Replay result:** exact closed endpoints for the two-PC loop on the pinned 23-axiom basis, not a generic ZF implementation of the PA `rec` combinator. `results/fast-100000000000` proves PC 0 and the register equal to 50,000,000,000; `nat-100000000000/concrete` additionally proves the literal has a set representative satisfying `zNat`. Each is checked by both `mm0-rs compile -W -s` and parser-enabled `mm0-c` on a joined public spec. No new primitive or axiom

## Machine And Ordinals

- `core.mm0`: zero is the empty class; `ms A = {x | x∈A ∨ x=A}` is von Neumann successor on classes. `w0 = ms`, `w(k+1) = wk ∘ wk`. Thus `wk` means +2^k successor applications, not an assumed addition oracle. A literal uses one `wk` per set bit, applied to zero
- PC is a Boolean selector: `C` means PC0, `D` means PC1. Initially `C=true,D=false`, and register slots `A=B=0`. Each step sends `(A,B,C,D)` to `(B,ms A,D,C)`. When `C` holds, the active register is `A` and the next active slot `B'` is its successor (INC). When `D` holds, the active register is `B` and `A'=B` (JUMP). Inactive slot contents do not affect the active trajectory. This is a direct encoding of the reachable 0/1 control states, not R0.3's packed pair with a specified transition for all malformed PCs
- Public `a0,b0,c0,d0` define one transition. Every next rank defines *two compositions of the previous transition* for all four components. `eA…,eB…,eC…,eD…` compose the ranks for the set bits of N from high to low. Public `endpoint` states the resulting control flag and both conditionals selecting the actual resulting register. No vector of externally asserted state facts and no unconstrained initial counter
- Replay proves both output register slots at every transition leaf. Pairwise interval composition uses only equality congruence for the actual iterators and transitivity. It does not use the register-summary theorems; control swaps are summarized on both routes. Unlike R0.3, the single-step count is the Church-encoded composition shape, not a set-valued fuel in a uniform function `rec`. Large literal certificates have multiple lemmas per interval, not R0.3's one per transition
- Fast forward proves for each generated `k≥1` the schematic formulas `ak(x,y)=w(k−1)(x)` and `bk(x,y)=w(k−1)(y)`. Rank 1 unfolds INC/JUMP; the next rank follows by applying the previous checked summary twice plus successor-block congruence. Both modes have identical public specs at the same N. **No omega induction, no axiom for loop behavior, and no `∀k` theorem**. These are finite stages with fully discharged earlier stages; each large stage is usable for arbitrary class inputs. A human must audit that the public definitions actually encode the desired N and instructions, not just read the final decimal in this report
- `bridge.mm0` proves `zEmpty z → cv z=mz` and `zSucc a b → cv b=ms(cv a)` using class comprehension and proper substitution. `mNZ A := ∃x(zNat x ∧ cv x=A)`. Use the library's unconditional empty and successor existence to derive `mNZ mz` and `mNZ A → mNZ(ms A)`, then double this closure lemma through the same public numeral blocks. `attach.py` adds `mNZ(result)` to the actual checked endpoint, so the ordinal semantics is not vacuous class equality. The 0-, 5-, and 10^11-step strengthened certificates measure 66,599, 70,562 and 127,463 stripped bytes respectively. The last `compile` took 0.04s, peak 28,204 KiB; `mm0-c` peak 1,920 KiB on a single native `/usr/bin/time`-style run. These auxiliary witnesses are not included in the timing grid

## Uniform Relational Induction And Fixed-Fuel Instance

`uniform.mm0` defines **two independent transition systems** on set records. `zDouble k f` means that the Kuratowski pair `(k,f)` is reachable from a zero/zero seed by increasing the first coordinate once and the second twice. `zExec0 f r` and `zExec1 f r` mean reachability of the record `(pc,(f,r))` from `(0,(0,0))`; INC goes from tag 0 to tag 1 incrementing fuel and register, JUMP from tag 1 to tag 0 increments fuel only. All increments use `zSucc`. Records, tag 1, and successors are proved to exist; they are not postulated constructors

Each graph has its **own** least-reachability definition: exhibit a set carrier `C` containing the final record, then require that every subset/test set `I` containing seeds in `C` and closed under steps into `C` contains that record. `C` need not itself be finite or globally inductive. Separation realizes the invariant restricted to `C`; extending a finite derivation enlarges `C` by insertion. This avoids assuming an infinite execution graph or quantifying only over a possibly empty family of globally closed sets. This is an inductive reachability presentation; no theorem here converts it to a list of intermediate configurations

- `uniform.mm0:fastForward` is `finiteNat k → ∃f(zDouble k f ∧ zExec0 f k)`. The induction predicate *depends on k*: zero initializes both graphs; choose successors `g=succ(f)` and `t=succ(g)`, advance the doubling graph once and the machine graph via INC and JUMP. Apply `finiteInduction` with the base and preservation *proved*, no ambient `zInd D` premise
- `generic.mm0:fastForwardAny` strengthens the result: `zDouble k f → zExec0 f k`, with **no finiteNat, uniqueness, or search premise**. Induct on the doubling graph using invariant `∀k f. zOp k f s → zExec0 f k`. `opInject` identifies coordinates when a record is decomposed twice. INC/JUMP discharge the inductive step. Neither theorem claims the inverse/uniqueness of the machine relation or identification with the PA `rec` primitive
- `rel-ind-100b/rel.mm0:closedDouble` independently constructs finite ordinal witnesses `k=50,000,000,000`, `f=100,000,000,000` and `zDouble k f`; verified numeric doubling blocks do **not** prove any machine fact. `closedRelationalEndpoint` adds `zExec0 f k` by `fastForwardAny`. Thus fuel, PC and register are fixed, not merely an unspecified existential run. `rel-100b/rel.mm0` is a different, direct two-step composition comparison. All four artifacts check on the same 23-axiom basis

`ind-metrics/{summary,raw}.tsv`: same fresh-process protocol as below; wrong PC rejected for both generic theorems and wrong fuel/register rejected separately for both concrete theorems

| Certificate | Stripped bytes | Median compile ms / peak KiB | Median C ms / peak KiB |
|---|---:|---:|---:|
| Finite ordinal ⇒ ∃ matching fuel | 94,093 | 37.413 / 26,320 | 1.247 / 1,884 |
| Every doubled fuel ⇒ matching PC0 run | 102,160 | 39.771 / 29,460 | 1.346 / 1,892 |
| 10^11, relational direct composition | 104,017 | 39.956 / 30,040 | 1.185 / 1,896 |
| **10^11, via every-fuel induction** | **112,166** | **45.228 / 33,236** | **1.217 / 1,904** |

Recheck saved generic/concrete artifacts, including negative controls: `python3 .local/work/R0.2b/machine/measure_induction.py .local/work/R0.2b/machine/new-ind-metrics`. Regenerate paired sources via `induct.py`, `forward.py`, then `concrete_rel.py --by-induction 100000000000 FRESH_DIR`. None of these generators is trusted; `mm0-c` checks the flattened public formulas plus proofs

## Measurements And Reproduction

`results/resources.tsv` is the timing/RSS/bytes table; `results/raw.tsv` and `results/commands.log` hold the individual timing samples and exact commands. Wall values are medians (3 compiles, 11 C checks); RSS values are maxima of 3 further fresh-process samples per tool taken by GNU time (`results/rss.tsv`). Do not use the Python `wait4` RSS field in raw.tsv for absolute RSS: it includes an inherited interpreter watermark around 16 MiB. Ordered warm-host runs, no CPU isolation, no cache flush. Generator and join are separate. Byte-for-byte public specs at equal N can be checked with `cmp` (the imports match when both modes are generated under sibling directories)

| Steps | Replay bytes / compile ms / C ms | Fast bytes / compile ms / C ms |
|---:|---:|---:|
| 0 | 51,947 / 20.54 / 0.90 | 52,089 / 19.65 / 1.02 |
| 10 | 59,458 / 22.95 / 0.95 | 57,152 / 23.67 / 0.91 |
| 100 | 100,172 / 38.85 / 0.91 | 61,700 / 23.99 / 0.86 |
| 1,000 | 503,930 / 216.86 / 2.54 | 67,396 / 23.56 / 1.07 |
| 10,000 | 4,718,610 / 2,717.19 / 16.20 | 72,158 / 25.61 / 1.06 |
| 20,000 | 9,578,464 / 6,129.56 / 31.87 | 73,492 / 25.94 / 0.94 |
| 100,000,000,000 | Not run | 109,034 / 35.94 / 1.21 |

Peak compile/C RSS: replay 0: 13,100/1,716 KiB; 10k: 1,002,144/6,212; 20k: 2,088,264/10,956. Fast 10^11: 19,744/1,772. Mutating PC or register independently in the audited spec for N=5 and the 10^11 fast run was rejected by the C checker. During development a nested conversion for the fast summaries triggered `mm0-rs`'s `taking a value twice`; explicit local projection lemmas avoid it. No reduced checking options used

From repository root, choose a fresh output name:

```sh
set -eo pipefail
w=.local/work/R0.2b/machine
b=.local/tools/bin
python3 "$w/bench.py" "$w/rerun" 2>&1 | tee "$w/rerun.log" | tail -50
python3 "$w/summarize.py" "$w/rerun" 2>&1 | tee "$w/rerun-rss.log" | tail -50
python3 "$w/attach.py" 100000000000 "$w/rerun/fast-100000000000" "$w/rerun-nat"
"$b/mm0-rs" compile -W -s "$w/rerun-nat/concrete.mm1" "$w/rerun-nat/concrete.mmb"
"$b/mm0-rs" join "$w/rerun-nat/concrete.mm0" "$w/rerun-nat/flat.mm0"
"$b/mm0-c" "$w/rerun-nat/concrete.mmb" < "$w/rerun-nat/flat.mm0"
```
