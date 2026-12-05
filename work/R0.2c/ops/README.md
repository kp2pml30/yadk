# Finite Arithmetic Class Terms

Import `recognition.mm1` for the full interface, or `ops.mm1` for the PA arithmetic laws. Zero and successor are the existing `mz` and `ms`; `pNat A` is exactly the existential in `../binders/base.mm1`

`pAdd A B` and `pMul A B` contain exactly the elements of outputs of `zPlus` and `zTimes`, respectively, on sets labelled by `A` and `B`. These are genuine class comprehensions, not graph predicates used in place of terms. No arithmetic claim is needed about non-natural inputs. The congruences `pAddEq` and `pMulEq` are unconditional. On natural inputs, graph totality yields an output and graph uniqueness proves that the class term equals that set. `pAddGraph` and `pMulGraph` prove the converse as well. `pPlusFinite` and `pTimesFinite` follow by fold induction with a relation whose second component is finite

`pZeroNat`, `pSuccNat`, `pAddNat` and `pMulNat` give closure including an actual set witness. `pPeano1`, `pPeano2`, `pAdd0`, `pAddS`, `pMul0`, `pMulS`, `pAddEq` and `pMulEq` cover the 2 successor axioms and 6 arithmetic axioms. `peano5` is a separate schema proof, not an assumption of any of these results

## Reproduce

From the repository root:

```
python .local/work/R0.2c/ops/check.py recognition
```

The check runs `mm0-rs compile -W -s`, `mm0-rs join`, and `mm0-c recognition.mmb < recognition.flat.mm0`. The checked closure has 3 sorts, 81 terms/definitions and 733 axioms/theorems; the binary proof was 145077 bytes. As a negative control, changing only the joined statement of `pAdd0` to `pAdd A mz = ms A` made the same binary fail C verification at `pAdd0` (exit 255, expression mismatch)

## Roadmap Impact

The finite-carrier interpretation of PA has checked class-valued arithmetic and successor laws, independent of the proofs for quantifier translation, induction and reuse of source proof slices
