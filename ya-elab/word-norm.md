# Word and layout proofs

`(core word-norm)` builds ordinary YA-elab proof terms. Use a Scheme expression in the proof position of a `theorem`, not inside a quoted `(proof ...)` block. Import the arithmetic libraries that justify the generated term; importing the generator alone does not put any theorems in scope. All hypothesis proofs supplied to one call must share the same antecedent `G`.

For layout additions, describe the expression with `wn-add`, `wn-atom` (an opaque key and a proof of naturality), `wn-zero` (a key and a proof of equality to `mz`), and `wn-lit`. `wn-eq` builds a proof by removing proved zeros and right-associating while preserving summand order. Use the same key for the same atom on both sides. Distinct normal forms return `#f`: the generator does not commute additions or infer facts from atom names. `wn-nat` builds a naturality proof, and `wn-normal` exposes the normalized key, naturality proof, and optional equality to the normal form.

`wn-wrap-add` evaluates two ground unsigned 64-bit operands. It produces a proof about `a64_wrap`, not an equality of unbounded sums. A symbolic wrap can only be removed with `wn-wrap-id` given proofs that the **whole** input is natural and below `word_mod64`. The two offsets in `wn-cancel64` need `x_word` proofs; the common base need only be natural. `wn-cancel64-zero` supplies the right offset as zero for the special case `a64_wrap (pAdd M V) = a64_wrap M`. For the inline cancellation proof, name its three set dummies with `(with-dummies (r s t) ...)` from `(core mm1)`. Callers with existing remainder and wrapped-naturality proofs can pass the two optional proof terms instead. The arithmetic callbacks for ground proofs (`bkM-nat`, `bkM-add`, `bkM-mul`, `bkM-lt`) are exported by `(R3.2.3 a64 sem)`.

`wn-page` represents a symbolic `x_pageUp` in a layout expression. `wn-page-fact` projects a fact from the existing page specification with a supplied proof of input naturality. `wn-page-round` generates the exact rounding proof for a ground natural input in its supported range. A rounded page boundary is a natural number; it is not automatically an in-range machine word. See `tests/word-norm/page.scm` for the page proof arguments, including bound variable names.

## Checks

`check.sh` runs the structural controls and the small layout proof. The full word and page fixtures are separate so routine unit runs don't elaborate the R3.1.3 proof closures. Use a Nix development shell or set `PATH` so the pinned `mm0-c` is available. `SCRATCH` must be an existing writable directory.

```sh
bash ya-elab/tests/word-norm.sh /path/to/ya-elab "$SCRATCH"
bash ya-elab/tests/word-norm.sh /path/to/ya-elab "$SCRATCH" --proofs
bash ya-elab/tests/word-norm.sh /path/to/ya-elab "$SCRATCH" --page-proofs
```

Each positive fixture is judged by `mm0-c` against its joined `.mm0`. The full word fixture checks no-carry, carry-to-zero and carry-to-nonzero sums, plus bounded cancellation; a separate run must reject the same cancellation when supplied mere naturality of the offset. The page fixture checks symbolic page facts and layout, plus inputs 4095, 4096 and 4097; it rejects rounding 4097 down to an aligned but too-small boundary. `--page-proofs` requires `work/R3.1.3/backend/sys.scm` and `.mm0`, which first appear on `zero-heap`; it fails explicitly if they are absent. The fixture does not copy or replace those definitions.
