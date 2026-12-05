# Fixed-Width Little Endian

`le.mm0` is the frozen public serializer. `bytes_le N x` is the low `N` bytes in address order, for arbitrary natural `N` and finite ordinal `x`; `bytes_fitsLE n x` requires `x < 256^n` when truncation is forbidden. Zero width gives the empty-domain byte sequence and admits only zero without truncation

1. `bytes_leSeq`, `bytes_leAt`, `bytes_leByte`: total single-valued finite sequence, exact index domain and octet range. Proofs establish positive radix powers, total quotient, unique quotient, and total unique `word_octet`; no extra numerical law assumed
2. `bytes_leFitsIff`, `bytes_leLow`, `bytes_leHigh`: exact fit against a known radix power, low byte as `x mod 256`, high byte as `q mod 256` with `q = floor(x/256^i)` witnessed by the original word model's `word_div`
3. `bytes_lePair`: at width 2, any octets `l,h` representing `x = h*256+l` occupy indices 0 and 1 respectively. `example.mm0` publishes an unconditional physical lookup witness for `0x1234 -> 34 12`; constants are explicit ZF binary numerals, not host evaluation
4. `./check.sh` regenerates and compares the numeric proof source, freshly compiles `le` and `example` with `-W` (normal and stripped), joins each spec, runs stock parser-enabled `mm0-c`, audits the ordered 23 axioms and primitive declarations, and rejects a spec swapping both fixture bytes. No dependency files are written. Replay `build/replay.IJHtFk` ended `OK`; example was 36,606 bytes joined / 292,690 bytes stripped

Imports are relative to the existing shared R1.1.1, R0.2c, R0.2b and sibling bytes/lookup trees. No R1.1.1 change. This is a serialization and pointwise lookup API, not an inverse decoder from arbitrary sequences or an integer-expression normalizer
