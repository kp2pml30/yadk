# Balanced Byte Literals

`emit.py` builds an empty vector, singleton, or midpoint-split concatenation. Each internal offset is the binary numeral for the left subtree's length. The emitted proofs check byte bounds, all length sums and the physical offsets on the requested lookup paths. No ASCII interpretation is assumed by the proof

Run from this directory:

```sh
python3 -B test_emit.py
python3 -B emit.py --name payload --hex 00ff0080 --at 1 --at 2 --spec > payload.mm0
python3 -B emit.py --name payload --hex 00ff0080 --at 1 --at 2 > payload.mm1
mm0-rs compile -W payload.mm1 payload.mmb
mm0-rs join payload.mm0 payload.flat.mm0
../../../tools/bin/mm0-c payload.mmb <payload.flat.mm0
```

Omit `--at` to prove both endpoints (none for empty); repeat it for any valid physical index. `--hex ''` emits `bytes_empty`. With no `--hex`, the generator reproduces the frozen `sample.mm0` and its implementation. Join `checked.mm0` for the standalone sample check: the wrapper includes the public dependency theorems in certificate order

The 16-byte image is `7f 45 | 90 c3 | hello world\n` (LF is one octet). The sample proves lengths 2, 2, 12, 4 and 16, checks both sides of both joins, and proves that changing `h` to `H` changes the first byte: `H` is present and `h` is not. The core supplies `bytes_emptyAt` and `bytes_seqEnd` for empty and one-past-end indexes
