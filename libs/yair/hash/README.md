# Hashes

Tested, not proved. SHA-2, SHA-3, Keccak as it was before FIPS 202 (Ethereum's) and BLAKE3 without a key, in [M-YAIR](../../../frontend/myair/README.md) over the dialects
`int` and `ref`. There are 24 blocks, `hash-{sha2,sha3,keccak,blake3}-{256,512}-{new,update,final}`; `blake3-512` is the first 64 octets of the extended output.

## Convention

- `new (env ok refused none)`, `update (state s sn chunk c cn env ok refused none)`, `final (state s sn env ok refused none)`. All numbers have 64 bits
- `state s sn` is a span: `sn` octets of an object from offset `s` on, and so is `chunk c cn`. It needs no alignment, and for a whole object `sn` is what `any-num-octets`
  gives. 1 object may be both. State and chunk are objects of `ref_new`: a `code` value or an opaque object as an `any` is undefined behaviour, not a refusal
- The run goes on at `ok (result env)`, `refused (env)` or `none (env)`, the last one if there is no memory for an object. `env` is an `any`
  that nothing here looks at. The result is a new object with only its octets, from offset 0 on: a state, or a digest of 32 or 64 octets
- Nothing that was there before is written, so a state can be used again. `update` and `final` make 2 objects, the result and 1 for the block that
  waits, before they compute anything, and none later
- Refused are spans that aren't in their object, states whose length isn't the one that their count of octets asks for, and more than 2^64 - 1 octets in all.
  Other octets of a state may be anything. A state doesn't say which hash it is of, so another hash may take it if the length fits. `new` never refuses
- SHA-256 is defined for less than 2^61 octets. From there on the length in its padding is that modulo 2^64 bits

The digest of a state `s` that is an object of its own, for a block that has the 4 last arguments:

	(let n (any-num-octets s))
	(jump hash-sha2-256-final (s 0 n env (addr have-digest) (addr was-refused) (addr no-memory)))

## States

The count of octets so far (8), the words of the hash, then the octets that wait for a full block. A full block waits too, until more comes, as BLAKE3 has to know its last one.

| | words | wait, at most | state, at most |
| --- | --- | --- | --- |
| `sha2-256` | 32 | 64 | 104 |
| `sha2-512` | 64 | 128 | 200 |
| `sha3-256`, `keccak-256` | 200 | 136 | 344 |
| `sha3-512`, `keccak-512` | 200 | 72 | 280 |
| `blake3-*` | 32, and 32 for each 1 bit in the number of whole KiB before the open one | 64 | 104 up to 1 KiB, 424 up to 1 MiB, 1832 |

`fnv1a.myair` is a macro for tables, FNV-1a with 64 bits, against no one who looks for collisions.
`octets.myair` has spans and copies, `frame.myair` what `update` and `final` of all do around the compression.

## Tests

`tests/check.sh YA-ELAB`, about 1 minute: official vectors, random data against `hashlib`, `openssl` and `b3sum`, other cuts of the same data, made-up states and spans, digests behind counts up
to 2^64 - 1 against `tests/reference.py`; as an ELF, as WASM, and a few in the machine of the model, where undefined behaviour is an error. With `all` more of the last, in 9 minutes, with `speed` MB/s.
No backend has `any-num-octets` yet: `tests/build.scm` gives each object its count for the tests, so for now the blocks run only that way.
