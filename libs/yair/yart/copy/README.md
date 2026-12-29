# Copies

Octets from 1 span to another, as [YART](../../../../docs/spec/yart/index.yamd) has it, in [M-YAIR](../../../../frontend/myair/README.md) over the dialects `int`, `ref` and `span`. The same loops for
every platform. Tested (`tests/check.sh`), not proved

- `(span-copy to from)`: right for any 2 spans
- `(span-copy-forward to from)`: right if they have no octet in common, or `to` doesn't start behind the start of `from`
- `(span-copy-backward to from)`: right if they have none in common, or `to` doesn't start before `from`

Both spans are names and have the same length, which nothing checks. No object is made in a copy, so with 1 thread no collection comes in between.

8 octets go at a time: 64 KiB take 5 us on the machine where `rep movsb` takes 0.9 us. For 32 octets that instruction needs 3 ns, so it would pay only for long copies.
