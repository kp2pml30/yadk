# Free List

Free ranges of raw memory, sorted by address, neighbours joined, in [M-YAIR](../../../frontend/myair/README.md) over the dialects `int` and `mem_raw`. Tested (`tests/check.sh`), not proved

- `(freelist-start s)`: `s` is the address of 8 octets, the state, which has no range now
- `(freelist-take s n r found none)`: goes on with `found`, where `r` is the address of `n` octets that are free no more, or with `none`
- `(freelist-put s a n then)`: the `n` octets at `a` are free, then `then`

`found`, `none` and `then` have to end in a jump: what goes on behind them would run into the rest of the macro.

`n` is above 0 and a multiple of 16, as each free range has its size and the next one in its first 16 octets, and `a` is not 0. Nothing is asked of the system: who uses it puts in what it has. The pages of
[YART](../yart/pages/README.md) do so where a platform takes nothing back

- A range is found by walking the list: the first one that is large enough, from its end
- No 2 calls may be at once for the same `s`: with threads, who calls has to hold the right to `s`, such as by a lock
