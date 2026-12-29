# Pages

Raw memory in units of 64 KiB, as [YART](../../../../docs/spec/yart/index.yamd) has it, in [M-YAIR](../../../../frontend/myair/README.md). 1 file per platform with the same
blocks: a program is assembled with 1 of them. Tested, not proved

- `linux_amd64.myair` asks Linux each time: `mmap`, `mprotect`, `munmap`. No list, no state
- `wasip1.myair` grows the linear memory, and keeps what is freed in a [free list](../../freelist/README.md), whose file has to be in front of it. `allocate` looks there first and takes the end of
	the first range that is large enough

## Convention

All arguments are words but `ret`. `env` is a word that nothing here looks at. `s` is the address of 8 octets for the state, all set by `pages-start`. Sizes and
addresses are multiples of the unit

- `pages-start (s ret env)`: goes on at `ret (env)`
- `pages-allocate (s n claim ret env)`: `ret (r env)` with the address of `n` octets, or 0. With `claim` 0 only the addresses are taken. The octets may be anything
- `pages-claim (s a n ret env)`: `ret (x env)`, where `x` is 0 if the part can be used now
- `pages-free (s a n ret env)`: `ret (0 env)`. The range may be a part of an allocated one, claimed or not

## Limits

- Linux counts mappings, 65530 by default. A `free` that would need 1 more loses the addresses and gives only the memory back
- 1 thread for `wasip1.myair`. `linux_amd64.myair` has nothing to share

`tests/check.sh YA-ELAB`: a few seconds
