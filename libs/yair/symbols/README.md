# Symbols

1 object for each name, in [M-YAIR](../../../frontend/myair/README.md) over the dialects `int`, `ref` and `span`: 2 names have the same octets just if their symbols are the same object. Tested
(`tests/check.sh`), not proved

- `symbols-intern (s next r k)`: goes on at `next (symbol r k)` with the symbol of the name `s`, or at `no-memory ()`. `r` and `k` are any objects
- The comment in front of `symbols.myair` says which macros it needs from who uses it, and what a symbol has in it. The Lisp does so in `frontend/lisp/runtime/symbols.myair`, `tests/run.myair` in fewer lines
- It needs `../hash/fnv1a.myair` in front of it
- No symbol is ever freed, and there is 1 thread
