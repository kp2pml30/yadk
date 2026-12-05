"""Emit the memory and word-boundary numeral facts with R0.2c's guarded binary rules (pattern of R2.2-zf.1a words/numbers.py)."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent.parent / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


class Inline(Emit):
    def guard(self, n):
        return 'pZeroNat' if n == 0 else f'(gd{n % 2} {self.guard(n // 2)})'


def term(n):
    return 'mz' if n == 0 else f'(Tb{n % 2} {term(n // 2)})'


e = Inline()
m32, m64, page = (1 << 32) - 1, (1 << 64) - 1, 1 << 16
plus = lambda a, b: e.proof(add(build_add(a, b), a, b))
out = ['import "../core/pair.mm1";', '',
       '--| `2^32 - 1`, `2^64 - 1` (largest i32 / i64 values) and `65534` (one page minus two data octets)',
       f'def ws_m32: class = $ {term(m32)} $;',
       f'def ws_m64: class = $ {term(m64)} $;',
       f'def ws_fill: class = $ {term(page - 2)} $;',
       f"pub theorem ws_m32Nat: $ pNat ws_m32 $ = '{e.guard(m32)};",
       f"pub theorem ws_m64Nat: $ pNat ws_m64 $ = '{e.guard(m64)};",
       f"pub theorem ws_fillNat: $ pNat ws_fill $ = '{e.guard(page - 2)};",
       f"pub theorem ws_m32Inc: $ pAdd ws_m32 u1 = wasm_mod32 $ = '{plus(m32, 1)};",
       f"pub theorem ws_m64Inc: $ pAdd ws_m64 u1 = word_mod64 $ = '{plus(m64, 1)};",
       f"pub theorem ws_fillPage: $ pAdd u2 ws_fill = u10000 $ = '{plus(2, page - 2)};",
       f"pub theorem ws_two: $ ms (ms mz) = u2 $ = '(Teqtr (Tsuceq (Teqcom Tb10)) {e.proof(succ(build_succ(1), 1))});"]
for name, lo, hi, lhs, rhs in [('ws_zeroLtPage', 0, page, 'mz', 'u10000'), ('ws_oneLtPage', 1, page, 'ms mz', 'u10000'),
                               ('ws_pageLt32', page, 1 << 32, 'u10000', 'wasm_mod32'), ('ws_m32Lt', m32, 1 << 32, 'ws_m32', 'wasm_mod32'),
                               ('ws_m64Lt', m64, 1 << 64, 'ws_m64', 'word_mod64'), ('ws_u1Lt64', 1, 1 << 64, 'u1', 'word_mod64'),
                               ('ws_u1Lt32', 1, 1 << 32, 'u1', 'wasm_mod32'), ('ws_u1Lt8', 1, 1 << 8, 'u1', 'word_mod8'),
                               ('ws_zeroLtFill', 0, page - 2, 'mz', 'ws_fill'), ('ws_twoLtPage', 2, page, 'u2', 'u10000')]:
    d = hi - lo - 1
    step = e.proof(succ(build_succ(lo), lo))
    if lhs == 'ms mz':
        step = f'(Teqtr (Tsuceq (Teqcom Tb10)) {step})'
    out.append(f"pub theorem {name}: $ paLT ({lhs}) ({rhs}) $ = '(gLt {e.guard(d)} (Teqtr (Taddeq1 {step}) {plus(lo + 1, d)}));")
print('\n'.join(out))
