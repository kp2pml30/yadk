"""Emit the 2^32 modulus facts with R0.2c's guarded binary rules (pattern of R1.2.1 le/numbers.py)."""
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
out = ['import "../seq/all2.mm1";', '',
       '--| `2^32`, the i32 modulus (R1.1.1 `widths` numeral)',
       'def wasm_mod32: class = $ u100000000 $;',
       "pub theorem wasm_mod32Nat: $ pNat wasm_mod32 $ = 'tu100000000;"]
for name, lo, hi, lhs, rhs in [('wasm_zeroLt8', 0, 1 << 8, 'mz', 'word_mod8'),
                               ('wasm_zeroLt32', 0, 1 << 32, 'mz', 'wasm_mod32'),
                               ('wasm_oneLt32', 1, 1 << 32, 'ms mz', 'wasm_mod32'),
                               ('wasm_mod32Lt64', 1 << 32, 1 << 64, 'wasm_mod32', 'word_mod64'),
                               ('wasm_zeroLt64', 0, 1 << 64, 'mz', 'word_mod64')]:
    d = hi - lo - 1
    step = e.proof(succ(build_succ(lo), lo))
    if lo == 1:
        step = f'(Teqtr (Tsuceq (Teqcom Tb10)) {step})'
    diff = e.proof(add(build_add(lo + 1, d), lo + 1, d))
    out.append(f"pub theorem {name}: $ paLT ({lhs}) ({rhs}) $ = '(gLt {e.guard(d)} (Teqtr (Taddeq1 {step}) {diff}));")
for n in range(8):
    out.append(f"theorem wasm_succ{n}: $ ms {term(n)} = {term(n + 1)} $ = '{e.proof(succ(build_succ(n), n))};")
print('\n'.join(out))
