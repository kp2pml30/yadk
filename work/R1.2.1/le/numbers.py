"""Emit proof terms for the 0x1234 fixture using the existing guarded binary rules."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent.parent / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


class Inline(Emit):
    def guard(self, n):
        if n == 0:
            return 'pZeroNat'
        return f'(gd{n % 2} {self.guard(n // 2)})'


e = Inline()
print((here / 'numbers.mm0').read_text().replace('le.mm0', 'le.mm1'))
for n in (0x12, 0x34, 0x1234):
    print(f"theorem leNat{n:x}: $ pNat bytes_x{n:x} $ = '{e.guard(n)};")
for n in (0x12, 0x34):
    d = 255 - n
    step = e.proof(succ(build_succ(n), n))
    gap = e.proof(add(build_add(n + 1, d), n + 1, d))
    print(f"theorem leLt{n:x}: $ paLT bytes_x{n:x} word_mod8 $ = '(gLt {e.guard(d)} (Teqtr (Taddeq1 {step}) {gap}));")

mul = '(Teqtr (Tmuleq2 Tb10) (Tmul12 leNat12))'
for i in range(8):
    guard = e.guard(1 << i)
    mul = f'(Teqtr (Tmuladd leNat12 {guard} {guard}) (Tb0eq {mul}))'
sum_proof = e.proof(add(build_add(0x1200, 0x34), 0x1200, 0x34))
print(f"theorem leExact1234: $ pAdd (pMul bytes_x12 word_mod8) bytes_x34 = bytes_x1234 $ = '(Teqtr (Taddeq1 {mul}) {sum_proof});")
