"""Emit the three fixed moduli and checked comparisons using R0.2c's binary proofs."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


def emit():
    e = Emit()
    e.public = set()
    e.p[:2] = ['import "power.mm1";']
    for bits in (1, 8, 64):
        n = 1 << bits
        literal = e.nat(n)
        e.public.add(n)
        while n > 0:
            e.public.add(n)
            n //= 2
        e.p += [f'def word_mod{bits}: class = $ {literal} $;',
                f"pub theorem word_mod{bits}Nat: $ pNat word_mod{bits} $ = '{e.guard(1 << bits)};"]
    for lo, hi, lhs, rhs in [(0, 2, 'mz', 'word_mod1'), (1, 2, 'ms mz', 'word_mod1'),
                             (2, 256, 'word_mod1', 'word_mod8'),
                             (256, 1 << 64, 'word_mod8', 'word_mod64'),
                             (1, 1 << 64, 'ms mz', 'word_mod64')]:
        d = hi - lo - 1
        step = e.proof(succ(build_succ(lo), lo))
        if lo == 1:
            step = f'(Teqtr (Tsuceq (Teqcom Tb10)) {step})'
        diff = e.proof(add(build_add(lo + 1, d), lo + 1, d))
        e.p.append(f"pub theorem word_bound{lo}w{hi.bit_length()-1}: $ paLT ({lhs}) ({rhs}) $ = "
                   f"'(gLt {e.guard(d)} (Teqtr (Taddeq1 {step}) {diff}));")
    return '\n'.join(e.lines(e.p, True)) + '\n'


if __name__ == '__main__':
    (here / 'widths.mm1').write_text(emit())
