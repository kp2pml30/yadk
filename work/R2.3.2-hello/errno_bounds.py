"""Emit checked binary arithmetic witnesses that cap+1+errno is less than 2^64."""
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


def emit():
    e = Emit()
    e.public = set()
    e.p = []
    cap = 0x7ffff000
    modulus = 1 << 64

    def plus(a, b):
        return e.proof(add(build_add(a, b), a, b))

    def inc(a):
        return e.proof(succ(build_succ(a), a))

    print('import "hosts.mm1";')
    for errno, term in ((4, 'u4'), (5, '(Tb1 u2)'), (11, '(Tb1 (Tb1 u2))'),
                        (28, '(Tb0 (Tb0 (Tb1 (Tb1 u1))))'), (32, 'u20')):
        total = cap + 1 + errno
        gap = modulus - total - 1
        lhs = f'(Teqtr (Taddeq1 {inc(cap)}) {plus(cap+1,errno)})'
        bound = f'(gLt {e.guard(gap)} (Teqtr (Taddeq1 {inc(total)}) {plus(total+1,gap)}))'
        for line in e.lines(e.p, True):
            print(re.sub(r'\b(t?u)([0-9a-f]+)\b', r'\1er\2', line))
        e.p.clear()
        proof = re.sub(r'\b(t?u)([0-9a-f]+)\b', r'\1er\2', f'(mpbir (word_ltCongL {lhs}) {bound})')
        print(f"theorem out_boundErr{errno}: $ paLT (pAdd (ms sys_linuxMax) {term}) word_mod64 $ = '{proof};")


if __name__ == '__main__':
    emit()
