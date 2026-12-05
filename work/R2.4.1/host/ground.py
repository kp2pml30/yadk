"""Replay small Linux profile bounds and the EINTR word using binary PA arithmetic."""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


e = Emit()
e.public = set()
e.p[:] = ['import "host.mm1";']
mod = 1 << 64
cap = 0x7ffff000

def plus(a, b):
    return e.proof(add(build_add(a, b), a, b))

def inc(a):
    return e.proof(succ(build_succ(a), a))

def lt(a, b):
    d = b - a - 1
    return f'(gLt {e.guard(d)} (Teqtr (Taddeq1 {inc(a)}) {plus(a+1,d)}))'

def fact(name, goal, proof):
    e.p.append(f"pub theorem {name}: $ {goal} $ = '{proof};")

for a, term in [(0,'mz'), (1,'u1'), (2,'u2'), (12,'(Tb0 (Tb0 (Tb1 u1)))')]:
    fact(f'sys_fits{a}', f'sys_fits {term}',
         f'(ian {e.guard(a)} (gLt {e.guard(cap-a)} (Teqtr (Taddeq1 {inc(a)}) (Teqtr {plus(a+1,cap-a)} (Teqcom {inc(cap)})))))')
fact('sys_capWord', 'paLT (ms sys_linuxMax) word_mod64',
     f'(gLt {e.guard(mod-cap-2)} (Teqtr (Taddeq1 (Teqtr (Tsuceq {inc(cap)}) {inc(cap+1)})) {plus(cap+2,mod-cap-2)}))')
fact('sys_zeroWord', 'paLT mz word_mod64', lt(0, mod))
fact('sys_eintrAdd', 'pAdd sys_eintr u4 = word_mod64', plus(mod-4,4))
fact('sys_eintrNat', 'pNat sys_eintr', e.guard(mod-4))
fact('sys_eintrWord', 'paLT sys_eintr word_mod64', lt(mod-4,mod))
# Prefix generated helper names, leaving interface numerals in statements unchanged.
for line in e.lines(e.p,True):
    if line.startswith('pub theorem'):
        goal, proof = line.split(" = '")
        print(goal + " = '" + re.sub(r'\b(t?u)([0-9a-f]+)\b',r'\1h\2',proof))
    else:
        print(re.sub(r'\b(t?u)([0-9a-f]+)\b',r'\1h\2',line))
