"""Untrusted: `ex_image` of `ex/top.mm0`, the blocks `r34_blocks ex_mod` from the template forms of `asm.py` and the data
`r34_data ex_mod ws_xArgs fgxm_nine (Tb1 u2)`, written by `emit4`.
Usage: python3 -I ex_elf.py OUT [--store V] [--seg O,...] [--wide]  (V the stored constant, O the data segment octets,
--wide a store of all 4 octets)
"""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import asm  # noqa: E402
import emit4  # noqa: E402

PAGE = 0x10000
ARG, BUDGET, K = 1, 9, 5
# Handles of `fe/defs.mm0`, also the rows of `r34_tabs`
HANDLES = ['fe_hOS', 'fe_hK', 'fe_hN', 'fe_hB', 'fe_hF', 'fe_hU', 'fe_hC1', 'fe_hC2', 'fe_hBT']
NAMED = {'ir_fAdd64': 'add', 'ir_fSub64': 'sub', 'ir_fEq64': 'eq', 'ir_fLtU64': 'ltu', 'ir_fGet': 'get', 'ir_eSet': 'set',
         'ir_fShr32': 'shr32', 'ir_fShl32': 'shl32', 'ir_fTrunc8': 'trunc8', 'ir_fZext8': 'zext8', 'ir_fLoad8': 'load8',
         'ir_eStore8': 'store8'}


def desc(f, val):
    """emit4 descriptor of the operation or effect `f`, template parameters valued by `val`"""
    head, *args = f.strip('()').split()
    if head in ('ir_fConst1', 'ir_fConst64'):
        return ('c1' if head == 'ir_fConst1' else 'c64', {'cz': 0, 'c1': 1, 'c2': 2, **val}[args[0]])
    if head == 'ir_fAddr':
        return ('addr', val.get(args[0], args[0]))
    if head == 'ir_fTable':
        return ('tab', HANDLES.index(args[0]))
    if head == 'ir_fMem':
        assert args == ['fe_hM']
        return ('mem', 0)
    return (NAMED[head],)


def tree(code, env, val):
    """De Bruijn tree of the named form `code` as `asm.body` renders it; `env` lists the names, index 0 first"""
    step, rest = code[0], code[1:]
    if step[0] == 'op':
        _, name, f, args = step
        return ('op', desc(f, val), [env.index(a) for a in args], tree(rest, [name] + env, val))
    if step[0] == 'eff':
        _, f, args = step
        return ('eff', desc(f, val), [env.index(a) for a in args], tree(rest, env, val))
    assert not rest
    if step[0] == 'br':
        return ('br', env.index(step[1]), tree(step[2], env, val), tree(step[3], env, val))
    if step[0] == 'jmp':
        return ('jmp', env.index(step[1]), [env.index(a) for a in reversed(step[2])])
    return ('exit', env.index(step[1]))


def block(value, tmpl, **val):
    _, env, code = asm.T[tmpl]
    return value, env, tree(code, env, val)


def tmpl(op, imm, r):
    """`fe_tmpl ex_mod` of the code `op imm` before `r`"""
    if op == 'C32':
        return 'fe_tConst', {'L': imm << 32, 'R': r}
    if op == 'S32':
        return 'fe_tSub', {'R': r}
    return {'Load': 'fe_tLoad', 'Store': 'fe_tStore'}[op], {'Off': imm, 'Z': PAGE, 'R': r}


def order(rest, body):
    """`r34_B (r34_fin M)` for code without block, loop, br or br_if: each successor slot of `r34_push` is the rest"""
    b, w, i = ['fe_aZf', 'fe_aCp', 'fe_aRet'], ['fe_cInvoke', 'mz', 'fe_cRet'], 0
    while w or i < 1:
        if not w:
            w, i = [body], i + 1
        elif w[0] in b:
            w = w[1:]
        else:
            b, w = [w[0]] + b, [rest[w[0]]] * 4 + w[1:]
    return b


def blocks(store, fits, wide):
    # `wide`: the code of a compiler that also writes octets 1..3 of the stored value
    high = [x for i in (1, 2, 3) for x in (('C32', i), ('C32', store >> 8 * i & 0xFF), ('Store', 0))] if wide else []
    code = [('C32', 0), ('C32', store), ('Store', 0), *high, ('C32', 0), ('Load', 0), ('C32', 0xAB), ('S32', None),
            ('Load', PAGE - 1), ('Load', 1), ('C32', 1), ('S32', None), ('Load', PAGE - 1)]
    names = [f'ex_c{i + 1}' for i in range(len(code))] + ['mz']
    params, nl, peak = 1, 0, 2
    blk = {'mz': block('mz', 'fe_tEnd'), 'fe_cRet': block('fe_cRet', 'fe_tRet'),
           'fe_cInvoke': block('fe_cInvoke', 'fe_tCall', Np=params, Nl=nl, Nr=1, C=params + nl + peak + 2,
                               Bd=names[0], R='mz'),
           'fe_aZf': block('fe_aZf', 'fe_tZf'), 'fe_aCp': block('fe_aCp', 'fe_tCp'), 'fe_aRet': block('fe_aRet', 'fe_tHRet')}
    for name, (op, imm), r in zip(names, code, names[1:]):
        t, val = tmpl(op, imm, r)
        blk[name] = block(name, t, **val)
    rest = {'mz': 'mz', 'fe_cInvoke': 'mz', 'fe_cRet': 'mz', **dict(zip(names, names[1:]))}
    entry = block('fe_aEntry', 'fe_tInvoke' if fits else 'fe_tTrap')
    return [entry] + [blk[v] for v in order(rest, names[0])]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--store', type=lambda s: int(s, 0), default=0x2AB)
    ap.add_argument('--seg', type=lambda s: bytes(int(x, 0) for x in s.split(',')), default=bytes([0, 1]))
    ap.add_argument('--wide', action='store_true')
    a = ap.parse_args()
    fits = len(a.seg) <= PAGE
    bl = blocks(a.store, fits, a.wide)
    rows = [(1, ARG << 32, 0)] + [(0, 0, 0)] * 5 + [(0, 'mz', 'mz')] * 2 + [(1, BUDGET, 0)]
    heap = (0, PAGE, (a.seg if fits else b'') + bytes(PAGE - (len(a.seg) if fits else 0)))
    img, n = emit4.image(bl, {h: h for h in range(emit4.NT)}, None, [heap], K, rows, (1, 0, 0, 0))
    Path(a.out).write_bytes(img)
    extent = emit4.BASE + len(img)
    assert extent < 2 ** 31
    print(f'{len(bl)} blocks: {" ".join(v for v, _, _ in bl)}')
    print(f'{n} slots, {len(img)} octets, extent {extent:#x}')


if __name__ == '__main__':
    main()
