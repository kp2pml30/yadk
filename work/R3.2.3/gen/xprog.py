"""R3.1.1's `fe_xProg` as Python data: (code value term, signature, body tree), in the block order of `xL`.

Body trees: ('op', F, A, K), ('eff', F, A, K), ('br', I, B, C), ('jmp', I, A), ('exit', I); de Bruijn indices and
argument lists are ints and lists of ints (first listed first), handles are ints.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import mmterm  # noqa: E402
FE = HERE.parent.parent / 'R3.1.1' / 'fe'
UNFOLD = {'fe_tConst', 'fe_tGet', 'fe_tSet', 'fe_tAdd', 'fe_tSub', 'fe_tEq', 'fe_tEqz', 'fe_tBlock', 'fe_tBrIf', 'fe_tRet',
          'fe_tBr0', 'fe_tBrUp', 'fe_tEnd', 'fe_tCall', 'fe_tTrap', 'fe_tZf', 'fe_tCp', 'fe_tHRet', 'fe_tInvoke',
          'fe_S0', 'fe_sZf', 'fe_sCp', 'fe_i14', 'fe_i15', 'fe_i16', 'fe_i17', 'fe_i18', 'fe_i19', 'fe_i20', 'fe_i21',
          'fe_i22', 'fe_i23', 'fe_hOS', 'fe_hK', 'fe_hN', 'fe_hB', 'fe_hF', 'fe_hU', 'fe_hC1', 'fe_hC2', 'fe_hBT',
          'ir_n1', 'ir_n2', 'ir_n3', 'ir_n4', 'ir_n5', 'ir_n6', 'ir_n7', 'ir_n8', 'ir_n9', 'ir_n10', 'ir_n11', 'ir_n12',
          'ir_n13', 'ir_l1', 'ir_l2', 'ir_l3'}
# Block order of `xL`: block 0 is the entry
ORDER = ['fe_aEntry', 'fe_cInvoke', 'mz', 'ws_xRet', 'ws_xBody', 'ws_xTail', 'ws_xCall', 'ws_xArm', 'ws_xCond',
         'ws_xSeven', '(fe_brCode mz ws_xSeven)', 'fe_aZf', 'fe_aCp', 'fe_aRet']


def irnum(e):
    """`ir_s` numeral (de Bruijn index, handle)"""
    n = 0
    while e[0] == 'ir_s':
        n += 1
        e = e[1]
    assert e == ('cz',), e
    return n


def irlist(e):
    out = []
    while e != ('cz',):
        assert e[0] == 'ir_pair', e
        out.append(e[1])
        e = e[2]
    return out


def show(e):
    return e[0] if len(e) == 1 else '(' + ' '.join([e[0]] + [show(a) for a in e[1:]]) + ')'


def typ(e):
    """('w', 1|64) or ('code', sig) or ('tab', elem)"""
    assert e[0] == 'ir_pair', e
    tag = irnum(e[1])
    if tag == 0:
        return ('w', {0: 1, 1: 8, 2: 64}[irnum(e[2])])
    if tag == 1:
        return ('code', tuple(typ(t) for t in irlist(e[2])))
    raise ValueError(e)


def fn(e, defs):
    """Operation or effect descriptor"""
    assert e[0] == 'ir_pair', e
    tag, arg = irnum(e[1]), e[2]
    if tag == 0:
        return ('c1', mmterm.num(arg, defs))
    if tag == 1:
        return ('c64', mmterm.num(arg, defs))
    if tag in (2, 3, 4, 11):
        return {2: 'eq', 3: 'add', 4: 'sub', 11: 'ltu'}[tag], None
    if tag == 7:
        return ('get', typ(arg))
    if tag == 8:
        return ('addr', show(arg[1]), typ(('ir_pair', ('ir_s', ('cz',), ('cz',)), arg[2])))
    if tag == 10:
        return ('tab', irnum(arg[1]), typ(arg[2]))
    raise ValueError(e)


def body(e, defs, eff=False):
    assert e[0] == 'ir_pair', e
    tag, rest = irnum(e[1]), e[2]
    if tag in (0, 1):
        f, rest2 = rest[1], rest[2]
        a, k = rest2[1], rest2[2]
        if tag == 1:
            assert f[0] == 'ir_pair' and irnum(f[1]) == 1, f
            f = ('set', typ(f[2]))
        else:
            f = fn(f, defs)
        return ('op' if tag == 0 else 'eff', f, [irnum(x) for x in irlist(a)], body(k, defs))
    if tag == 2:
        i, rest2 = rest[1], rest[2]
        return ('br', irnum(i), body(rest2[1], defs), body(rest2[2], defs))
    if tag == 3:
        return ('jmp', irnum(rest[1]), [irnum(x) for x in irlist(rest[2])])
    if tag == 4:
        return ('exit', irnum(rest))
    raise ValueError(e)


def blocks():
    defs = mmterm.load(*(FE.parent / 'stage' / 'R2.3.2b' / 'yair' / f for f in ('irDefs.mm1',)), FE / 'defs.mm1',
                       FE.parent / 'stage' / 'R2.2-zf.1b' / 'example' / 'program.mm1')
    text = (FE / 'xprog.mm1').read_text()
    src = text[text.index('b |') + 3:text.rindex('}')]
    out = {}
    for piece in src.split('\\/'):
        piece = piece.strip()
        assert piece.startswith('b = ir_block '), piece
        t = mmterm.parse(piece[len('b = '):])
        assert t[0] == 'ir_block' and len(t) == 4, t
        v, s, b = t[1:]
        e = mmterm.expand(('ir_block', v, s, b), defs, UNFOLD | {'ir_block', 'ir_op', 'ir_eff', 'ir_br', 'ir_jmp',
                                                                    'ir_exit', 'ir_fConst1', 'ir_fConst64', 'ir_fEq64',
                                                                    'ir_fAdd64', 'ir_fSub64', 'ir_fLtU64', 'ir_fGet', 'ir_fAddr',
                                                                    'ir_fTable', 'ir_eSet', 'ir_tWord', 'ir_tCode',
                                                                    'ir_w1', 'ir_w64', 'ir_w8'})
        # ir_block v S B = ir_pair v (ir_pair S B)
        sig = e[2][1]
        out[show(v)] = (show(v), [typ(x) for x in irlist(sig)], body(e[2][2], defs))
    assert sorted(out) == sorted(ORDER), sorted(out)
    return [out[k] for k in ORDER]


if __name__ == '__main__':
    for v, sig, b in blocks():
        print(v, sig)
        print('  ', b)
