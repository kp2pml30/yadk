"""Generate x/xsGen.mm1: `bk_blockOk` of every block of `xc_L` (copied as `xs_L`), node by node.

Usage: python3 -I gen.py OUT [J ...]   (blocks to emit, default all)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
R323 = HERE.parents[2]
sys.path.insert(0, str(R323 / 'gen'))
import mmterm  # noqa: E402

STAGE = R323 / 'build' / 'stage'
FE = STAGE / 'R3.1.1' / 'fe' / 'defs.mm1'
TEMPLATES = {'fe_tConst', 'fe_tGet', 'fe_tSet', 'fe_tAdd', 'fe_tSub', 'fe_tEq', 'fe_tEqz', 'fe_tBlock', 'fe_tBrIf', 'fe_tRet',
             'fe_tBr0', 'fe_tBrUp', 'fe_tEnd', 'fe_tCall', 'fe_tTrap', 'fe_tZf', 'fe_tCp', 'fe_tHRet', 'fe_tInvoke'}
IDX = {'cz': 0, **{f'ir_n{k}': k for k in range(1, 14)}, **{f'fe_i{k}': k for k in range(14, 24)}}
HANDLES = {'fe_hOS': 0, 'fe_hK': 1, 'fe_hN': 2, 'fe_hB': 3, 'fe_hF': 4, 'fe_hU': 5, 'fe_hC1': 6, 'fe_hC2': 7, 'fe_hBT': 8}
SIGS = {'fe_S0': 4, 'fe_sZf': 7, 'fe_sCp': 8}
W64 = ('ir_tWord', ('ir_w64',))
W1 = ('ir_tWord', ('ir_w1',))
CODE0 = ('ir_tCode', ('fe_S0',))
SIGTYPES = {'fe_S0': [W64] * 4, 'fe_sZf': [W64] * 6 + [CODE0], 'fe_sCp': [W64] * 7 + [CODE0]}
CODEKEY = {'fe_cRet': 'ws_xRet'}
FS = 64


def num(k):
    """binary numeral, math syntax"""
    if k == 0:
        return 'mz'
    return f"(Tb{k % 2} {num(k // 2)})" if k > 1 else '(Tb1 mz)'


def snum(k):
    """binary numeral, s-expression"""
    if k == 0:
        return '(mz)'
    return f"(Tb{k % 2} {snum(k // 2)})"


def show(e):
    return e[0] if len(e) == 1 else '(' + ' '.join([e[0]] + [show(a) for a in e[1:]]) + ')'


def sx(e):
    return '(' + ' '.join([e[0]] + [sx(a) for a in e[1:]]) + ')'


def irlist(e):
    out = []
    while e != ('cz',):
        if e[0] == 'ir_l1':
            return out + [e[1]]
        if e[0] == 'ir_l2':
            return out + [e[1], e[2]]
        if e[0] == 'ir_l3':
            return out + [e[1], e[2], e[3]]
        assert e[0] == 'ir_pair', e
        out.append(e[1])
        e = e[2]
    return out


def idx(e):
    assert len(e) == 1 and e[0] in IDX, e
    return IDX[e[0]]


def blocks_of_prog():
    text = (R323 / 'x' / 'prog.mm1').read_text()
    m = re.search(r'def xc_L: class = \$(.*?)\$;', text, re.S)
    t = mmterm.parse(m[1])
    out = []
    while t != ('cz',):
        assert t[0] == 'ir_pair', t
        b = t[1]
        assert b[0] == 'ir_block', b
        out.append(b[1:])
        t = t[2]
    return out


class Node:
    def __init__(self, kind, f=None, a=None, i=None):
        self.kind, self.f, self.a, self.i = kind, f, a, i
        self.next = None   # op/eff continuation
        self.then = None   # branch then-arm (node T = 1)
        self.els = None    # branch else (next spine node)


def tree(e):
    h = e[0]
    if h in ('ir_op', 'ir_eff'):
        n = Node('op' if h == 'ir_op' else 'eff', f=e[1], a=e[2])
        n.next = tree(e[3])
        return n
    if h == 'ir_br':
        n = Node('br', i=e[1])
        n.then, n.els = tree(e[2]), tree(e[3])
        return n
    if h == 'ir_jmp':
        return Node('jmp', i=e[1], a=e[2])
    if h == 'ir_exit':
        return Node('exit', i=e[1])
    raise ValueError(e)


def main():
    out = Path(sys.argv[1])
    only = [int(x) for x in sys.argv[2:]] or None
    defs = mmterm.load(FE)
    tdefs = {k: v for k, v in defs.items() if k in TEMPLATES}
    blocks = blocks_of_prog()
    codekey = {}
    for j, (v, s, b) in enumerate(blocks):
        codekey[show(v)] = j
    L = []
    w = L.append
    w('import "xsLib.mm1";')
    w('import "../../R3.1.1/fe/xblocks.mm1";')
    w('')
    w('--| Copies of `xc_L`, `xc_D` (x/prog.mm1), definitionally equal')
    prog = (R323 / 'x' / 'prog.mm1').read_text()
    for name in ('xc_L', 'xc_c16', 'xc_z16', 'xc_D'):
        m = re.search(r'(def ' + name + r'\b.*?\$;)', prog, re.S)
        w(m[1].replace('xc_', 'xs_'))
    w('')
    # numerals of indices
    w('--| De Bruijn indices as `bk_num` of binary numerals')
    w('theorem xs_num0: $ bk_num mz = cz $ = \'xi_numZero;')
    for k in range(1, 24):
        nm = f'ir_n{k}' if k < 14 else f'fe_i{k}'
        w(f"theorem xs_num{k}: $ bk_num {num(k)} = {nm} $ = (xs-pf '(Teqtr (xi_numCong (Teqcom (SUC {k - 1}))) "
          f"(Teqtr (xi_numSucc (NAT {k - 1})) (xi_k_ir_pair_1 xs_num{k - 1}))));")
    w('')
    # the block list
    w('--| The block list')
    n = len(blocks)
    fe_idx = [11] + list(range(1, 11)) + [12, 13, 14]
    for j, (v, s, b) in enumerate(blocks):
        w(f"theorem xs_bis{j}: $ ir_isSet (ir_block {show(v)} {show(s)} {show(b)}) $ = "
          f"(let ([k {fe_idx[j]}]) (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k))));")
    w(f"theorem xs_tis{n}: $ ir_isSet cz $ = 'ir_czIsSet;")
    for j in range(n - 1, -1, -1):
        tail = ' '.join(f"(ir_pair (ir_block {' '.join(show(x) for x in blocks[i])})" for i in range(j, n)) + ' cz' + ')' * (n - j)
        w(f"theorem xs_tis{j}: $ ir_isSet {tail} $ = '(ir_pairIsSet xs_bis{j} xs_tis{j + 1});")
    eps = ' '.join(f'xs_bis{j}' for j in range(n))
    tps = ' '.join(f'xs_tis{j}' for j in range(n + 1))
    w(f"do {{ (def xs-Lp '(({eps}) ({tps}))) }};")
    w(f"theorem xs_Llist: $ bk_list xs_L {num(n)} $ = (xs-pf '(LSTP ,xs-Lp {n}));")
    w(f"theorem xs_nb: $ bk_nb xs_L = {num(n)} $ = '(xi_listLen xs_Llist);")
    for j, (v, s, b) in enumerate(blocks):
        w(f"theorem xs_at{j}: $ bk_at xs_L {num(j)} = ir_block {show(v)} {show(s)} {show(b)} $ = (xs-pf '(ATP ,xs-Lp {j}));")
    w('')
    # signatures
    w('--| Signatures')
    for sname, tys in SIGTYPES.items():
        el = ' '.join(sx(t) for t in tys)
        w(f"do {{ (def xs-sig-{sname} '({el})) }};")
        w(f"theorem xs_sl_{sname}: $ bk_list {sname} {num(len(tys))} $ = (xs-pf '(LST ,xs-sig-{sname}));")
        w(f"theorem xs_slen_{sname}: $ bk_len {sname} = {num(len(tys))} $ = '(xi_listLen xs_sl_{sname});")
        for i, t in enumerate(tys):
            w(f"theorem xs_sn_{sname}_{i}: $ bk_nth {sname} {num(i)} {show(t)} $ = (xs-pf '(NTH ,xs-sig-{sname} {i}));")
        w(f"theorem xs_sok_{sname}: $ xs_sigOk {sname} {num(len(tys))} $ = (xs-pf '(SIGOK {sname} ,xs-sig-{sname}));")
    w('')
    out.write_text('\n'.join(L) + '\n')
    print('wrote', out, len(L), 'lines')


if __name__ == '__main__':
    main()
