"""Generate x/xsGen.mm1: `bk_blockOk` of every block of `xc_L` (copied as `xs_L`), node by node.

Usage: python3 -I gen/xsgen.py x/xsGen.mm1 [J ...]   (blocks to emit, default all)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
R323 = HERE.parent
sys.path.insert(0, str(HERE))
import mmterm  # noqa: E402

FE = R323.parent / 'R3.1.1' / 'fe' / 'defs.mm1'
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
BUSE = {}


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


def dtables(prog):
    m = re.search(r'def xc_D \(BT: class\): class = \$(.*?)\$;', prog, re.S)
    d = mmterm.parse(m[1].replace('xc_', 'xs_'))
    assert d[0] == 'ir_pair'
    rest = d[2]
    P, tbl = rest[1], rest[2]
    tabs = []
    t = tbl
    while t != ('cz',):
        tabs.append(t[1])
        t = t[2]
    return d, P, tbl, tabs


def data_section(w, prog):
    d, P, tbl, tabs = dtables(prog)
    nt = len(tabs)
    H = '(BT: class) (sBT: $ ir_isSet BT $)'
    w('--| Data: the table declarations of `xs_D BT`')
    for r, tb in enumerate(tabs):
        if r == nt - 1:
            hh, rest = tb[1], tb[2]
            w(f"theorem xs_dis{r} {H}: $ ir_isSet {show(tb)} $ = (xs-pf '(ir_pairIsSet (ISS {sx(hh)}) (ir_pairIsSet (ISS {sx(rest[1])}) sBT)));")
        else:
            w(f"theorem xs_dis{r}: $ ir_isSet {show(tb)} $ = (xs-pf '(ISS {sx(tb)}));")
    w(f"theorem xs_dts{nt}: $ ir_isSet cz $ = 'ir_czIsSet;")
    for r in range(nt - 1, -1, -1):
        tail = ' '.join(f'(ir_pair {show(tabs[i])}' for i in range(r, nt)) + ' cz' + ')' * (nt - r)
        el = f'(xs_dis{r} sBT)' if r == nt - 1 else f'xs_dis{r}'
        w(f"theorem xs_dts{r} {H}: $ ir_isSet {tail} $ = '(ir_pairIsSet {el} {'xs_dts%d' % nt if r + 1 == nt else '(xs_dts%d sBT)' % (r + 1)});")
    eps = ' '.join(f'(xs_dis{r} sBT)' if r == nt - 1 else f'xs_dis{r}' for r in range(nt))
    tps = ' '.join(f'(xs_dts{r} sBT)' for r in range(nt)) + f' xs_dts{nt}'
    w(f"do {{ (def xs-Dp '(({eps}) ({tps}))) }};")
    w(f"theorem xs_dt {H}: $ bk_dt (xs_D BT) = {show(tbl)} $ = (xs-pf '(Teqtr (xi_k_bk_snd_0 (xi_snd (ISS {sx(d[1])}) "
      f"(ir_pairIsSet (ISS {sx(P)}) (xs_dts0 sBT)))) (xi_snd (ISS {sx(P)}) (xs_dts0 sBT))));")
    w(f"theorem xs_dlist {H}: $ bk_list {show(tbl)} {num(nt)} $ = (xs-pf '(LSTP ,xs-Dp {nt}));")
    w(f"theorem xs_nt {H}: $ bk_nt (xs_D BT) = {num(nt)} $ = '(Teqtr (xi_k_bk_len_0 (xs_dt sBT)) (xi_listLen (xs_dlist sBT)));")
    for r, tb in enumerate(tabs):
        hh, e, c = tb[1], tb[2][1], tb[2][2]
        sc = 'sBT' if r == nt - 1 else f'(ISS {sx(c)})'
        w(f"theorem xs_tat{r} {H}: $ bk_at (bk_dt (xs_D BT)) {num(r)} = {show(tb)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_at_0 (xs_dt sBT)) (ATP ,xs-Dp {r})));")
        w(f"theorem xs_th{r} {H}: $ bk_th (xs_D BT) {num(r)} = {show(hh)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_fst_0 (xs_tat{r} sBT)) (xi_fst (ISS {sx(hh)}) (ir_pairIsSet (ISS {sx(e)}) {sc}))));")
        w(f"theorem xs_te{r} {H}: $ bk_te (xs_D BT) {num(r)} = {show(e)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_fst_0 (Teqtr (xi_k_bk_snd_0 (xs_tat{r} sBT)) (xi_snd (ISS {sx(hh)}) "
          f"(ir_pairIsSet (ISS {sx(e)}) {sc})))) (xi_fst (ISS {sx(e)}) {sc})));")
        w(f"theorem xs_tc{r} {H}: $ bk_tc (xs_D BT) {num(r)} = {show(c)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_snd_0 (Teqtr (xi_k_bk_snd_0 (xs_tat{r} sBT)) (xi_snd (ISS {sx(hh)}) "
          f"(ir_pairIsSet (ISS {sx(e)}) {sc})))) (xi_snd (ISS {sx(e)}) {sc})));")
    w('')


def cells16(c):
    if c == ('xs_z16',):
        return [('mz',)] * 16
    assert c[0] == 'xs_c16' and len(c) == 17, c
    return list(c[1:])


def data_variant(w, prog, V):
    d, P, tbl, tabs = dtables(prog)
    nt = len(tabs)
    m = re.search(r'def xc_D' + str(V) + r': class = \$(.*?)\$;', prog, re.S)
    bt = mmterm.parse(m[1].replace('xc_', 'xs_'))[1]
    DV = f'xs_D{V}'
    w(f'--| Data `{DV}`')
    w(f"theorem xs_sBT{V}: $ ir_isSet {show(bt)} $ = (xs-pf '(ISS {sx(bt)}));")
    sBT = f'xs_sBT{V}'
    w(f"theorem xs_dk{V}: $ bk_dk {DV} = u4 $ = (xs-pf '(xi_fst (ISS (u4)) (ir_pairIsSet (ISS {sx(P)}) (xs_dts0 {sBT}))));")
    w(f"theorem xs_dp{V}: $ bk_dp {DV} = {show(P)} $ = (xs-pf '(Teqtr (xi_k_bk_fst_0 (xi_snd (ISS (u4)) "
      f"(ir_pairIsSet (ISS {sx(P)}) (xs_dts0 {sBT})))) (xi_fst (ISS {sx(P)}) (xs_dts0 {sBT}))));")
    w(f"theorem xs_nc{V}: $ bk_ncell {DV} = {num(16)} $ = '(Teqtr (ax_mp tru (bkM_pow2D (La1i xs_dk{V}))) xs_pw16);")
    pl = irlist(P)
    pels = ' '.join(sx(x) for x in pl)
    qs = []
    for i, x in enumerate(pl):
        qs.append(f"(xs_valW (mpbir (xi_k_bk_nth_0 xs_sig0) xs_sn_fe_S0_{i}) (mpbir (xi_k_bk_nth_0 xs_dp{V}) (NTH ({pels}) {i})) "
                  f"(ISS (ir_tWord (ir_w64))) (ISS {sx(x)}) (xs_vW64 (CNAT {sx(x)}) (CLT {sx(x)} {2 ** 64})))")
    PE = (f"(wex t (wex x (wa (wa (bk_nth (bk_sig xs_L (mz)) (cv i) (cv t)) (bk_nth (bk_dp ({DV})) (cv i) (cv x))) "
          f"(ir_val (word_V) (bk_prog xs_L) t x))))")
    w(f"theorem xs_ent{V}: $ A. i (word_below (bk_k xs_L mz) i -> E. t E. x ((bk_nth (bk_sig xs_L mz) i t /\\ bk_nth (bk_dp {DV}) i x) /\\ "
      f"ir_val word_V (bk_prog xs_L) t x)) $ = (xs-pf '(xs_ballK (Teqcom xs_k0) (BALL i {PE} {' '.join(qs)})));")
    tqs = []
    for r, tb in enumerate(tabs):
        e = tb[2][1]
        cells = cells16(bt if r == nt - 1 else tb[2][2])
        cels = ' '.join(sx(x) for x in cells)
        vty = ('(ax_mp (ax_mp mEqId orr) orl)' if show(e) == show(W64) else '(ax_mp (ax_mp mEqId orl) orl)' if show(e) == show(W1)
               else "(ax_mp (xs_ex1 (ISS (fe_S0)) ,(xic-w '(wceq (ir_tCode (fe_S0)) (ir_tCode (cv s))) '((s Lid))) mEqId) orr)")
        VTY = f'(mpbir (xs_vtyC (xs_te{r} {sBT})) {vty})'
        LIST = f'(mpbir (bitr (xs_listC0 (xs_tc{r} {sBT})) (xs_listC1 xs_nc{V})) (LST ({cels})))'
        ds = []
        for s2 in range(nt):
            if s2 == r:
                ds.append('(La1i mEqId)')
            else:
                ds.append(f'(ax_mp (mt (bi1i (bitr (Teqeq1 (xs_th{r} {sBT})) (Teqeq2 (xs_th{s2} {sBT})))) (IRNE {r} {s2})) absurd)')
        PS = f'(wi (wceq (bk_th ({DV}) {snum(r)}) (bk_th ({DV}) (cv s))) (wceq {snum(r)} (cv s)))'
        DIST = f"(xs_ballK (Teqcom (xs_nt {sBT})) (BALL s {PS} {' '.join(ds)}))"
        cq = []
        for i, x in enumerate(cells):
            if show(e) == show(W64):
                val = f'(xs_vW64 (CNAT {sx(x)}) (CLT {sx(x)} {2 ** 64}))'
            elif show(e) == show(W1):
                val = f'(xs_vW1 (CNAT {sx(x)}) (CLT {sx(x)} 2))'
            else:
                assert show(x) == 'mz', x
                val = 'xs_vEnd'
            w(f"theorem xs_ce{V}_{r}_{i}: $ E. x E. t ((bk_nth (bk_tc {DV} {num(r)}) {num(i)} x /\\ t = bk_te {DV} {num(r)}) /\\ "
              f"ir_val word_V (bk_prog xs_L) t x) $ = (xs-pf '(xs_cellV (mpbir (xi_k_bk_nth_0 (xs_tc{r} {sBT})) (NTH ({cels}) {i})) "
              f"(ISS {sx(x)}) (ISS {sx(e)}) (xs_te{r} {sBT}) {val}));")
            cq.append(f'xs_ce{V}_{r}_{i}')
        PC = (f"(wex x (wex t (wa (wa (bk_nth (bk_tc ({DV}) {snum(r)}) (cv i) (cv x)) (wceq (cv t) (bk_te ({DV}) {snum(r)}))) "
              f"(ir_val (word_V) (bk_prog xs_L) t x))))")
        CELLS = f"(xs_ballK (Teqcom xs_nc{V}) (BALL i {PC} {' '.join(cq)}))"
        stmt = (f"(bk_valTy (bk_te {DV} {num(r)}) /\\ bk_list (bk_tc {DV} {num(r)}) (bk_ncell {DV})) /\\ "
                f"(A. s (word_below (bk_nt {DV}) s -> bk_th {DV} {num(r)} = bk_th {DV} s -> {num(r)} = s) /\\ "
                f"A. i (word_below (bk_ncell {DV}) i -> E. x E. t ((bk_nth (bk_tc {DV} {num(r)}) i x /\\ t = bk_te {DV} {num(r)}) /\\ "
                f"ir_val word_V (bk_prog xs_L) t x)))")
        s1, rest = stmt.split(' /\\ (A. s', 1)
        s2, s3 = ('(A. s' + rest).split(' /\\\nA. i', 1) if '\n' in rest else ('(A. s' + rest).split(' /\\ A. i', 1)
        s2 = s2[1:]
        s3 = 'A. i' + s3[:-1]
        w(f"theorem xs_tv{V}_{r}: $ {s1} $ = (xs-pf '(iani {VTY} {LIST}));")
        w(f"theorem xs_td{V}_{r}: $ {s2} $ = (xs-pf '{DIST});")
        w(f"theorem xs_tc{V}_{r}: $ {s3} $ = (xs-pf '{CELLS});")
        w(f"theorem xs_tb{V}_{r}: $ {stmt} $ = '(iani xs_tv{V}_{r} (iani xs_td{V}_{r} xs_tc{V}_{r}));")
        tqs.append(f'xs_tb{V}_{r}')
    PR = (f"(wa (wa (bk_valTy (bk_te ({DV}) (cv r))) (bk_list (bk_tc ({DV}) (cv r)) (bk_ncell ({DV})))) "
          f"(wa (wal s (wi (word_below (bk_nt ({DV})) s) (wi (wceq (bk_th ({DV}) (cv r)) (bk_th ({DV}) (cv s))) (wceq (cv r) (cv s))))) "
          f"(wal i (wi (word_below (bk_ncell ({DV})) i) (wex x (wex t (wa (wa (bk_nth (bk_tc ({DV}) (cv r)) (cv i) (cv x)) "
          f"(wceq (cv t) (bk_te ({DV}) (cv r)))) (ir_val (word_V) (bk_prog xs_L) t x))))))))")
    TABLES = f"(xs_ballK (Teqcom (xs_nt {sBT})) (BALL r {PR} {' '.join(tqs)}))"
    w(f"theorem xs_data{V}: $ bk_dataOk xs_L {DV} $ = (xs-pf '(iani (iani (mpbir (bNatCong xs_dk{V}) (NAT 4)) "
      f"(mpbir (word_ltCongL xs_dk{V}) (LT 4 32))) (iani (iani (iani (mpbir (bitr (xs_listC0 xs_dp{V}) (xs_listC1 xs_k0)) (LST ({pels}))) "
      f"(mt (bi1i (ordLtCongR xs_k0)) (ax_mp (LT 4 64) (ax_mp (NAT 4) xs_asym)))) xs_ent{V}) "
      f"(iani (mpbir (bitr (xs_listC0 (xs_dt {sBT})) (xs_listC1 (xs_nt {sBT}))) (xs_dlist {sBT})) {TABLES}))));")
    w(f"theorem xs_src{V} (hv: $ ir_valid (bk_prog xs_L) $): $ bk_src xs_L {DV} $ = (xs-pf '(xs_srcI (xs_Ball {sBT}) xs_data{V} hv));")
    w('')


def restype(f, S_unused=None):
    h = f[0]
    if h in ('ir_fConst1', 'ir_fEq64', 'ir_fLtU64'):
        return W1
    if h in ('ir_fConst64', 'ir_fAdd64', 'ir_fSub64'):
        return W64
    if h == 'ir_fAddr':
        return ('ir_tCode', f[2])
    if h == 'ir_fTable':
        return ('ir_tTable', ('ir_w64',), f[2])
    if h == 'ir_fGet':
        return f[1]
    raise ValueError(f)


def block_section(w, j, blk, defs, codekey, fek):
    v, s, b = blk
    S = show(s)
    k = SIGS[S]
    body = tree(mmterm.expand(b, defs, TEMPLATES))
    # nodes: (m, t) -> Node; spine length
    nodes = {}
    m, x = 0, body
    while True:
        nodes[(m, 0)] = x
        if x.kind == 'br':
            t, y = 1, x.then
            while True:
                nodes[(m, t)] = y
                if y.kind in ('jmp', 'exit'):
                    break
                assert y.kind in ('op', 'eff'), 'nested branch in a then-arm'
                t, y = t + 1, y.next
            x = x.els
        elif x.kind in ('op', 'eff'):
            x = x.next
        else:
            break
        m += 1
    nsp = m
    gl = {mm: max(t for (m2, t) in nodes if m2 == mm) + 1 for mm in range(nsp + 1)}

    def nm(p):
        return f'{j}_{p[0]}_{p[1]}'

    def succ(p):
        """continuation position(s) of node p"""
        nd = nodes[p]
        if nd.kind in ('op', 'eff'):
            return (p[0], p[1] + 1) if p[1] > 0 else (p[0] + 1, 0)
        return None

    w(f'--| Block {j}: `{show(v)}`')
    # defs bottom-up
    done = set()

    def emit_def(p):
        if p in done:
            return
        nd = nodes[p]
        if nd.kind in ('op', 'eff'):
            q = succ(p)
            emit_def(q)
            hd = 'ir_op' if nd.kind == 'op' else 'ir_eff'
            w(f'def xs_n{nm(p)}: class = $ {hd} {show(nd.f)} {show(nd.a)} xs_n{nm(q)} $;')
            w(f"theorem xs_s{nm(p)}: $ ir_isSet xs_n{nm(p)} $ = (xs-pf '(ir_pairIsSet {'ir_czIsSet' if nd.kind == 'op' else 'ir_n1IsSet'} "
              f"(ir_pairIsSet (ISS {sx(nd.f)}) (ir_pairIsSet (ISS {sx(nd.a)}) xs_s{nm(q)}))));")
        elif nd.kind == 'br':
            th, el = (p[0], 1), (p[0] + 1, 0)
            emit_def(th)
            emit_def(el)
            w(f'def xs_n{nm(p)}: class = $ ir_br {show(nd.i)} xs_n{nm(th)} xs_n{nm(el)} $;')
            w(f"theorem xs_s{nm(p)}: $ ir_isSet xs_n{nm(p)} $ = (xs-pf '(ir_pairIsSet ir_n2IsSet "
              f"(ir_pairIsSet (ISS {sx(nd.i)}) (ir_pairIsSet xs_s{nm(th)} xs_s{nm(el)}))));")
        elif nd.kind == 'jmp':
            w(f'def xs_n{nm(p)}: class = $ ir_jmp {show(nd.i)} {show(nd.a)} $;')
            w(f"theorem xs_s{nm(p)}: $ ir_isSet xs_n{nm(p)} $ = (xs-pf '(ir_pairIsSet ir_n3IsSet "
              f"(ir_pairIsSet (ISS {sx(nd.i)}) (ISS {sx(nd.a)}))));")
        else:
            w(f'def xs_n{nm(p)}: class = $ ir_exit {show(nd.i)} $;')
            w(f"theorem xs_s{nm(p)}: $ ir_isSet xs_n{nm(p)} $ = (xs-pf '(ir_pairIsSet ir_n4IsSet (ISS {sx(nd.i)})));")
        done.add(p)

    emit_def((0, 0))
    J = num(j)
    SV, SS, SB = f'(CS {fek})', f'(GS {fek})', f'(BS {fek})'
    w(f"theorem xs_sig{j}: $ bk_sig xs_L {J} = {S} $ = (xs-pf '(xs_sig {SV} {SS} {SB} xs_at{j}));")
    w(f"theorem xs_k{j}: $ bk_k xs_L {J} = {num(k)} $ = '(xs_k xs_sig{j} xs_sl_{S});")

    def node_stmt(p):
        return f'bk_node xs_L {J} {num(p[0])} {num(p[1])}'

    def sets(nd):
        """ISS of the three node components (op/eff/br)"""
        if nd.kind in ('op', 'eff'):
            return f'(ISS {sx(nd.f)})', f'(ISS {sx(nd.a)})'
        raise ValueError

    # node facts in order: spine and arms
    order = sorted(nodes, key=lambda p: (p[0], p[1]))
    for p in order:
        nd = nodes[p]
        if p == (0, 0):
            pf = f"(xi_node0 (xs_body {SV} {SS} xs_s{nm(p)} xs_at{j}) xs_s{nm(p)})"
        elif p[1] == 0:
            q = (p[0] - 1, 0)
            pn = nodes[q]
            mm = q[0]
            if pn.kind == 'br':
                pf = f"(xi_nodeSB (NAT {mm}) (SUC {mm}) (ISS {sx(pn.i)}) xs_s{nm((mm, 1))} xs_s{nm(p)} xs_d{nm(q)})"
            else:
                lem = 'xi_nodeSO' if pn.kind == 'op' else 'xi_nodeSE'
                a, bb = sets(pn)
                pf = f"({lem} (NAT {mm}) (SUC {mm}) {a} {bb} xs_s{nm(p)} xs_d{nm(q)})"
        elif p[1] == 1:
            q = (p[0], 0)
            pn = nodes[q]
            pf = f"(xi_nodeTB (NAT 0) (SUC 0) (ISS {sx(pn.i)}) xs_s{nm((p[0] + 1, 0))} xs_s{nm(p)} xs_d{nm(q)})"
        else:
            q = (p[0], p[1] - 1)
            pn = nodes[q]
            lem = 'xi_nodeTO' if pn.kind == 'op' else 'xi_nodeTE'
            a, bb = sets(pn)
            pf = f"({lem} (NAT {q[1]}) (SUC {q[1]}) {a} {bb} xs_s{nm(p)} xs_d{nm(q)})"
        w(f"theorem xs_d{nm(p)}: $ {node_stmt(p)} = xs_n{nm(p)} $ = (xs-pf '{pf});")
        # kind facts
        if nd.kind in ('op', 'eff'):
            a, bb = sets(nd)
            q = succ(p)
            K = f'xs_s{nm(q)}'
            if nd.kind == 'op':
                w(f"theorem xs_iop{nm(p)}: $ bk_isOp ({node_stmt(p)}) $ = (xs-pf '(mpbir (xi_k_bk_isOp_0 xs_d{nm(p)}) (xi_isOpI {a} {bb} {K})));")
            else:
                w(f"theorem xs_ieff{nm(p)}: $ bk_isEff ({node_stmt(p)}) $ = (xs-pf '(mpbir (xi_k_bk_isEff_0 xs_d{nm(p)}) (xi_isEffI {a} {bb} {K})));")
                w(f"theorem xs_nop{nm(p)}: $ ~ bk_isOp ({node_stmt(p)}) $ = (xs-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d{nm(p)})) (xi_nOpE {a} {bb} {K})));")
        elif nd.kind == 'br':
            sI, sT, sE = f'(ISS {sx(nd.i)})', f'xs_s{nm((p[0], 1))}', f'xs_s{nm((p[0] + 1, 0))}'
            w(f"theorem xs_ibr{nm(p)}: $ bk_isBr ({node_stmt(p)}) $ = (xs-pf '(mpbir (xi_k_bk_isBr_0 xs_d{nm(p)}) (xi_isBrI {sI} {sT} {sE})));")
            w(f"theorem xs_nop{nm(p)}: $ ~ bk_isOp ({node_stmt(p)}) $ = (xs-pf '(mt (bi1i (xi_k_bk_isOp_0 xs_d{nm(p)})) (xi_nOpB {sI} {sT} {sE})));")
        elif nd.kind == 'jmp':
            w(f"theorem xs_iend{nm(p)}: $ bk_isEnd ({node_stmt(p)}) $ = (xs-pf '(mpbir (xi_k_bk_isEnd_0 xs_d{nm(p)}) (xi_isJmpI (ISS {sx(nd.i)}) (ISS {sx(nd.a)}))));")
        else:
            w(f"theorem xs_iend{nm(p)}: $ bk_isEnd ({node_stmt(p)}) $ = (xs-pf '(mpbir (xi_k_bk_isEnd_0 xs_d{nm(p)}) (xi_isExitI (ISS {sx(nd.i)}))));")

    # environment sizes and types
    env = {}   # p -> list of entries
    params = [('param', k - 1 - pp, SIGTYPES[S][k - 1 - pp]) for pp in range(k)]

    def walk(p, cur):
        env[p] = cur
        nd = nodes[p]
        if nd.kind == 'op':
            nxt = cur + [('op', p, len(cur), restype(nd.f))]
            walk(succ(p), nxt)
        elif nd.kind == 'eff':
            walk(succ(p), cur)
        elif nd.kind == 'br':
            walk((p[0], 1), cur)
            walk((p[0] + 1, 0), cur)

    walk((0, 0), params)
    for p in order:
        nd = nodes[p]
        en = len(env[p])
        if p == (0, 0):
            pf = f"(Teqtr bkS_enStart xs_k{j})"
        elif p[1] == 0:
            q = (p[0] - 1, 0)
            pn = nodes[q]
            mm = q[0]
            if pn.kind == 'op':
                pf = (f"(Teqtr (xi_k_bk_en_2 (Teqcom (SUC {mm}))) (Teqtr (ax_mp xs_iop{nm(q)} (ax_mp (NAT {mm}) bkS_enOpS)) "
                      f"(Teqtr (Tsuceq xs_e{nm(q)}) (SUC {en - 1}))))")
            else:
                pf = (f"(Teqtr (xi_k_bk_en_2 (Teqcom (SUC {mm}))) (Teqtr (ax_mp xs_nop{nm(q)} (ax_mp (NAT {mm}) bkS_enKeepS)) "
                      f"xs_e{nm(q)}))")
        else:
            q = (p[0], p[1] - 1)
            pn = nodes[q]
            tt = q[1]
            if pn.kind == 'op':
                pf = (f"(Teqtr (xi_k_bk_en_3 (Teqcom (SUC {tt}))) (Teqtr (ax_mp xs_iop{nm(q)} (ax_mp (NAT {tt}) (ax_mp (NAT {p[0]}) bkS_enOpT))) "
                      f"(Teqtr (Tsuceq xs_e{nm(q)}) (SUC {en - 1}))))")
            else:
                pf = (f"(Teqtr (xi_k_bk_en_3 (Teqcom (SUC {tt}))) (Teqtr (ax_mp xs_nop{nm(q)} (ax_mp (NAT {tt}) (ax_mp (NAT {p[0]}) bkS_enKeepT))) "
                      f"xs_e{nm(q)}))")
        w(f"theorem xs_e{nm(p)}: $ bk_en xs_L {J} {num(p[0])} {num(p[1])} = {num(en)} $ = (xs-pf '{pf});")
        if nd.kind == 'op':
            f = nd.f
            h = f[0]
            K = f'xs_s{nm(succ(p))}'
            sA = f'(ISS {sx(nd.a)})'
            if h in ('ir_fConst1', 'ir_fConst64'):
                lem = 'xs_resC1' if h == 'ir_fConst1' else 'xs_resC64'
                pf = f"({lem} (ISS {sx(f[1])}) {sA} {K} xs_d{nm(p)})"
            elif h in ('ir_fLtU64', 'ir_fEq64', 'ir_fAdd64', 'ir_fSub64'):
                lem = {'ir_fLtU64': 'bk_typeLt', 'ir_fEq64': 'xs_resEq', 'ir_fAdd64': 'xs_resAdd', 'ir_fSub64': 'xs_resSub'}[h]
                pf = f"({lem} {sA} {K} xs_d{nm(p)})"
            elif h == 'ir_fAddr':
                pf = f"(xs_resAddr (ISS {sx(f[1])}) (ISS {sx(f[2])}) {sA} {K} xs_d{nm(p)})"
            elif h == 'ir_fTable':
                pf = f"(xs_resTab (ISS {sx(f[1])}) (ISS {sx(f[2])}) {sA} {K} xs_d{nm(p)})"
            else:
                pf = f"(xs_resGet (ISS {sx(f[1])}) {sA} {K} xs_d{nm(p)})"
            w(f"theorem xs_r{nm(p)}: $ bk_resTy ({node_stmt(p)}) {show(restype(f))} $ = (xs-pf '{pf});")

    def arg(p, xterm):
        n = idx(xterm)
        B = len(env[p])
        pp = B - 1 - n
        assert 0 <= pp < B, (j, p, n, B)
        ent = env[p][pp]
        eN = f'xs_e{nm(p)}'
        if ent[0] == 'param':
            i = ent[1]
            assert i == k - 1 - pp
            ty = (f"(xs_tyP (NAT {i}) (LT {i} {k}) xs_k{j} {eN} (Teqtr (ADD {B} {i}) (Teqcom (ADD {n} {k}))) (mpbir (xi_k_bk_nth_0 xs_sig{j}) xs_sn_{S}_{i}))")
            yty = ent[2]
        else:
            q, A, yty = ent[1], ent[2], ent[3]
            assert A == pp
            if q[1] == 0:
                ty = f"(xs_tyS (NAT {q[0]}) (LT {q[0]} {p[0]}) xs_r{nm(q)} xs_e{nm(q)} {eN} (ADD1 {A} {n}))"
            else:
                assert q[0] == p[0]
                ty = f"(xs_tyT (NAT {q[1]}) (LT {q[1]} {p[1]}) xs_r{nm(q)} xs_e{nm(q)} {eN} (ADD1 {A} {n}))"
        return f"(xs_argI (NAT {n}) (Teqcom xs_num{n}) {eN} (LT {n} {B}) {ty})", yty

    D = '(xs_D BT)'

    def tab(p):
        nd = nodes[p]
        return nd.kind == 'op' and nd.f[0] == 'ir_fTable'

    def hyp(u):
        return '(BT: class) (sBT: $ ir_isSet BT $)' if u else '(BT: class)'

    def ref(name, u):
        return f'({name} sBT)' if u else name

    guse = {mm: any(tab(p) for p in nodes if p[0] == mm) for mm in range(nsp)}
    buse = any(guse.values())
    for p in order:
        nd = nodes[p]
        en = len(env[p])
        eN = f'xs_e{nm(p)}'
        HL = f'(xs_ltFs {eN} (LT {en} {FS}))'
        if nd.kind in ('op', 'eff'):
            K = f'xs_s{nm(succ(p))}'
            f = nd.f
            h = f[0]
            args = [x for x in irlist(nd.a)]
            if nd.kind == 'eff':
                ax, _ = arg(p, args[0])
                ay, _ = arg(p, args[1])
                az, _ = arg(p, args[2])
                pf = (f"(ax_mp (xs_effSet (ISS {sx(f[1])}) (ISS {sx(args[0])}) (ISS {sx(args[1])}) (ISS {sx(args[2])}) {K} "
                      f"xs_d{nm(p)} {ax} {ay} {az}) orr)")
            elif h in ('ir_fConst1', 'ir_fConst64'):
                lem, bound = ('xs_opC1', 2) if h == 'ir_fConst1' else ('xs_opC64', 2 ** 64)
                pf = f"(ax_mp ({lem} (CNAT {sx(f[1])}) {K} xs_d{nm(p)} {HL} (CLT {sx(f[1])} {bound})) orl)"
            elif h == 'ir_fLtU64':
                ax, _ = arg(p, args[0])
                ay, _ = arg(p, args[1])
                pf = f"(ax_mp (bk_acceptLt (ISS {sx(args[0])}) (ISS {sx(args[1])}) {K} xs_d{nm(p)} {HL} {ax} {ay}) orl)"
            elif h in ('ir_fEq64', 'ir_fAdd64', 'ir_fSub64'):
                hf = {'ir_fEq64': '(ax_mp (ax_mp mEqId orl) orl)', 'ir_fAdd64': '(ax_mp (ax_mp mEqId orr) orl)',
                      'ir_fSub64': '(ax_mp mEqId orr)'}[h]
                ax, _ = arg(p, args[0])
                ay, _ = arg(p, args[1])
                pf = (f"(ax_mp (xs_opBin (ISS {sx(f)}) (ISS {sx(args[0])}) (ISS {sx(args[1])}) {K} {hf} xs_d{nm(p)} {HL} {ax} {ay}) orl)")
            elif h == 'ir_fAddr':
                j2 = codekey[CODEKEY.get(show(f[1]), show(f[1]))]
                fk2 = ([11] + list(range(1, 11)) + [12, 13, 14])[j2]
                pf = (f"(ax_mp (xs_opAddr (ISS {sx(f[1])}) (ISS {sx(f[2])}) {K} (BS {fk2}) (NAT {j2}) "
                      f"(mpbir (ordLtCongR xs_nb) (LT {j2} 14)) xs_at{j2} xs_d{nm(p)} {HL}) orl)")
            elif h == 'ir_fTable':
                r = HANDLES[f[1][0]]
                pf = (f"(ax_mp (xs_opTab (ISS {sx(f[1])}) (ISS {sx(f[2])}) {K} (NAT {r}) (mpbir (ordLtCongR (xs_nt sBT)) (LT {r} 9)) "
                      f"(xs_th{r} sBT) (xs_te{r} sBT) xs_d{nm(p)} {HL}) orl)")
            else:
                ax, _ = arg(p, args[0])
                ay, _ = arg(p, args[1])
                pf = (f"(ax_mp (xs_opGet (ISS {sx(f[1])}) (ISS {sx(args[0])}) (ISS {sx(args[1])}) {K} xs_d{nm(p)} {HL} {ax} {ay}) orl)")
            w(f"theorem xs_o{nm(p)} {hyp(tab(p))}: $ bk_midOk xs_L {D} {J} {num(p[0])} {num(p[1])} $ = (xs-pf '{pf});")
        elif nd.kind == 'exit':
            ax, _ = arg(p, nd.i)
            w(f"theorem xs_o{nm(p)}: $ bk_endOk xs_L {J} {num(p[0])} {num(p[1])} $ = "
              f"(xs-pf '(xs_endExit (ISS {sx(nd.i)}) xs_d{nm(p)} {ax} (xs_nfs1 {eN} (NAT {en}) (LT {en} {FS}))));")
        elif nd.kind == 'jmp':
            ax, xty = arg(p, nd.i)
            assert xty[0] == 'ir_tCode', xty
            Sx = show(xty[1])
            KK = SIGS[Sx]
            alist = irlist(nd.a)
            assert len(alist) == KK
            els = ' '.join(sx(x) for x in alist)
            HF = f"(xs_nfs {eN} xs_slen_{Sx} (ADD {en} {KK}) (NAT {en + KK}) (LT {en + KK} {FS}))"
            qs = []
            for t in range(KK):
                i = KK - 1 - t
                fin = 'xs_finZ'
                for u in range(t):
                    fin = f'(xs_finStep (NAT {u}) (SUC {u}) {fin})'
                at, aty = arg(p, alist[t])
                assert show(aty) == show(SIGTYPES[Sx][i]), (j, p, t, aty)
                w(f"theorem xs_q{nm(p)}_{t}: $ xs_jP xs_L {J} {num(p[0])} {num(p[1])} {show(nd.a)} {Sx} {num(t)} $ = "
                  f"(xs-pf '(xs_jT (NAT {t}) (NAT {i}) (NAT {KK}) xs_slen_{Sx} (ADD1 {i} {t}) {fin} (ISS {sx(alist[t])}) "
                  f"(ISS {sx(SIGTYPES[Sx][i])}) (NTH ({els}) {t}) xs_sn_{Sx}_{i} {at}));")
                qs.append(f'xs_q{nm(p)}_{t}')
            P = f"(xs_jP xs_L {snum(j)} {snum(p[0])} {snum(p[1])} {sx(nd.a)} ({Sx}) (cv t))"
            HALL = f"(xs_jall (xs_ballK (Teqcom xs_slen_{Sx}) (BALL t {P} {' '.join(qs)})))"
            w(f"theorem xs_o{nm(p)}: $ bk_endOk xs_L {J} {num(p[0])} {num(p[1])} $ = "
              f"(xs-pf '(xs_endJmp (ISS {sx(nd.i)}) (ISS {sx(nd.a)}) (ISS ({Sx})) xs_d{nm(p)} {ax} "
              f"(mpbir (xs_listC1 xs_slen_{Sx}) (LST ({els}))) {HF} {HALL}));")
    # groups
    for mm in range(nsp):
        p = (mm, 0)
        nd = nodes[p]
        if nd.kind != 'br':
            w(f"theorem xs_g{j}_{mm} {hyp(guse[mm])}: $ bk_grpOk xs_L {D} {J} {num(mm)} $ = "
              f"'(xs_grpMid {ref('xs_o' + nm(p), guse[mm])});")
            continue
        g = gl[mm]
        ax, _ = arg(p, nd.i)
        sI, sT, sE = f'(ISS {sx(nd.i)})', f'xs_s{nm((mm, 1))}', f'xs_s{nm((mm + 1, 0))}'
        q1, q2 = [], []
        for t in range(1, g):
            pt = (mm, t)
            ndt = nodes[pt]
            if t == g - 1:
                q1.append(f'(La1i (ax_mp (ax_mp (SUC {t}) orl) orl))')
                q2.append(f'(La1i (ax_mp (iani (SUC {t}) xs_o{nm(pt)}) orl))')
            else:
                q1.append(f'(La1i (ax_mp (ax_mp xs_iop{nm(pt)} orr) orl))' if ndt.kind == 'op' else f'(La1i (ax_mp xs_ieff{nm(pt)} orr))')
                q2.append(f'(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC {t})) (LT {t + 1} {g})) {ref('xs_o' + nm(pt), tab(pt))}) orr))')
        G = snum(g)
        nodeT = f'(bk_node xs_L {snum(j)} {snum(mm)} (cv t))'
        P1 = f"(wi (paLT (mz) (cv t)) (or (or (wceq (ms (cv t)) {G}) (bk_isOp {nodeT})) (bk_isEff {nodeT})))"
        P2 = (f"(wi (paLT (mz) (cv t)) (or (wa (wceq (ms (cv t)) {G}) (bk_endOk xs_L {snum(j)} {snum(mm)} (cv t))) "
              f"(wa (paLT (ms (cv t)) {G}) (bk_midOk xs_L (xs_D BT) {snum(j)} {snum(mm)} (cv t)))))")
        GLEN = (f"(xs_glenI xs_ibr{nm(p)} (NAT {g}) (LT 1 {g}) (NAT {g - 1}) (SUC {g - 1}) xs_iend{nm((mm, g - 1))} "
                f"(CALL t {P1} {' '.join(q1)}))")
        w(f"theorem xs_glen{j}_{mm}: $ bk_glen xs_L {J} {num(mm)} {num(g)} $ = (xs-pf '{GLEN});")
        w(f"theorem xs_g{j}_{mm} {hyp(guse[mm])}: $ bk_grpOk xs_L {D} {J} {num(mm)} $ = (xs-pf '(xs_grpBr {sI} {sT} {sE} (NAT {g}) xs_d{nm(p)} {ax} (xs_nfs1 xs_e{nm(p)} (NAT {len(env[p])}) (LT {len(env[p])} {FS})) "
          f"xs_glen{j}_{mm} (CALL t {P2} {' '.join(q2)})));")
    # group lengths and the spine length, for the slot layout
    for mm in range(nsp + 1):
        p = (mm, 0)
        nd = nodes[p]
        if nd.kind == 'br':
            w(f"theorem xs_gl{j}_{mm}: $ bk_gl xs_L {J} {num(mm)} = {num(gl[mm])} $ = '(xi_glUniq xs_glen{j}_{mm});")
            continue
        if nd.kind in ('op', 'eff'):
            a, bb = sets(nd)
            lem = 'xi_nBrO' if nd.kind == 'op' else 'xi_nBrE'
            nbr = f"(mt (bi1i (xi_k_bk_isBr_0 xs_d{nm(p)})) ({lem} {a} {bb} xs_s{nm(succ(p))}))"
        elif nd.kind == 'jmp':
            nbr = f"(mt (bi1i (xi_k_bk_isBr_0 xs_d{nm(p)})) (xi_nBrJ (ISS {sx(nd.i)}) (ISS {sx(nd.a)})))"
        else:
            nbr = f"(mt (bi1i (xi_k_bk_isBr_0 xs_d{nm(p)})) (xi_nBrX (ISS {sx(nd.i)})))"
        w(f"theorem xs_gl{j}_{mm}: $ bk_gl xs_L {J} {num(mm)} = {num(1)} $ = (xs-pf '(xi_glUniq (ax_mp (iani {nbr} mEqId) orl)));")
    # chain, groups, block
    qs = []
    for mm in range(nsp):
        nd = nodes[(mm, 0)]
        p = nm((mm, 0))
        qs.append({'op': f'(ax_mp (ax_mp xs_iop{p} orl) orl)', 'eff': f'(ax_mp (ax_mp xs_ieff{p} orr) orl)',
                   'br': f'(ax_mp xs_ibr{p} orr)'}[nd.kind])
    nodeI = f'(bk_node xs_L {snum(j)} (cv i) (mz))'
    P = f'(or (or (bk_isOp {nodeI}) (bk_isEff {nodeI})) (bk_isBr {nodeI}))'
    w(f"theorem xs_ch{j}: $ bk_chain xs_L {J} {num(nsp)} $ = (xs-pf '(iani (NAT {nsp}) (iani xs_iend{nm((nsp, 0))} "
      f"(BALL i {P} {' '.join(qs)}))));")
    w(f"theorem xs_nsp{j}: $ bk_n xs_L {J} = {num(nsp)} $ = '(xi_nUniq xs_ch{j});")
    gs = ' '.join(ref(f'xs_g{j}_{mm}', guse[mm]) for mm in range(nsp))
    w(f"theorem xs_G{j} {hyp(buse)}: $ A. m (word_below {num(nsp)} m -> bk_grpOk xs_L {D} {J} m) $ = "
      f"(xs-pf '(BALL m (bk_grpOk xs_L (xs_D BT) {snum(j)} (cv m)) {gs}));")
    BUSE[j] = buse
    w(f"theorem xs_B{j} {hyp(buse)}: $ bk_blockOk xs_L {D} {J} $ = (xs-pf '(xs_blockOkI {SV} {SS} "
      f"xs_s{nm((0, 0))} xs_at{j} xs_sl_{S} xs_sok_{S} xs_ch{j} xs_o{nm((nsp, 0))} {ref(f'xs_G{j}', buse)}));")
    w('')


def top_section(w, blocks, fe_idx):
    n = len(blocks)
    w('--| The program: every block supported, distinct code values, the class of the blocks')
    bts = ' '.join(f'(xs_B{j} sBT)' if BUSE[j] else f'xs_B{j}' for j in range(n))
    w(f"theorem xs_Ball (BT: class) (sBT: $ ir_isSet BT $): $ A. j (word_below (bk_nb xs_L) j -> bk_blockOk xs_L (xs_D BT) j) $ = "
      f"(xs-pf '(xs_ballK (Teqcom xs_nb) (BALL j (bk_blockOk xs_L (xs_D BT) (cv j)) {bts})));")
    for j, (v, s, b) in enumerate(blocks):
        k = fe_idx[j]
        w(f"theorem xs_bv{j}: $ bk_bv xs_L {num(j)} = {show(v)} $ = (xs-pf '(xs_bv (CS {k}) (GS {k}) (BS {k}) xs_at{j}));")
        w(f"theorem xs_nth{j}: $ bk_nth xs_L {num(j)} (ir_block {show(v)} {show(s)} {show(b)}) $ = (xs-pf '(NTHP ,xs-Lp {j}));")
    for i in range(n):
        qs = []
        for j in range(n):
            if i == j:
                qs.append('(La1i mEqId)')
            else:
                qs.append(f'(ax_mp (mt (bi1i (bitr (Teqeq1 xs_bv{i}) (Teqeq2 xs_bv{j}))) (FDNE {fe_idx[i]} {fe_idx[j]})) absurd)')
        P = f'(wi (wceq (bk_bv xs_L {snum(i)}) (bk_bv xs_L (cv j))) (wceq {snum(i)} (cv j)))'
        w(f"theorem xs_inj{i}: $ A. j (word_below (bk_nb xs_L) j -> bk_bv xs_L {num(i)} = bk_bv xs_L j -> {num(i)} = j) $ = "
          f"(xs-pf '(xs_ballK (Teqcom xs_nb) (BALL j {P} {' '.join(qs)})));")
    P = '(wal j (wi (word_below (bk_nb xs_L) j) (wi (wceq (bk_bv xs_L (cv i)) (bk_bv xs_L (cv j))) (wceq (cv i) (cv j)))))'
    w(f"theorem xs_injAll: $ A. i A. j (word_below (bk_nb xs_L) i -> word_below (bk_nb xs_L) j -> bk_bv xs_L i = bk_bv xs_L j -> i = j) $ = "
      f"(xs-pf '(xs_al2 (xs_ballK (Teqcom xs_nb) (BALL i {P} {' '.join(f'xs_inj{i}' for i in range(n))}))));")
    # bk_prog xs_L = fe_xProg
    PJ = '(wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv b))))'
    fwd = []
    for j in range(n):
        fwd.append(f"(sylc xi_nthFun Lid (La1i xs_nth{j}))")
    inv = {fe_idx[j]: j for j in range(n)}
    bwd = []
    for p in range(1, n + 1):
        j = inv[p]
        B = '(ir_block ' + ' '.join(sx(x) for x in blocks[j]) + ')'
        closed = (f"(xs_exN (NAT {j}) (iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR xs_nb) (LT {j} 14))))) "
                  f"(XTR (bk_nth xs_L (cv j) {B}) j anr xs_nth{j})))")
        bwd.append(f"(exp (XTR {PJ} b anr {closed}))")
    w("do { (def xs-fdisj (nth 2 (xs-dbody 'fe_xProg))) };")
    w(f"theorem xs_progIn (b: set): $ (E. j (word_below (bk_nb xs_L) j /\\ bk_nth xs_L j b)) <-> b ec. fe_xProg $ = "
      f"(xs-pf '(bitr4 (ibii (!! eex j (Lmpd anr (Lsyl (ax_mp (xs_ballK (Teqcom xs_nb) (BALL j (wi (bk_nth xs_L (cv j) (cv b)) ,xs-fdisj) "
      f"{' '.join(f'(Lsyl (FINJ {fe_idx[j]}) {fwd[j]})' for j in range(n))})) eal) anl))) (FORD {' '.join(bwd)})) (FMEM)));")
    PX = '(wex j (wa (word_below (bk_nb xs_L) j) (bk_nth xs_L (cv j) (cv x))))'
    w(f"theorem xs_prog: $ bk_prog xs_L = fe_xProg $ = "
      f"(xs-pf '(ax_gen (bitr (clabE (Lsyl ,(xic-w '{PX} '((x Lid))) (bi2i mSetEq))) xs_progIn)));")
    w("theorem xs_hasC (X S Xc Yc: class): $ Xc = Yc -> (fe_has Xc X S <-> fe_has Yc X S) $ = (xic-cong 'fe_has 0);")
    w("theorem xs_vEnd: $ A. t A. x (t = ir_tCode fe_S0 -> x = mz -> ir_val word_V (bk_prog xs_L) t x) $ = "
      "'(ax_mp (mpbir (xs_hasC xs_prog) fe_xhEnd) fek_vCode);")
    w(f"theorem xs_pw16: $ a64_pow2 u4 = {num(16)} $ = (xs-pf '(xs_pwV (NAT 16) (PW 4)));")
    w("theorem xs_srcI (D: class) (hb: $ A. j (word_below (bk_nb xs_L) j -> bk_blockOk xs_L D j) $) (hd: $ bk_dataOk xs_L D $)\n"
      "  (hv: $ ir_valid (bk_prog xs_L) $): $ bk_src xs_L D $ =\n"
      f"  (xs-pf '(iani (iani (mpbir (xs_listC1 xs_nb) xs_Llist) (mpbir (ordLtCongR xs_nb) (LT 0 {n}))) "
      f"(iani hb (iani (iani xs_injAll hd) hv))));")
    w('')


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
    w('import "../../R3.1.1/fe/kit.mm1";')
    w('')
    w('--| Copies of `xc_L`, `xc_D` (x/prog.mm1), definitionally equal')
    prog = (R323 / 'x' / 'prog.mm1').read_text()
    for name in ('xc_L', 'xc_c16', 'xc_z16', 'xc_D', 'xc_D8', 'xc_D7'):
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
          f"(let ([k {fe_idx[j]}]) (fresh (list 'ir_pairIsSet (fex-cs k) (list 'ir_pairIsSet (fex-gs k) (fex-bs k)))));")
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
    # data: table handles and element types
    data_section(w, prog)
    for j in range(n):
        if only is None or j in only:
            block_section(w, j, blocks[j], defs, codekey, fe_idx[j])
    if only is None:
        top_section(w, blocks, fe_idx)
        for V in (8, 7):
            data_variant(w, prog, V)
    upto = int(__import__('os').environ.get('XS_UPTO', '0'))
    if upto:
        L = L[:upto]
    out.write_text('\n'.join(L) + '\n')
    print('wrote', out, len(L), 'lines')


if __name__ == '__main__':
    main()
