"""Generate tmplGen.mm1: `bk_blockOk` of every frontend template shape, once per shape, for any list, data and index.

Each shape is a template applied to parameter variables. The hypothesis-form theorem `tm<S>_B` assumes the block at
`J` of `L` is the template (`ha`), `ir_isSet` of the parameters, `tm_lit` of the literal parameters, `tm_look` of every
code value it takes the address of, and `r34_decls D`. The exported `r34_tOk<S>` states the same in implication form;
it applies `tm<S>_B` at `ws_if psi C C0`, defaults `C0` a two-to-four block list, `mz` and `tm_Dw` that satisfy every
hypothesis outright. The node-by-node proof follows R3.2.3 `gen/xsgen.py`.

Usage: python3 -I tmplgen.py tmplGen.mm1 [shape ...]   (shapes to emit, default all)
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'R3.2.3' / 'gen'))
import mmterm  # noqa: E402

FE = HERE.parent / 'R3.1.2' / 'fe' / 'defs.mm1'
TEMPLATES = {'fe_tConst', 'fe_tGet', 'fe_tSet', 'fe_tAdd', 'fe_tSub', 'fe_tEq', 'fe_tEqz', 'fe_tBlock', 'fe_tBrIf', 'fe_tRet',
             'fe_tBr0', 'fe_tBrUp', 'fe_tEnd', 'fe_tCall', 'fe_tTrap', 'fe_tZf', 'fe_tCp', 'fe_tHRet', 'fe_tInvoke'}
IDX = {'cz': 0, **{f'ir_n{k}': k for k in range(1, 14)}, **{f'fe_i{k}': k for k in range(14, 24)}}
HANDLES = {'fe_hOS': 'OS', 'fe_hK': 'K', 'fe_hN': 'N', 'fe_hB': 'B', 'fe_hF': 'F', 'fe_hU': 'U', 'fe_hC1': 'C1',
           'fe_hC2': 'C2', 'fe_hBT': 'BT'}
DECLS = [('fe_hOS', 'W64'), ('fe_hK', 'W64'), ('fe_hN', 'W64'), ('fe_hB', 'W64'), ('fe_hF', 'W64'), ('fe_hU', 'W64'),
         ('fe_hC1', 'CODE0'), ('fe_hC2', 'CODE0'), ('fe_hBT', 'W64')]
SIGS = {'fe_S0': 4, 'fe_sZf': 7, 'fe_sCp': 8}
W64 = ('ir_tWord', ('ir_w64',))
W1 = ('ir_tWord', ('ir_w1',))
CODE0 = ('ir_tCode', ('fe_S0',))
TYS = {'W64': W64, 'W1': W1, 'CODE0': CODE0}
SIGTYPES = {'fe_S0': [W64] * 4, 'fe_sZf': [W64] * 6 + [CODE0], 'fe_sCp': [W64] * 7 + [CODE0]}
FS = 64
W = 2 ** 64
# shape: (name, template, its parameters, literal parameters, signature)
SHAPES = [
    ('End', 'fe_tEnd', [], [], 'fe_S0'),
    ('Const', 'fe_tConst', ['X', 'R'], ['X'], 'fe_S0'),
    ('Add', 'fe_tAdd', ['R'], [], 'fe_S0'),
    ('Sub', 'fe_tSub', ['R'], [], 'fe_S0'),
    ('Eq', 'fe_tEq', [('u100000000',), 'R'], [], 'fe_S0'),
    ('Eqz', 'fe_tEqz', [('u100000000',), 'R'], [], 'fe_S0'),
    ('Get', 'fe_tGet', ['I', 'R'], ['I'], 'fe_S0'),
    ('Set', 'fe_tSet', ['I', 'R'], ['I'], 'fe_S0'),
    ('Block', 'fe_tBlock', ['Kd', 'N', 'Bd', 'R'], ['Kd', 'N'], 'fe_S0'),
    ('Br0', 'fe_tBr0', [], [], 'fe_S0'),
    ('BrUp', 'fe_tBrUp', ['Br'], [], 'fe_S0'),
    ('BrIf', 'fe_tBrIf', ['R', 'Br'], [], 'fe_S0'),
    ('Call', 'fe_tCall', ['Np', 'Nl', 'Nr', 'Cc', 'Bd', 'R'], ['Np', 'Nl', 'Nr', 'Cc'], 'fe_S0'),
    ('Ret', 'fe_tRet', [], [], 'fe_S0'),
    ('Trap', 'fe_tTrap', [], [], 'fe_S0'),
    ('Zf', 'fe_tZf', [], [], 'fe_sZf'),
    ('Cp', 'fe_tCp', [], [], 'fe_sCp'),
    ('HRet', 'fe_tHRet', [], [], 'fe_S0'),
    ('Invoke', 'fe_tInvoke', [], [], 'fe_S0'),
]
ORDER = ['L', 'D', 'J', 'V', 'X', 'I', 'Kd', 'N', 'Np', 'Nl', 'Nr', 'Cc', 'Bd', 'R', 'Br']
VARS = set(ORDER)


def num(k):
    if k == 0:
        return 'mz'
    return f"(Tb{k % 2} {num(k // 2)})" if k > 1 else '(Tb1 mz)'


def snum(k):
    if k == 0:
        return '(mz)'
    return f"(Tb{k % 2} {snum(k // 2)})"


def show(e):
    return e[0] if len(e) == 1 else '(' + ' '.join([e[0]] + [show(a) for a in e[1:]]) + ')'


def sx(e):
    if len(e) == 1 and e[0] in VARS:
        return e[0]
    return '(' + ' '.join([e[0]] + [sx(a) for a in e[1:]]) + ')'


def atoms(e):
    if len(e) == 1:
        return {e[0]} & VARS
    return set().union(*(atoms(a) for a in e[1:]))


def irlist(e):
    out = []
    while e != ('cz',):
        assert e[0] == 'ir_pair', e
        out.append(e[1])
        e = e[2]
    return out


def idx(e):
    assert len(e) == 1 and e[0] in IDX, e
    return IDX[e[0]]


def proj(n, i):
    if n == 1:
        return 'Lid'
    return 'anr' if i == n else f'(Lsyl {proj(n - 1, i)} anl)'


class Node:
    def __init__(self, kind, f=None, a=None, i=None):
        self.kind, self.f, self.a, self.i = kind, f, a, i
        self.next = self.then = self.els = None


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


def restype(f):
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


class Gen:
    """Theorems with tracked hypotheses: `hyp(h)` uses hypothesis `h` of the shape, `ref(t)` applies theorem `t` to
    its own hypotheses (or to `sub[h]` in place of `h`)"""

    def __init__(self):
        self.out = []
        self.hyps = {}      # theorem -> list of hypothesis names
        self.cur = None
        self.H = {}         # hypothesis name -> (statement, vars)

    def w(self, s):
        self.out.append(s)

    def hyp(self, h):
        self.cur.add(h)
        return h

    def ref(self, t, **sub):
        args = []
        for h in self.hyps.get(t, []):
            if h in sub:
                args.append(sub[h])
            else:
                self.cur.add(h)
                args.append(h)
        return f'({t} {" ".join(args)})' if args else t

    def iss(self, e):
        for a in atoms(e):
            self.cur.add('s' + a)
        return f",(tm-is '{sx(e)})"

    def thm(self, name, stmt, build, pub=False, xs=True):
        self.cur = set()
        pf = build()
        hs = [h for h in self.horder if h in self.cur]
        self.hyps[name] = hs
        vs = set()
        for h in hs:
            vs |= self.H[h][1]
        toks = set(stmt.replace('(', ' ').replace(')', ' ').split())
        vs |= toks & VARS
        binders = ''
        cv = [v for v in ORDER if v in vs]
        if cv:
            binders += ' (' + ' '.join(cv) + ': class)'
        for h in hs:
            binders += f' ({h}: $ {self.H[h][0]} $)'
        body = f"(xs-pf '{pf})" if xs is True else f"'{pf}" if xs == 'q' else pf
        self.w(f"{'pub ' if pub else ''}theorem {name}{binders}: $ {stmt} $ = {body};")
        self.cur = None


def header(g):
    w = g.w
    w('import "tmplLib.mm1";')
    w('')
    w('--| De Bruijn indices as `bk_num` of binary numerals')
    w("theorem tm_num0: $ bk_num mz = cz $ = 'xi_numZero;")
    for k in range(1, 24):
        nm = f'ir_n{k}' if k < 14 else f'fe_i{k}'
        w(f"theorem tm_num{k}: $ bk_num {num(k)} = {nm} $ = (xs-pf '(Teqtr (xi_numCong (Teqcom (SUC {k - 1}))) "
          f"(Teqtr (xi_numSucc (NAT {k - 1})) (xi_k_ir_pair_1 tm_num{k - 1}))));")
    w('--| Signatures')
    for sname, tys in SIGTYPES.items():
        el = ' '.join(sx(t) for t in tys)
        w(f"do {{ (def tm-sig-{sname} '({el})) }};")
        w(f"theorem tm_sl_{sname}: $ bk_list {sname} {num(len(tys))} $ = (xs-pf '(LST ,tm-sig-{sname}));")
        w(f"theorem tm_slen_{sname}: $ bk_len {sname} = {num(len(tys))} $ = '(xi_listLen tm_sl_{sname});")
        for i, t in enumerate(tys):
            w(f"theorem tm_sn_{sname}_{i}: $ bk_nth {sname} {num(i)} {show(t)} $ = (xs-pf '(NTH ,tm-sig-{sname} {i}));")
        w(f"theorem tm_sok_{sname}: $ xs_sigOk {sname} {num(len(tys))} $ = (xs-pf '(SIGOK {sname} ,tm-sig-{sname}));")
    # default data: the 9 declarations with no cells
    w('--| Default data: the 9 declarations, no cells')
    tabs = [('ir_pair', (h,), ('ir_pair', TYS[t], ('cz',))) for h, t in DECLS]
    tbl = ('cz',)
    for tb in reversed(tabs):
        tbl = ('ir_pair', tb, tbl)
    w(f'def tm_Dw: class = $ ir_pair mz (ir_pair cz {show(tbl)}) $;')
    nt = len(tabs)
    els = ' '.join(f'(ISS {sx(tb)})' for tb in tabs)
    tails = []
    t = ('cz',)
    tl = [t]
    for tb in reversed(tabs):
        t = ('ir_pair', tb, t)
        tl.append(t)
    tails = ' '.join(f'(ISS {sx(x)})' for x in reversed(tl))
    w(f"do {{ (def tm-Dp '(({els}) ({tails}))) }};")
    w(f"theorem tm_dt: $ bk_dt tm_Dw = {show(tbl)} $ = (xs-pf '(Teqtr (xi_k_bk_snd_0 (xi_snd (ISS (mz)) "
      f"(ISS (ir_pair (cz) {sx(tbl)})))) (xi_snd (ISS (cz)) (ISS {sx(tbl)}))));")
    w(f"theorem tm_dlist: $ bk_list {show(tbl)} {num(nt)} $ = (xs-pf '(LSTP ,tm-Dp {nt}));")
    w(f"theorem tm_nt: $ bk_nt tm_Dw = {num(nt)} $ = '(Teqtr (xi_k_bk_len_0 tm_dt) (xi_listLen tm_dlist));")
    ds = []
    for r, tb in enumerate(tabs):
        hh, e = tb[1], tb[2][1]
        w(f"theorem tm_tat{r}: $ bk_at (bk_dt tm_Dw) {num(r)} = {show(tb)} $ = (xs-pf '(Teqtr (xi_k_bk_at_0 tm_dt) (ATP ,tm-Dp {r})));")
        w(f"theorem tm_th{r}: $ bk_th tm_Dw {num(r)} = {show(hh)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_fst_0 tm_tat{r}) (xi_fst (ISS {sx(hh)}) (ISS {sx(tb[2])}))));")
        w(f"theorem tm_te{r}: $ bk_te tm_Dw {num(r)} = {show(e)} $ = "
          f"(xs-pf '(Teqtr (xi_k_bk_fst_0 (Teqtr (xi_k_bk_snd_0 tm_tat{r}) (xi_snd (ISS {sx(hh)}) (ISS {sx(tb[2])})))) "
          f"(xi_fst (ISS {sx(e)}) (ISS (cz)))));")
        w(f"theorem tm_wd{r}: $ tm_decl tm_Dw {show(hh)} {show(e)} $ = (xs-pf '(xs_exN (NAT {r}) (iand (iand anl "
          f"(mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR tm_nt) (LT {r} {nt}))))) "
          f"(iand (mEqTrd ,(xic-c '(bk_th tm_Dw (cv r)) '((r anr))) (La1i tm_th{r})) "
          f"(mEqTrd ,(xic-c '(bk_te tm_Dw (cv r)) '((r anr))) (La1i tm_te{r}))))));")
        ds.append(f'tm_wd{r}')
    acc = ds[0]
    for d in ds[1:]:
        acc = f'(iani {acc} {d})'
    w(f"theorem tm_declsDw: $ r34_decls tm_Dw $ = '{acc};")
    w('')


def shape(g, S, tname, params, lits, sig, defs):
    w = g.w
    P = f'tm{S}'
    k = SIGS[sig]
    targs = [(p,) if isinstance(p, str) else p for p in params]
    vparams = [p for p in params if isinstance(p, str)]
    tcall = (tname, *targs) if targs else (tname,)
    body = tree(mmterm.expand(tcall, defs, TEMPLATES))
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
                assert y.kind in ('op', 'eff')
                t, y = t + 1, y.next
            x = x.els
        elif x.kind in ('op', 'eff'):
            x = x.next
        else:
            break
        m += 1
    nsp = m
    gl = {mm: max(t for (m2, t) in nodes if m2 == mm) + 1 for mm in range(nsp + 1)}
    # address targets and tables
    targets, tables = [], []
    for nd in nodes.values():
        if nd.kind == 'op' and nd.f[0] == 'ir_fAddr' and (nd.f[1], nd.f[2]) not in targets:
            targets.append((nd.f[1], nd.f[2]))
        if nd.kind == 'op' and nd.f[0] == 'ir_fTable':
            tables.append(nd.f[1][0])
    kname = {t: f'k{i}' for i, t in enumerate(targets)}
    BLK = f'ir_block V {sig} {show(tcall)}'
    g.H = {'sV': ('ir_isSet V', {'V'})}
    for p in vparams:
        g.H['s' + p] = (f'ir_isSet {p}', {p})
    g.H['ha'] = (f'bk_at L J = {BLK}', {'L', 'J', 'V', *vparams})
    for p in lits:
        g.H['t' + p] = (f'tm_lit {p}', {p})
    for t in targets:
        g.H[kname[t]] = (f'tm_look L {show(t[0])} {show(t[1])}', {'L'} | atoms(t[0]))
    g.H['hd'] = ('r34_decls D', {'D'})
    g.horder = ['sV'] + ['s' + p for p in vparams] + ['ha'] + ['t' + p for p in lits] + [kname[t] for t in targets] + ['hd']

    def nm(p):
        return f'{p[0]}_{p[1]}'

    def succ(p):
        nd = nodes[p]
        if nd.kind in ('op', 'eff'):
            return (p[0], p[1] + 1) if p[1] > 0 else (p[0] + 1, 0)
        return None

    w(f'--| Shape `{show(tcall)}`')
    done = set()
    nargs = {}

    def napp(p):
        a = nargs[p]
        return f'({P}_n{nm(p)} {" ".join(a)})' if a else f'{P}_n{nm(p)}'

    def emit_def(p):
        if p in done:
            return
        nd = nodes[p]
        kids = []
        if nd.kind in ('op', 'eff'):
            kids = [succ(p)]
        elif nd.kind == 'br':
            kids = [(p[0], 1), (p[0] + 1, 0)]
        for q in kids:
            emit_def(q)
        own = set()
        if nd.kind in ('op', 'eff'):
            own = atoms(nd.f) | atoms(nd.a)
        else:
            own = atoms(nd.i) | (atoms(nd.a) if nd.kind == 'jmp' else set())
        for q in kids:
            own |= set(nargs[q])
        nargs[p] = [v for v in ORDER if v in own]
        bnd = f" ({' '.join(nargs[p])}: class)" if nargs[p] else ''
        if nd.kind in ('op', 'eff'):
            q = kids[0]
            hd = 'ir_op' if nd.kind == 'op' else 'ir_eff'
            w(f'local def {P}_n{nm(p)}{bnd}: class = $ {hd} {show(nd.f)} {show(nd.a)} {napp(q)} $;')
            g.thm(f'{P}_s{nm(p)}', f'ir_isSet {napp(p)}', lambda: (
                f"(ir_pairIsSet {'ir_czIsSet' if nd.kind == 'op' else 'ir_n1IsSet'} "
                f"(ir_pairIsSet {g.iss(nd.f)} (ir_pairIsSet {g.iss(nd.a)} {g.ref(f'{P}_s{nm(q)}')})))"))
        elif nd.kind == 'br':
            th, el = kids
            w(f'local def {P}_n{nm(p)}{bnd}: class = $ ir_br {show(nd.i)} {napp(th)} {napp(el)} $;')
            g.thm(f'{P}_s{nm(p)}', f'ir_isSet {napp(p)}', lambda: (
                f"(ir_pairIsSet ir_n2IsSet (ir_pairIsSet {g.iss(nd.i)} (ir_pairIsSet {g.ref(f'{P}_s{nm(th)}')} "
                f"{g.ref(f'{P}_s{nm(el)}')})))"))
        elif nd.kind == 'jmp':
            w(f'local def {P}_n{nm(p)}{bnd}: class = $ ir_jmp {show(nd.i)} {show(nd.a)} $;')
            g.thm(f'{P}_s{nm(p)}', f'ir_isSet {napp(p)}', lambda: (
                f"(ir_pairIsSet ir_n3IsSet (ir_pairIsSet {g.iss(nd.i)} {g.iss(nd.a)}))"))
        else:
            w(f'local def {P}_n{nm(p)}{bnd}: class = $ ir_exit {show(nd.i)} $;')
            g.thm(f'{P}_s{nm(p)}', f'ir_isSet {napp(p)}', lambda: f"(ir_pairIsSet ir_n4IsSet {g.iss(nd.i)})")
        done.add(p)

    emit_def((0, 0))
    SS = f'(ISS {sig})'

    def sb():
        return f"{g.hyp('sV')} {SS} {g.ref(f'{P}_s0_0')} {g.hyp('ha')}"

    g.thm(f'{P}_sig', f'bk_sig L J = {sig}', lambda: f"(xs_sig {sb()})")
    g.thm(f'{P}_k', f'bk_k L J = {num(k)}', lambda: f"(xs_k {g.ref(f'{P}_sig')} tm_sl_{sig})")

    def node_stmt(p):
        return f'bk_node L J {num(p[0])} {num(p[1])}'

    def sets(nd):
        return g.iss(nd.f), g.iss(nd.a)

    def s_(p):
        return g.ref(f'{P}_s{nm(p)}')

    def d_(p):
        return g.ref(f'{P}_d{nm(p)}')

    order = sorted(nodes)
    for p in order:
        nd = nodes[p]

        def bd(p=p):
            if p == (0, 0):
                return f"(xi_node0 (xs_body {sb()}) {s_(p)})"
            if p[1] == 0:
                q = (p[0] - 1, 0)
                pn = nodes[q]
                mm = q[0]
                if pn.kind == 'br':
                    return f"(xi_nodeSB (NAT {mm}) (SUC {mm}) {g.iss(pn.i)} {s_((mm, 1))} {s_(p)} {d_(q)})"
                lem = 'xi_nodeSO' if pn.kind == 'op' else 'xi_nodeSE'
                a, bb = sets(pn)
                return f"({lem} (NAT {mm}) (SUC {mm}) {a} {bb} {s_(p)} {d_(q)})"
            if p[1] == 1:
                q = (p[0], 0)
                pn = nodes[q]
                return f"(xi_nodeTB (NAT 0) (SUC 0) {g.iss(pn.i)} {s_((p[0] + 1, 0))} {s_(p)} {d_(q)})"
            q = (p[0], p[1] - 1)
            pn = nodes[q]
            lem = 'xi_nodeTO' if pn.kind == 'op' else 'xi_nodeTE'
            a, bb = sets(pn)
            return f"({lem} (NAT {q[1]}) (SUC {q[1]}) {a} {bb} {s_(p)} {d_(q)})"
        g.thm(f'{P}_d{nm(p)}', f'{node_stmt(p)} = {napp(p)}', bd)
        if nd.kind in ('op', 'eff'):
            K = lambda p=p: s_(succ(p))  # noqa: E731
            if nd.kind == 'op':
                g.thm(f'{P}_iop{nm(p)}', f'bk_isOp ({node_stmt(p)})', lambda p=p, nd=nd, K=K: (
                    f"(mpbir (xi_k_bk_isOp_0 {d_(p)}) (xi_isOpI {g.iss(nd.f)} {g.iss(nd.a)} {K()}))"))
            else:
                g.thm(f'{P}_ieff{nm(p)}', f'bk_isEff ({node_stmt(p)})', lambda p=p, nd=nd, K=K: (
                    f"(mpbir (xi_k_bk_isEff_0 {d_(p)}) (xi_isEffI {g.iss(nd.f)} {g.iss(nd.a)} {K()}))"))
                g.thm(f'{P}_nop{nm(p)}', f'~ bk_isOp ({node_stmt(p)})', lambda p=p, nd=nd, K=K: (
                    f"(mt (bi1i (xi_k_bk_isOp_0 {d_(p)})) (xi_nOpE {g.iss(nd.f)} {g.iss(nd.a)} {K()}))"))
        elif nd.kind == 'br':
            g.thm(f'{P}_ibr{nm(p)}', f'bk_isBr ({node_stmt(p)})', lambda p=p, nd=nd: (
                f"(mpbir (xi_k_bk_isBr_0 {d_(p)}) (xi_isBrI {g.iss(nd.i)} {s_((p[0], 1))} {s_((p[0] + 1, 0))}))"))
            g.thm(f'{P}_nop{nm(p)}', f'~ bk_isOp ({node_stmt(p)})', lambda p=p, nd=nd: (
                f"(mt (bi1i (xi_k_bk_isOp_0 {d_(p)})) (xi_nOpB {g.iss(nd.i)} {s_((p[0], 1))} {s_((p[0] + 1, 0))}))"))
        elif nd.kind == 'jmp':
            g.thm(f'{P}_iend{nm(p)}', f'bk_isEnd ({node_stmt(p)})', lambda p=p, nd=nd: (
                f"(mpbir (xi_k_bk_isEnd_0 {d_(p)}) (xi_isJmpI {g.iss(nd.i)} {g.iss(nd.a)}))"))
        else:
            g.thm(f'{P}_iend{nm(p)}', f'bk_isEnd ({node_stmt(p)})', lambda p=p, nd=nd: (
                f"(mpbir (xi_k_bk_isEnd_0 {d_(p)}) (xi_isExitI {g.iss(nd.i)}))"))

    env = {}
    params_env = [('param', k - 1 - pp, SIGTYPES[sig][k - 1 - pp]) for pp in range(k)]

    def walk(p, cur):
        env[p] = cur
        nd = nodes[p]
        if nd.kind == 'op':
            walk(succ(p), cur + [('op', p, len(cur), restype(nd.f))])
        elif nd.kind == 'eff':
            walk(succ(p), cur)
        elif nd.kind == 'br':
            walk((p[0], 1), cur)
            walk((p[0] + 1, 0), cur)

    walk((0, 0), params_env)

    def e_(p):
        return g.ref(f'{P}_e{nm(p)}')

    for p in order:
        nd = nodes[p]
        en = len(env[p])

        def be(p=p, en=en):
            if p == (0, 0):
                return f"(Teqtr bkS_enStart {g.ref(f'{P}_k')})"
            if p[1] == 0:
                q = (p[0] - 1, 0)
                pn = nodes[q]
                mm = q[0]
                if pn.kind == 'op':
                    return (f"(Teqtr (xi_k_bk_en_2 (Teqcom (SUC {mm}))) (Teqtr (ax_mp {g.ref(f'{P}_iop{nm(q)}')} "
                            f"(ax_mp (NAT {mm}) bkS_enOpS)) (Teqtr (Tsuceq {e_(q)}) (SUC {en - 1}))))")
                return (f"(Teqtr (xi_k_bk_en_2 (Teqcom (SUC {mm}))) (Teqtr (ax_mp {g.ref(f'{P}_nop{nm(q)}')} "
                        f"(ax_mp (NAT {mm}) bkS_enKeepS)) {e_(q)}))")
            q = (p[0], p[1] - 1)
            pn = nodes[q]
            tt = q[1]
            if pn.kind == 'op':
                return (f"(Teqtr (xi_k_bk_en_3 (Teqcom (SUC {tt}))) (Teqtr (ax_mp {g.ref(f'{P}_iop{nm(q)}')} (ax_mp (NAT {tt}) "
                        f"(ax_mp (NAT {p[0]}) bkS_enOpT))) (Teqtr (Tsuceq {e_(q)}) (SUC {en - 1}))))")
            return (f"(Teqtr (xi_k_bk_en_3 (Teqcom (SUC {tt}))) (Teqtr (ax_mp {g.ref(f'{P}_nop{nm(q)}')} (ax_mp (NAT {tt}) "
                    f"(ax_mp (NAT {p[0]}) bkS_enKeepT))) {e_(q)}))")
        g.thm(f'{P}_e{nm(p)}', f'bk_en L J {num(p[0])} {num(p[1])} = {num(en)}', be)
        if nd.kind == 'op':
            def br_(p=p, nd=nd):
                f = nd.f
                h = f[0]
                K = s_(succ(p))
                sA = g.iss(nd.a)
                if h in ('ir_fConst1', 'ir_fConst64'):
                    lem = 'xs_resC1' if h == 'ir_fConst1' else 'xs_resC64'
                    return f"({lem} {g.iss(f[1])} {sA} {K} {d_(p)})"
                if h in ('ir_fLtU64', 'ir_fEq64', 'ir_fAdd64', 'ir_fSub64'):
                    lem = {'ir_fLtU64': 'bk_typeLt', 'ir_fEq64': 'xs_resEq', 'ir_fAdd64': 'xs_resAdd',
                           'ir_fSub64': 'xs_resSub'}[h]
                    return f"({lem} {sA} {K} {d_(p)})"
                if h == 'ir_fAddr':
                    return f"(xs_resAddr {g.iss(f[1])} {g.iss(f[2])} {sA} {K} {d_(p)})"
                if h == 'ir_fTable':
                    return f"(xs_resTab {g.iss(f[1])} {g.iss(f[2])} {sA} {K} {d_(p)})"
                return f"(xs_resGet {g.iss(f[1])} {sA} {K} {d_(p)})"
            g.thm(f'{P}_r{nm(p)}', f'bk_resTy ({node_stmt(p)}) {show(restype(nd.f))}', br_)

    def arg(p, xterm):
        n = idx(xterm)
        B = len(env[p])
        pp = B - 1 - n
        assert 0 <= pp < B, (S, p, n, B)
        ent = env[p][pp]
        eN = e_(p)
        if ent[0] == 'param':
            i = ent[1]
            ty = (f"(xs_tyP (NAT {i}) (LT {i} {k}) {g.ref(f'{P}_k')} {eN} (Teqtr (ADD {B} {i}) (Teqcom (ADD {n} {k}))) "
                  f"(mpbir (xi_k_bk_nth_0 {g.ref(f'{P}_sig')}) tm_sn_{sig}_{i}))")
            yty = ent[2]
        else:
            q, A, yty = ent[1], ent[2], ent[3]
            if q[1] == 0:
                ty = f"(xs_tyS (NAT {q[0]}) (LT {q[0]} {p[0]}) {g.ref(f'{P}_r{nm(q)}')} {e_(q)} {eN} (ADD1 {A} {n}))"
            else:
                ty = f"(xs_tyT (NAT {q[1]}) (LT {q[1]} {p[1]}) {g.ref(f'{P}_r{nm(q)}')} {e_(q)} {eN} (ADD1 {A} {n}))"
        return f"(xs_argI (NAT {n}) (Teqcom tm_num{n}) {eN} (LT {n} {B}) {ty})", yty

    for p in order:
        nd = nodes[p]
        en = len(env[p])
        if nd.kind in ('op', 'eff'):
            def bo(p=p, nd=nd, en=en):
                HL = f'(xs_ltFs {e_(p)} (LT {en} {FS}))'
                K = s_(succ(p))
                f = nd.f
                h = f[0]
                args = irlist(nd.a)
                if nd.kind == 'eff':
                    ax, _ = arg(p, args[0])
                    ay, _ = arg(p, args[1])
                    az, _ = arg(p, args[2])
                    return (f"(ax_mp (xs_effSet {g.iss(f[1])} {g.iss(args[0])} {g.iss(args[1])} {g.iss(args[2])} {K} "
                            f"{d_(p)} {ax} {ay} {az}) orr)")
                if h in ('ir_fConst1', 'ir_fConst64'):
                    lem, bound = ('xs_opC1', 2) if h == 'ir_fConst1' else ('xs_opC64', W)
                    lit = f[1]
                    if len(lit) == 1 and lit[0] in VARS:
                        t = g.hyp('t' + lit[0])
                        return f"(ax_mp ({lem} (tm_litN {t}) {K} {d_(p)} {HL} (tm_litL {t})) orl)"
                    return f"(ax_mp ({lem} (CNAT {sx(lit)}) {K} {d_(p)} {HL} (CLT {sx(lit)} {bound})) orl)"
                if h == 'ir_fLtU64':
                    ax, _ = arg(p, args[0])
                    ay, _ = arg(p, args[1])
                    return (f"(ax_mp (bk_acceptLt {g.iss(args[0])} {g.iss(args[1])} {K} {d_(p)} {HL} {ax} {ay}) "
                            f"orl)")
                if h in ('ir_fEq64', 'ir_fAdd64', 'ir_fSub64'):
                    hf = {'ir_fEq64': '(ax_mp (ax_mp mEqId orl) orl)', 'ir_fAdd64': '(ax_mp (ax_mp mEqId orr) orl)',
                          'ir_fSub64': '(ax_mp mEqId orr)'}[h]
                    ax, _ = arg(p, args[0])
                    ay, _ = arg(p, args[1])
                    return f"(ax_mp (xs_opBin {g.iss(f)} {g.iss(args[0])} {g.iss(args[1])} {K} {hf} {d_(p)} {HL} {ax} {ay}) orl)"
                if h == 'ir_fAddr':
                    return (f"(ax_mp (tm_opAddr {g.iss(f[1])} {g.iss(f[2])} {K} {g.hyp(kname[(f[1], f[2])])} "
                            f"{d_(p)} {HL}) orl)")
                if h == 'ir_fTable':
                    return (f"(ax_mp (tm_opTab {g.iss(f[1])} {g.iss(f[2])} {K} (ax_mp {g.hyp('hd')} tm_d{HANDLES[f[1][0]]}) "
                            f"{d_(p)} {HL}) orl)")
                ax, _ = arg(p, args[0])
                ay, _ = arg(p, args[1])
                return f"(ax_mp (xs_opGet {g.iss(f[1])} {g.iss(args[0])} {g.iss(args[1])} {K} {d_(p)} {HL} {ax} {ay}) orl)"
            g.thm(f'{P}_o{nm(p)}', f'bk_midOk L D J {num(p[0])} {num(p[1])}', bo)
        elif nd.kind == 'exit':
            def bx(p=p, nd=nd, en=en):
                ax, _ = arg(p, nd.i)
                return f"(xs_endExit {g.iss(nd.i)} {d_(p)} {ax} (xs_nfs1 {e_(p)} (NAT {en}) (LT {en} {FS})))"
            g.thm(f'{P}_o{nm(p)}', f'bk_endOk L J {num(p[0])} {num(p[1])}', bx)
        elif nd.kind == 'jmp':
            # the target type is fixed by the template; arguments one theorem each (a single proof exceeds 55 binders)
            g.cur = set()
            xty = arg(p, nd.i)[1]
            g.cur = None
            assert xty[0] == 'ir_tCode', xty
            Sx = show(xty[1])
            KK = SIGS[Sx]
            alist = irlist(nd.a)
            assert len(alist) == KK
            els = ' '.join(sx(x) for x in alist)
            for t in range(KK):
                def bq(p=p, t=t, alist=alist, els=els, Sx=Sx, KK=KK):
                    i = KK - 1 - t
                    fin = 'xs_finZ'
                    for u in range(t):
                        fin = f'(xs_finStep (NAT {u}) (SUC {u}) {fin})'
                    at, aty = arg(p, alist[t])
                    assert show(aty) == show(SIGTYPES[Sx][i]), (S, p, t, aty)
                    return (f"(xs_jT (NAT {t}) (NAT {i}) (NAT {KK}) tm_slen_{Sx} (ADD1 {i} {t}) {fin} {g.iss(alist[t])} "
                            f"(ISS {sx(SIGTYPES[Sx][i])}) (NTH ({els}) {t}) tm_sn_{Sx}_{i} {at})")
                g.thm(f'{P}_q{nm(p)}_{t}', f'xs_jP L J {num(p[0])} {num(p[1])} {show(nd.a)} {Sx} {num(t)}', bq)

            def bj(p=p, nd=nd, en=en, Sx=Sx, KK=KK, els=els):
                ax, _ = arg(p, nd.i)
                HF = f"(xs_nfs {e_(p)} tm_slen_{Sx} (ADD {en} {KK}) (NAT {en + KK}) (LT {en + KK} {FS}))"
                qs = [g.ref(f'{P}_q{nm(p)}_{t}') for t in range(KK)]
                PP = f"(xs_jP L J {snum(p[0])} {snum(p[1])} {sx(nd.a)} ({Sx}) (cv t))"
                HALL = f"(xs_jall (xs_ballK (Teqcom tm_slen_{Sx}) (BALL t {PP} {' '.join(qs)})))"
                return (f"(xs_endJmp {g.iss(nd.i)} {g.iss(nd.a)} (ISS ({Sx})) {d_(p)} {ax} "
                        f"(mpbir (xs_listC1 tm_slen_{Sx}) (LST ({els}))) {HF} {HALL})")
            g.thm(f'{P}_o{nm(p)}', f'bk_endOk L J {num(p[0])} {num(p[1])}', bj)
    for mm in range(nsp):
        p = (mm, 0)
        nd = nodes[p]
        if nd.kind != 'br':
            g.thm(f'{P}_g{mm}', f'bk_grpOk L D J {num(mm)}', lambda p=p: f"(xs_grpMid {g.ref(f'{P}_o{nm(p)}')})")
            continue
        gg = gl[mm]

        def bgl(mm=mm, gg=gg, p=p):
            q1 = []
            for t in range(1, gg):
                pt = (mm, t)
                if t == gg - 1:
                    q1.append(f'(La1i (ax_mp (ax_mp (SUC {t}) orl) orl))')
                elif nodes[pt].kind == 'op':
                    q1.append(f"(La1i (ax_mp (ax_mp {g.ref(f'{P}_iop{nm(pt)}')} orr) orl))")
                else:
                    q1.append(f"(La1i (ax_mp {g.ref(f'{P}_ieff{nm(pt)}')} orr))")
            G = snum(gg)
            nodeT = f'(bk_node L J {snum(mm)} (cv t))'
            P1 = f"(wi (paLT (mz) (cv t)) (or (or (wceq (ms (cv t)) {G}) (bk_isOp {nodeT})) (bk_isEff {nodeT})))"
            return (f"(xs_glenI {g.ref(f'{P}_ibr{nm(p)}')} (NAT {gg}) (LT 1 {gg}) (NAT {gg - 1}) (SUC {gg - 1}) "
                    f"{g.ref(f'{P}_iend{nm((mm, gg - 1))}')} (CALL t {P1} {' '.join(q1)}))")
        g.thm(f'{P}_glen{mm}', f'bk_glen L J {num(mm)} {num(gg)}', bgl)

        def bg(mm=mm, gg=gg, p=p, nd=nd):
            ax, _ = arg(p, nd.i)
            q2 = []
            for t in range(1, gg):
                pt = (mm, t)
                if t == gg - 1:
                    q2.append(f"(La1i (ax_mp (iani (SUC {t}) {g.ref(f'{P}_o{nm(pt)}')}) orl))")
                else:
                    q2.append(f"(La1i (ax_mp (iani (mpbir (word_ltCongL (SUC {t})) (LT {t + 1} {gg})) "
                              f"{g.ref(f'{P}_o{nm(pt)}')}) orr))")
            G = snum(gg)
            P2 = (f"(wi (paLT (mz) (cv t)) (or (wa (wceq (ms (cv t)) {G}) (bk_endOk L J {snum(mm)} (cv t))) "
                  f"(wa (paLT (ms (cv t)) {G}) (bk_midOk L D J {snum(mm)} (cv t)))))")
            return (f"(xs_grpBr {g.iss(nd.i)} {s_((mm, 1))} {s_((mm + 1, 0))} (NAT {gg}) {d_(p)} {ax} "
                    f"(xs_nfs1 {e_(p)} (NAT {len(env[p])}) (LT {len(env[p])} {FS})) {g.ref(f'{P}_glen{mm}')} "
                    f"(CALL t {P2} {' '.join(q2)}))")
        g.thm(f'{P}_g{mm}', f'bk_grpOk L D J {num(mm)}', bg)

    def bch():
        qs = []
        for mm in range(nsp):
            nd = nodes[(mm, 0)]
            pp = nm((mm, 0))
            qs.append({'op': lambda: f"(ax_mp (ax_mp {g.ref(f'{P}_iop{pp}')} orl) orl)",
                       'eff': lambda: f"(ax_mp (ax_mp {g.ref(f'{P}_ieff{pp}')} orr) orl)",
                       'br': lambda: f"(ax_mp {g.ref(f'{P}_ibr{pp}')} orr)"}[nd.kind]())
        nodeI = '(bk_node L J (cv i) (mz))'
        PP = f'(or (or (bk_isOp {nodeI}) (bk_isEff {nodeI})) (bk_isBr {nodeI}))'
        return f"(iani (NAT {nsp}) (iani {g.ref(f'{P}_iend{nm((nsp, 0))}')} (BALL i {PP} {' '.join(qs)})))"
    g.thm(f'{P}_ch', f'bk_chain L J {num(nsp)}', bch)
    g.thm(f'{P}_nsp', f'bk_n L J = {num(nsp)}', lambda: f"(xi_nUniq {g.ref(f'{P}_ch')})", xs='q')
    g.thm(f'{P}_G', f'A. m (word_below {num(nsp)} m -> bk_grpOk L D J m)', lambda: (
        f"(BALL m (bk_grpOk L D J (cv m)) {' '.join(g.ref(f'{P}_g{mm}') for mm in range(nsp))})"))
    g.thm(f'{P}_B', 'bk_blockOk L D J', lambda: (
        f"(xs_blockOkI {g.hyp('sV')} {SS} {s_((0, 0))} {g.hyp('ha')} tm_sl_{sig} tm_sok_{sig} {g.ref(f'{P}_ch')} "
        f"{g.ref(f'{P}_o{nm((nsp, 0))}')} {g.ref(f'{P}_G')})"))

    # the default list: the block with literals 0, then one block per address target
    blk0 = f'ir_block V {sig} {show(mmterm.subst(tcall, {p: ("mz",) for p in lits}))}'
    wel = [blk0] + [f'ir_block {show(t[0])} {show(t[1])} cz' for t in targets]
    lw_vars = [v for v in ORDER if v in ({'V'} | set(vparams) - set(lits))]
    lst = 'cz'
    for e in reversed(wel):
        lst = f'(ir_pair ({e}) {lst})'
    w(f"local def {P}_Lw ({' '.join(lw_vars)}: class): class = $ {lst} $;")
    LW = f"({P}_Lw {' '.join(lw_vars)})"
    nw = len(wel)

    def ps():
        el = [f"(ir_pairIsSet {g.hyp('sV')} (ir_pairIsSet {SS} {g.ref(f'{P}_s0_0', **{'s' + p: 'fev_mzS' for p in lits})}))"]
        for t in targets:
            el.append(f'(ir_pairIsSet {g.iss(t[0])} (ir_pairIsSet {g.iss(t[1])} ir_czIsSet))')
        tl = ['ir_czIsSet']
        for e in reversed(el):
            tl.insert(0, f'(ir_pairIsSet {e} {tl[0]})')
        return f"(({' '.join(el)}) ({' '.join(tl)}))"
    g.thm(f'{P}_wl', f'bk_list {LW} {num(nw)}', lambda: f'(LSTP {ps()} {nw})')
    g.thm(f'{P}_wnb', f'bk_nb {LW} = {num(nw)}', lambda: f"(xi_listLen {g.ref(f'{P}_wl')})", xs='q')
    g.thm(f'{P}_wa', f'bk_at {LW} mz = {blk0}', lambda: f'(ATP {ps()} 0)')
    for i, t in enumerate(targets):
        g.thm(f'{P}_wk{i}', f'tm_look {LW} {show(t[0])} {show(t[1])}', lambda i=i: (
            f"(tm_lookI (NAT {i + 1}) (mpbir (ordLtCongR {g.ref(f'{P}_wnb')}) (LT {i + 1} {nw})) ir_czIsSet (ATP {ps()} {i + 1}))"))

    # the implication form: psi, the conjunction of the hypotheses past setness, picks the actual or the default instance
    comps = ['ha'] + ['t' + p for p in lits] + [kname[t] for t in targets] + (['hd'] if tables else [])
    psi_vars = [v for v in ORDER if v in set().union(*(g.H[h][1] for h in comps))]
    psi = g.H[comps[0]][0]
    for h in comps[1:]:
        psi = f'({psi}) /\\ {g.H[h][0]}'
    w(f"local def {P}_psi ({' '.join(psi_vars)}: class): wff = $ {psi} $;")
    PSI = f"({P}_psi {' '.join(psi_vars)})"
    prime = {'L': f'(ws_if {PSI} L {LW})', 'J': f'(ws_if {PSI} J mz)'}
    if tables:
        prime['D'] = f'(ws_if {PSI} D tm_Dw)'
    for p in lits:
        prime[p] = f'(ws_if {PSI} {p} mz)'
    n = len(comps)

    def ded(i, e, closed):
        vsT = ' '.join(f'({v} (Lsyl ir_eqcom ws_ifT))' for v in prime)
        vsF = ' '.join(f'({v} (Lsyl ir_eqcom ws_ifF))' for v in prime)
        return (f"(cases (mpbid ,(xic-w '{e} '({vsT})) {proj(n, i)}) "
                f"(mpbid ,(xic-w '{e} '({vsF})) (La1i {closed})))")

    tsx = sx(tcall)
    e_ha = f'(wceq (bk_at L J) (ir_block V ({sig}) {tsx}))'

    def bw():
        sub = {'sV': g.hyp('sV')}
        for p in vparams:
            sub['s' + p] = f"(fev_ifS {g.hyp('s' + p)} fev_mzS)" if p in lits else g.hyp('s' + p)
        sub['ha'] = ded(1, e_ha, g.ref(f'{P}_wa'))
        for j, p in enumerate(lits):
            sub['t' + p] = ded(2 + j, f'(tm_lit {p})', 'tm_lit0')
        for j, t in enumerate(targets):
            sub[kname[t]] = ded(2 + len(lits) + j, f'(tm_look L {sx(t[0])} {sx(t[1])})', g.ref(f'{P}_wk{j}'))
        if tables:
            sub['hd'] = ded(n, '(r34_decls D)', 'tm_declsDw')
        applied = g.ref(f'{P}_B', **sub)
        vsT = ' '.join(f'({v} (Lsyl ir_eqcom ws_ifT))' for v in ('L', 'D', 'J') if v in prime)
        pf = f"(mpbird ,(xic-w '(bk_blockOk L D J) '({vsT})) (La1i {applied}))"
        for _ in range(n - 1):
            pf = f'(exp {pf})'
        return f"(fresh '{pf})"
    stmt = ' -> '.join(g.H[h][0] for h in comps) + ' -> bk_blockOk L D J'
    given = [x for x, on in (('its literals', lits), ('its address targets', targets), ('the declarations', tables)) if on]
    given = ', '.join(given[:-1]) + ' and ' + given[-1] if len(given) > 1 else ''.join(given)
    g.w(f'--| Template `{show(tcall)}`: block `J` of `L` is supported' + (f', given {given}' if given else ''))
    g.thm(f'r34_tOk{S}', stmt, bw, pub=True, xs=False)
    w('')


def main():
    out = Path(sys.argv[1])
    defs = mmterm.load(FE)
    g = Gen()
    header(g)
    g.w('do { ' + ' '.join(f"(insert! tm-par '{p} 's{p})" for p in ORDER[3:]) + ' (insert! tm-par \'V \'sV) };')
    only = sys.argv[2:]
    for S, t, ps, lits, sig in SHAPES:
        if not only or S in only:
            shape(g, S, t, ps, lits, sig, defs)
    out.write_text('\n'.join(g.out) + '\n')
    print('wrote', out, len(g.out), 'lines')


if __name__ == '__main__':
    main()
