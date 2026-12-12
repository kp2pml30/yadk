"""Generate x/image.mm1: the slot layout, the slot table and the data cells of `xs_L`, the literal image, and
the public `xc_wr8/7`, `xc_image8/7`.

Usage: XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I gen/genimg.py x/image.mm1   (XS_MAXK=n: only slots below n)
"""
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import xsgen as gen  # noqa: E402
from xsgen import num, sx, show, irlist, idx  # noqa: E402

import emit  # noqa: E402
import xprog  # noqa: E402


def block_nodes(blk, defs):
    """(nodes, nsp, gl): nodes (m, t) -> gen.Node of one block"""
    v, s, b = blk
    body = gen.tree(gen.mmterm.expand(b, defs, gen.TEMPLATES))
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
                t, y = t + 1, y.next
            x = x.els
        elif x.kind in ('op', 'eff'):
            x = x.next
        else:
            break
        m += 1
    gl = {mm: max(t for (m2, t) in nodes if m2 == mm) + 1 for mm in range(m + 1)}
    return nodes, m, gl


def succ(p, nd):
    return (p[0], p[1] + 1) if p[1] > 0 else (p[0] + 1, 0)


def size(nd):
    if nd.kind == 'op':
        return {'ir_fConst1': 2, 'ir_fConst64': 2, 'ir_fAddr': 2, 'ir_fTable': 2, 'ir_fAdd64': 4, 'ir_fSub64': 4,
                'ir_fEq64': 7, 'ir_fLtU64': 14, 'ir_fGet': 9}[nd.f[0]]
    if nd.kind == 'eff':
        return 9
    if nd.kind == 'exit':
        return 3
    if nd.kind == 'jmp':
        return 4 * len(irlist(nd.a)) + 2
    return 6


class Layout:
    def __init__(self, blocks, defs):
        self.blocks = [block_nodes(b, defs) for b in blocks]
        self.bs = []
        self.gs = {}
        self.ns = {}
        at = 0
        for j, (nodes, nsp, gl) in enumerate(self.blocks):
            self.bs.append(at)
            g0 = 0
            for mm in range(nsp + 1):
                self.gs[j, mm] = g0
                n0 = 0
                for t in range(gl[mm]):
                    self.ns[j, mm, t] = n0
                    n0 += size(nodes[mm, t])
                self.ns[j, mm, gl[mm]] = n0
                g0 += n0
            self.gs[j, nsp + 1] = g0
            at += g0
        self.bs.append(at)
        self.total = at


def layout_section(w, lay):
    w('--| Slot counts, prefix sums and block offsets')
    for j, (nodes, nsp, gl) in enumerate(lay.blocks):
        J = num(j)

        def nm(p):
            return f'{j}_{p[0]}_{p[1]}'
        for p in sorted(nodes):
            nd = nodes[p]
            d = f'xs_d{nm(p)}'
            if nd.kind in ('op', 'eff'):
                K = f'xs_s{nm(succ(p, nd))}'
            if nd.kind == 'op':
                h = nd.f[0]
                if h in ('ir_fConst64', 'ir_fConst1'):
                    pf = f"({'xs_szC64' if h == 'ir_fConst64' else 'xs_szC1'} (ISS {sx(nd.f[1])}) {K} {d})"
                elif h == 'ir_fAddr':
                    pf = f"(xs_szAd (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d})"
                elif h == 'ir_fTable':
                    pf = f"(xs_szTb (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d})"
                elif h in ('ir_fAdd64', 'ir_fSub64'):
                    hf = '(ax_mp mEqId orl)' if h == 'ir_fAdd64' else '(ax_mp mEqId orr)'
                    pf = f"(xs_szAS (ISS {sx(nd.f)}) (ISS {sx(nd.a)}) {K} {hf} {d})"
                elif h in ('ir_fEq64', 'ir_fLtU64'):
                    lemma = 'xs_szEq' if h == 'ir_fEq64' else 'xs_szLt'
                    pf = f"({lemma} (ISS {sx(nd.a)}) {K} {d})"
                else:
                    pf = f"(xs_szGet (ISS {sx(nd.f[1])}) (ISS {sx(nd.a)}) {K} {d})"
            elif nd.kind == 'eff':
                pf = f"(xs_szSet (ISS {sx(nd.f)}) (ISS {sx(nd.a)}) {K} {d})"
            elif nd.kind == 'exit':
                pf = f"(xs_szExit (ISS {sx(nd.i)}) {d})"
            elif nd.kind == 'jmp':
                els = irlist(nd.a)
                pf = (f"(Teqtr (xs_szJmp (ISS {sx(nd.i)}) (ISS {sx(nd.a)}) (xi_listLen (LST ({' '.join(sx(x) for x in els)}))) {d}) "
                      f"(Teqtr (Taddeq1 (MUL 4 {len(els)})) (ADD {4 * len(els)} 2)))")
            else:
                pf = f"(xs_szBr (ISS {sx(nd.i)}) xs_s{nm((p[0], 1))} xs_s{nm((p[0] + 1, 0))} {d})"
            w(f"theorem xs_z{nm(p)}: $ bk_size xs_L {J} {num(p[0])} {num(p[1])} = {num(size(nd))} $ = (xg-pf '{pf});")
        for mm in range(nsp + 1):
            M = num(mm)
            w(f"theorem xs_ns{j}_{mm}_0: $ bk_ns xs_L {J} {M} mz = mz $ = 'xi_sumZero;")
            for t in range(gl[mm]):
                a, s = lay.ns[j, mm, t], size(nodes[mm, t])
                w(f"theorem xs_ns{j}_{mm}_{t + 1}: $ bk_ns xs_L {J} {M} {num(t + 1)} = {num(a + s)} $ = (xg-pf '(xi_sumS (NAT {t}) (SUC {t}) "
                  f"xs_ns{j}_{mm}_{t} (xi_gSz (NAT {t}) (NAT {s}) xs_z{j}_{mm}_{t}) (ADD {a} {s})));")
            w(f"theorem xs_gsz{j}_{mm}: $ bk_gsz xs_L {J} {M} = {num(lay.ns[j, mm, gl[mm]])} $ = "
              f"'(Teqtr (xi_k_bk_ns_3 xs_gl{j}_{mm}) xs_ns{j}_{mm}_{gl[mm]});")
        w(f"theorem xs_gs{j}_0: $ bk_gs xs_L {J} mz = mz $ = 'xi_sumZero;")
        for mm in range(nsp + 1):
            a, s = lay.gs[j, mm], lay.ns[j, mm, gl[mm]]
            w(f"theorem xs_gs{j}_{mm + 1}: $ bk_gs xs_L {J} {num(mm + 1)} = {num(a + s)} $ = (xg-pf '(xi_sumS (NAT {mm}) (SUC {mm}) "
              f"xs_gs{j}_{mm} (xi_gGsz (NAT {mm}) (NAT {s}) xs_gsz{j}_{mm}) (ADD {a} {s})));")
        w(f"theorem xs_bsz{j}: $ bk_bsz xs_L {J} = {num(lay.gs[j, nsp + 1])} $ = "
          f"(xg-pf '(Teqtr (xi_k_bk_gs_2 (Teqtr (Tsuceq xs_nsp{j}) (SUC {nsp}))) xs_gs{j}_{nsp + 1}));")
    w("theorem xs_bs0: $ bk_bs xs_L mz = mz $ = 'xi_sumZero;")
    for j in range(len(lay.blocks)):
        a, s = lay.bs[j], lay.bs[j + 1] - lay.bs[j]
        w(f"theorem xs_bs{j + 1}: $ bk_bs xs_L {num(j + 1)} = {num(a + s)} $ = (xg-pf '(xi_sumS (NAT {j}) (SUC {j}) "
          f"xs_bs{j} (xi_gBsz (NAT {j}) (NAT {s}) xs_bsz{j}) (ADD {a} {s})));")
    n = len(lay.blocks)
    w(f"theorem xs_total: $ bk_total xs_L = {num(lay.total)} $ = '(Teqtr (xi_k_bk_bs_1 xs_nb) xs_bs{n});")
    w('')


REG = {0: 'x_rax', 1: 'x_rcx', 2: 'x_rdx', 7: 'x_rdi'}
BASE = emit.CODE


def snum(n):
    return gen.snum(n)


class Slots:
    """Canonical encoding lemmas (one per distinct instruction) and the per-slot lemmas"""

    def __init__(self, w, lay, blocks, slots):
        self.w, self.lay, self.blocks, self.slots = w, lay, blocks, slots
        self.distinct = {}
        for b in slots:
            self.distinct.setdefault(b, len(self.distinct))
        self.canon = {}
        self.addrs, self.cas, self.les = set(), set(), set()
        self.db = BASE + 10 * lay.total
        self.codekey = {show(v): j for j, (v, s, b) in enumerate(blocks)}
        self.codekey['fe_cRet'] = self.codekey['ws_xRet']
        self.out = []

    # numerals of addresses
    def addr(self, k):
        if k not in self.addrs:
            self.addrs.add(k)
            self.w(f"theorem xs_addr{k}: $ bk_addr {num(k)} = {num(BASE + 10 * k)} $ = (xg-pf '(Teqtr (Taddeq1 xs_base) "
                   f"(Teqtr (Taddeq2 (MUL 10 {k})) (ADD {BASE} {10 * k}))));")
        return f'xs_addr{k}'

    def ca(self, c):
        if c not in self.cas:
            self.cas.add(c)
            at = self.addr(self.lay.total)
            self.w(f"theorem xs_ca{c}: $ bk_ca xs_L {num(c)} = {num(self.db + 8 * c)} $ = (xg-pf '(Teqtr (Taddeq1 (Teqtr "
                   f"(xi_k_bk_addr_0 xs_total) {at})) (Teqtr (Taddeq2 (MUL 8 {c})) (ADD {self.db} {8 * c}))));")
        return f'xs_ca{c}'

    def le(self, v):
        if v not in self.les:
            self.les.add(v)
            x = snum(v)
            hs, e = [], x
            for i in range(7):
                hs.append(f'(EV (wr_lo {e}))')
                e = f'(wr_hi {e})'
            hs.append(f'(EV {e})')
            self.w(f"theorem xs_W{v}: $ wr_le64 {num(v)} = {emit_le(v)} $ = (xg-pf '(xs_le64I {' '.join(hs)}));")
        return f'xs_W{v}'

    def can(self, key, d):
        """name of the lemma `encoding(key) = xc_q<d>`"""
        name = 'xs_C_' + '_'.join(str(x) for x in key)
        if key in self.canon:
            assert self.canon[key] == d, (key, d, self.canon[key])
            return name
        self.canon[key] = d
        q = f'xc_q{d}'
        h = key[0]
        if h in ('ld', 'st'):
            g, c = key[1], key[2]
            cl = self.ca(c)
            A = snum(self.db + 8 * c)
            R = f'({REG[g]})'
            oct_ = [f'(EV (wr_lo {A}))', f'(EV (wr_lo (wr_hi {A})))', f'(EV (wr_lo (wr_hi (wr_hi {A}))))',
                    f'(EV (wr_lo (wr_hi (wr_hi (wr_hi {A})))))']
            f, k1 = ('bk_eLd', 'xi_k_bk_eLd_1') if h == 'ld' else ('bk_eSt', 'xi_k_bk_eSt_1')
            stmt = f'{f} {REG[g]} (bk_ca xs_L {num(c)}) = {q}'
            pf = (f"(Teqtr ({k1} {cl}) (Teqtr (xs_eAbsI (EV (pAdd (pMul (u8) {R}) (u4))) {' '.join(oct_)}) "
                  f"(xi_k_bytes_cat_2 xg_pad2)))")
        elif h == 'mi':
            g, v = key[1], key[2]
            R = f'({REG[g]})'
            stmt = f'bk_eMovI {REG[g]} {num(v)} = {q}'
            pf = f"(xs_eMovII (EV (a64_rex (mz) (bk_hi {R}))) (EV (pAdd (x_movRax) (bk_lo {R}))) {self.le(v)})"
        elif h in ('add', 'subca', 'subac', 'movr'):
            f, s, dd = (('bk_eMovR', *key[1:]) if h == 'movr' else
                        {'add': ('bk_eAdd', 1, 0), 'subca': ('bk_eSub', 1, 0), 'subac': ('bk_eSub', 0, 1)}[h])
            S, D = f'({REG[s]})', f'({REG[dd]})'
            stmt = f'{f} {REG[s]} {REG[dd]} = {q}'
            pf = (f"(Teqtr (xs_e3I (EV (a64_rex (bk_hi {S}) (bk_hi {D}))) (EV (a64_modrm (bk_lo {S}) (bk_lo {D})))) "
                  f"(xi_k_bytes_cat_2 xg_pad7))")
        elif h in ('jrcxz', 'jmp', 'sys'):
            stmt = {'jrcxz': f'bk_eJrcxz {num(key[1] if len(key) > 1 else 0)}', 'jmp': 'bk_eJmp', 'sys': 'bk_eSys'}[h] + f' = {q}'
            pf = '(xi_k_bytes_cat_2 xg_pad8)'
        else:
            stmt = {'ldx': 'bk_eLdx', 'stx': 'bk_eStx', 'shr': 'bk_eShr u4', 'shr63': 'bk_eShr bk_sh63'}[h] + f' = {q}'
            pf = '(xi_k_bytes_cat_2 xg_pad6)'
        self.w(f"theorem {name}: $ {stmt} $ = (xg-pf '{pf});")
        return name

    def run(self):
        for j, (nodes, nsp, gl) in enumerate(self.lay.blocks):
            self.block(j, nodes, nsp, gl)

    def block(self, j, nodes, nsp, gl):
        lay, w = self.lay, self.w
        S = show(self.blocks[j][1])
        k0 = gen.SIGS[S]
        # environment sizes
        en, nsop = {}, 0
        for mm in range(nsp + 1):
            nt = k0 + nsop
            for t in range(gl[mm]):
                en[mm, t] = nt
                if nodes[mm, t].kind == 'op':
                    nt += 1
            if nodes[mm, 0].kind == 'op':
                nsop += 1
        J = num(j)

        def nm(p):
            return f'{j}_{p[0]}_{p[1]}'

        def idx_pf(mm, t, q):
            bs, gs, ns = lay.bs[j], lay.gs[j, mm], lay.ns[j, mm, t]
            return (f"(Teqtr (pAddEq xs_bs{j} (Teqtr (pAddEq xs_gs{j}_{mm} (Teqtr (Taddeq1 xs_ns{j}_{mm}_{t}) (ADD {ns} {q}))) "
                    f"(ADD {gs} {ns + q}))) (ADD {bs} {gs + ns + q}))")

        for p in sorted(nodes):
            mm, t = p
            nd = nodes[p]
            d = f'xs_d{nm(p)}'
            eN = f'xs_e{nm(p)}'
            n_en = en[p]
            K = f'xs_s{nm(succ(p, nd))}' if nd.kind in ('op', 'eff') else None
            base = lay.bs[j] + lay.gs[j, mm] + lay.ns[j, mm, t]

            def dd(q):
                return self.distinct[self.slots[base + q]]

            def xa(x, viaat=None):
                n = idx(x)
                s = n_en - 1 - n
                assert s >= 0
                ex = f'(Teqcom xs_num{n})' if viaat is None else f'(Teqtr (AT {viaat[0]} {viaat[1]}) (Teqcom xs_num{n}))'
                return (f"(Teqtr (xi_k_bk_xa_1 {eN}) (Teqtr (xi_k_bk_xa_2 {ex}) (bk_xaCell (NAT {n}) (NAT {s}) (ADD1 {s} {n}))))"), s

            def ldx(g, x, q, viaat=None):
                pf, s = xa(x, viaat)
                return f"(Teqtr (xi_k_bk_eLd_1 {pf}) {self.can(('ld', g, s), dd(q))})"

            def sten(q, reg=0):
                return f"(Teqtr (xi_k_bk_eSt_1 (xi_k_bk_ca_1 {eN})) {self.can(('st', reg, n_en), dd(q))})"

            def mi(g, valpf, v, q):
                return f"(Teqtr (xi_k_bk_eMovI_1 {valpf}) {self.can(('mi', g, v), dd(q))})"

            def mc(q, X, Y):
                return {0: lambda: f"(xs_mc0 {ldx(1, Y, q)})",
                        1: lambda: f"(xs_mc1 (Teqtr (xi_k_bk_eShr_0 (xs_dkB sBT)) {self.can(('shr',), dd(q))}))",
                        2: lambda: f"(xs_mc2 {self.can(('jrcxz', 28), dd(q))})",
                        3: lambda: f"(xs_mc3 {self.can(('mi', 1, 0), dd(q))})",
                        4: lambda: f"(xs_mc4 {self.can(('jmp',), dd(q))})",
                        5: lambda: f"(xs_mc5 {ldx(1, Y, q)})",
                        6: lambda: f"(xs_mc6 {ldx(2, X, q)})"}[q]()

            ins = []
            if nd.kind == 'op':
                h = nd.f[0]
                if h in ('ir_fConst64', 'ir_fConst1'):
                    X = nd.f[1]
                    l = 'xs_iC64' if h == 'ir_fConst64' else 'xs_iC1'
                    val = const_val(X)
                    ins.append(f"({l}a (ISS {sx(X)}) {K} {d} {mi(0, f'(EV {sx(X)})', val, 0)})")
                    ins.append(f"({l}b (ISS {sx(X)}) {K} {d} {sten(1)})")
                elif h == 'ir_fAddr':
                    j2 = self.codekey[show(nd.f[1])]
                    k2 = lay.bs[j2]
                    cv = (f"(Teqtr (xs_cvI src (NAT {j2}) (mpbir (ordLtCongR xs_nb) (LT {j2} {len(lay.blocks)})) xs_bv{j2}) "
                          f"(Teqtr (xi_k_bk_addr_0 xs_bs{j2}) {self.addr(k2)}))")
                    ins.append(f"(xs_iAda (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d} {mi(0, cv, BASE + 10 * k2, 0)})")
                    ins.append(f"(xs_iAdb (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d} {sten(1)})")
                elif h == 'ir_fTable':
                    r = gen.HANDLES[nd.f[1][0]]
                    c = 64 + 16 * r
                    ta = (f"(Teqtr (xi_k_bk_ta_2 (xs_tixI src (NAT {r}) (mpbir (ordLtCongR (xs_nt sBT)) (LT {r} 9)) (xs_th{r} sBT))) "
                          f"(xs_taB{r} sBT))")
                    ins.append(f"(xs_iTba (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d} {mi(0, ta, self.db + 8 * c, 0)})")
                    ins.append(f"(xs_iTbb (ISS {sx(nd.f[1])}) (ISS {sx(nd.f[2])}) {K} {d} {sten(1)})")
                elif h == 'ir_fLtU64':
                    X, Y = irlist(nd.a)
                    shape = [('ld', 1, X), ('ld', 0, Y), ('subac',), ('shr63',), ('movr', 1, 2),
                             ('movr', 0, 1), ('shr63',), ('movr', 1, 0), ('ld', 1, X), ('shr63',),
                             ('subac',), ('jrcxz', 18), ('movr', 0, 2), ('st', 2)]
                    for q, key in enumerate(shape):
                        enc = (ldx(*key[1:], q) if key[0] == 'ld' else sten(q, key[1]) if key[0] == 'st'
                               else self.can(key, dd(q)))
                        arm = f'(iani mEqId (Teqcom {enc}))'
                        if q:
                            arm = f'(ax_mp {arm} orr)'
                        for _ in range(q + 1, len(shape)):
                            arm = f'(ax_mp {arm} orl)'
                        ins.append(f'(xs_iLt (ISS {sx(X)}) (ISS {sx(Y)}) {K} {d} {arm})')
                elif h in ('ir_fAdd64', 'ir_fSub64', 'ir_fEq64'):
                    X, Y = irlist(nd.a)
                    hf = {'ir_fAdd64': '(ax_mp (ax_mp mEqId orl) orl)', 'ir_fSub64': '(ax_mp (ax_mp mEqId orr) orl)',
                          'ir_fEq64': '(ax_mp mEqId orr)'}[h]
                    F = f'(ISS {sx(nd.f)})'
                    sxy = f'(ISS {sx(X)}) (ISS {sx(Y)}) {K}'
                    ins.append(f"(xs_iBa {F} {sxy} {hf} {d} {ldx(0, X, 0)})")
                    ins.append(f"(xs_iBb {F} {sxy} {hf} {d} {ldx(1, Y, 1)})")
                    if h == 'ir_fAdd64':
                        ins.append(f"(xs_iAdd2 {sxy} {d} {self.can(('add',), dd(2))})")
                        ins.append(f"(xs_iAS3 {F} {sxy} (ax_mp mEqId orl) {d} {sten(3)})")
                    elif h == 'ir_fSub64':
                        ins.append(f"(xs_iSub2 {sxy} {d} {self.can(('subca',), dd(2))})")
                        ins.append(f"(xs_iAS3 {F} {sxy} (ax_mp mEqId orr) {d} {sten(3)})")
                    else:
                        ins.append(f"(xs_iEq2 {sxy} {d} {self.can(('subac',), dd(2))})")
                        ins.append(f"(xs_iEq3 {sxy} {d} {self.can(('mi', 0, 1), dd(3))})")
                        ins.append(f"(xs_iEq4 {sxy} {d} {self.can(('jrcxz', 18), dd(4))})")
                        ins.append(f"(xs_iEq5 {sxy} {d} {self.can(('mi', 0, 0), dd(5))})")
                        ins.append(f"(xs_iEq6 {sxy} {d} {sten(6)})")
                else:
                    X, Y = irlist(nd.a)
                    s4 = f'(ISS {sx(nd.f[1])}) (ISS {sx(X)}) (ISS {sx(Y)}) {K}'
                    for q in range(7):
                        ins.append(f"(xs_iGm {s4} {d} {mc(q, X, Y)})")
                    ins.append(f"(xs_iG7 {s4} {d} {self.can(('ldx',), dd(7))})")
                    ins.append(f"(xs_iG8 {s4} {d} {sten(8)})")
            elif nd.kind == 'eff':
                X, Y, Z = irlist(nd.a)
                s5 = f'(ISS {sx(nd.f[1])}) (ISS {sx(X)}) (ISS {sx(Y)}) (ISS {sx(Z)}) {K}'
                for q in range(7):
                    ins.append(f"(xs_iSm {s5} {d} {mc(q, X, Y)})")
                ins.append(f"(xs_iS7 {s5} {d} {ldx(0, Z, 7)})")
                ins.append(f"(xs_iS8 {s5} {d} {self.can(('stx',), dd(8))})")
            elif nd.kind == 'exit':
                sX = f'(ISS {sx(nd.i)})'
                ins.append(f"(xs_iXa {sX} {d} {ldx(7, nd.i, 0)})")
                ins.append(f"(xs_iXb {sX} {d} {mi(0, '(EV (x_exitNr))', 60, 1)})")
                ins.append(f"(xs_iXc {sX} {d} {self.can(('sys',), dd(2))})")
            elif nd.kind == 'jmp':
                els = irlist(nd.a)
                n = len(els)
                E = '(' + ' '.join(sx(x) for x in els) + ')'
                LEN = f'(xi_listLen (LST {E}))'
                s2 = f'(ISS {sx(nd.i)}) (ISS {sx(nd.a)})'
                ins.append(f"(xs_iJa {s2} {d} {ldx(1, nd.i, 0)})")
                for i in range(n):
                    LT = f'(mpbir (ordLtCongR {LEN}) (LT {i} {n}))'
                    hq1 = f'(Teqtr (Taddeq1 (MUL 2 {i})) (ADD {2 * i} 1))'
                    hq2 = f'(Teqtr (Taddeq1 (MUL 2 {i})) (ADD {2 * i} 2))'
                    ins.append((2 * i + 1, f"(xs_iJ1 {s2} {d} (NAT {i}) {LT} {hq1} {ldx(0, els[i], 2 * i + 1, (E, i))})"))
                    ca = f"(xi_k_bk_ca_1 (Teqtr (Taddeq1 {eN}) (ADD {n_en} {i})))"
                    ins.append((2 * i + 2, f"(xs_iJ2 {s2} {d} (NAT {i}) {LT} {hq2} "
                                f"(Teqtr (xi_k_bk_eSt_1 {ca}) {self.can(('st', 0, n_en + i), dd(2 * i + 2))}))"))
                    hm = f'(Teqtr (Tmuleq2 (Teqtr (Taddeq1 {LEN}) (ADD {n} {i}))) (MUL 2 {n + i}))'
                    hq3 = f'(Teqtr (Taddeq1 {hm}) (ADD {2 * (n + i)} 1))'
                    hq4 = f'(Teqtr (Taddeq1 {hm}) (ADD {2 * (n + i)} 2))'
                    ins.append((2 * (n + i) + 1, f"(xs_iJ3 {s2} {d} (NAT {i}) {LT} {hq3} "
                                f"(Teqtr (xi_k_bk_eLd_1 {ca}) {self.can(('ld', 0, n_en + i), dd(2 * (n + i) + 1))}))"))
                    ins.append((2 * (n + i) + 2, f"(xs_iJ4 {s2} {d} (NAT {i}) {LT} {hq4} {self.can(('st', 0, i), dd(2 * (n + i) + 2))})"))
                hz = f'(Teqtr (Taddeq1 (Teqtr (Tmuleq2 {LEN}) (MUL 4 {n}))) (ADD {4 * n} 1))'
                ins.append((4 * n + 1, f"(xs_iJz {s2} {d} {hz} {self.can(('jmp',), dd(4 * n + 1))})"))
                ins = [ins[0]] + [x for _, x in sorted(ins[1:])]
            else:
                s3 = f'(ISS {sx(nd.i)}) xs_s{nm((mm, 1))} xs_s{nm((mm + 1, 0))}'
                k1 = lay.bs[j] + lay.gs[j, mm] + lay.ns[j, mm, 1]
                k2 = lay.bs[j] + lay.gs[j, mm + 1]
                a1 = f"(Teqtr (xi_k_bk_addr_0 {idx_pf(mm, 1, 0)}) {self.addr(k1)})"
                a2 = f"(Teqtr (xi_k_bk_addr_0 (Teqtr (xi_k_bk_idx_2 (SUC {mm})) {idx_pf(mm + 1, 0, 0)})) {self.addr(k2)})"
                ins.append(f"(xs_iRa {s3} {d} {ldx(1, nd.i, 0)})")
                ins.append(f"(xs_iRb {s3} {d} {self.can(('jrcxz', 28), dd(1))})")
                ins.append(f"(xs_iRc {s3} {d} {mi(1, a1, BASE + 10 * k1, 2)})")
                ins.append(f"(xs_iRd {s3} {d} {self.can(('jmp',), dd(3))})")
                ins.append(f"(xs_iRe {s3} {d} {mi(1, a2, BASE + 10 * k2, 4)})")
                ins.append(f"(xs_iRf {s3} {d} {self.can(('jmp',), dd(5))})")
            sz = size(nd)
            assert len(ins) == sz, (j, p, len(ins), sz)
            for q, pf in enumerate(ins):
                k = base + q
                uses = 'sBT' in pf
                hyp = '(BT: class) (sBT: $ ir_isSet BT $)' if uses else '(BT: class)'
                full = (f"(Teqtr (x_atCong (Teqcom {idx_pf(mm, t, q)})) (xi_EAt src (NAT {j}) (mpbir (ordLtCongR xs_nb) (LT {j} 14)) "
                        f"(NAT {mm}) (mpbir (ordLtCongR (Teqtr (Tsuceq xs_nsp{j}) (SUC {nsp}))) (LT {mm} {nsp + 1})) "
                        f"(NAT {t}) (mpbir (ordLtCongR xs_gl{j}_{mm}) (LT {t} {gl[mm]})) "
                        f"(NAT {q}) (mpbir (ordLtCongR xs_z{nm(p)}) (LT {q} {sz})) {pf}))")
                self.out.append((k, uses))
                if k >= int(os.environ.get('XS_MAXK', '100000')):
                    continue
                w(f"theorem xs_S{k} {hyp} (src: $ bk_src xs_L (xs_D BT) $): $ x_at (bk_E xs_L (xs_D BT)) {num(k)} = "
                  f"xc_q{self.distinct[self.slots[k]]} $ = (xg-pf '{full});")


def emit_le(v):
    o = v.to_bytes(8, 'little')

    def one(x):
        return f'(bytes_one {num(x)})'

    def b4(a):
        return f'(bk_4 {num(a[0])} {num(a[1])} {num(a[2])} {num(a[3])})'
    return f'(bytes_cat {b4(o[:4])} u4 {b4(o[4:])})'


def const_val(X):
    """value of a closed constant term of the program"""
    h = X[0]
    atoms = {'c1': 1, 'c2': 2, 'cz': 0, 'mz': 0, 'u1': 1, 'u2': 2, 'u4': 4, 'u8': 8, 'u100000000': 2 ** 32, 'ws_n7': 7,
             'ws_n4': 4, 'ws_n8': 8}
    if len(X) == 1:
        return atoms[h]
    if h in ('ms', 'cS'):
        return const_val(X[1]) + 1
    if h in ('Tb0', 'Tb1'):
        return 2 * const_val(X[1]) + (h == 'Tb1')
    if h == 'pMul':
        return const_val(X[1]) * const_val(X[2])
    if h == 'pAdd':
        return const_val(X[1]) + const_val(X[2])
    raise ValueError(X)


def data_pre(w):
    w("theorem xs_base: $ bk_base = " + num(BASE) + " $ = (xg-pf '(Teqtr bkI_base (EV (pAdd (x_entry) (x_lenMov)))));")
    w("theorem xs_dkB (BT: class) (sBT: $ ir_isSet BT $): $ bk_dk (xs_D BT) = u4 $ = (xf-pf '(xi_fst (ISS (u4)) "
      "(ir_pairIsSet (ISS (ir_pair (ms (mz)) (ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 sBT))));")
    w("theorem xs_ncB (BT: class) (sBT: $ ir_isSet BT $): $ bk_ncell (xs_D BT) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) $ = "
      "'(Teqtr (ax_mp tru (bkM_pow2D (La1i (xs_dkB sBT)))) xs_pw16);")


VUSE = {}
BITS = {8: ['c1'] * 8 + ['cz'] * 8, 7: ['c1'] * 7 + ['cz'] * 9}
W64 = '(ir_tWord (ir_w64))'


def cells_of(lay, bt):
    """(term s-expression, value) of the 208 data cells under the budget bits `bt`"""
    end = BASE + 10 * lay.bs[2]
    out = [('(mz)', 0)] * 3 + [('(ms (mz))', 1)] + [('(mz)', 0)] * 60
    for r in range(9):
        for i in range(16):
            if r == 0:
                out.append(('(pMul (ms (mz)) (u100000000))', 2 ** 32) if i == 0 else ('(mz)', 0))
            elif r in (6, 7):
                out.append(('(mz)', end))
            elif r == 8:
                out.append((f'({bt[i]})', 1 if bt[i] == 'c1' else 0) if bt else None)
            else:
                out.append(('(mz)', 0))
    return out


def data_section(w, sl, lay):
    """`xs_V<c>`: the value of data cell `c`; `xs_DP<n>`: the first `n` cells as the literal prefix"""
    w("theorem xs_dpB (BT: class) (sBT: $ ir_isSet BT $): $ bk_dp (xs_D BT) = (ir_pair (ms mz) (ir_pair mz (ir_pair mz "
      "(ir_pair mz cz)))) $ = (xf-pf '(Teqtr (xi_k_bk_fst_0 (xi_snd (ISS (u4)) (ir_pairIsSet (ISS (ir_pair (ms (mz)) "
      "(ir_pair (mz) (ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 sBT)))) (xi_fst (ISS (ir_pair (ms (mz)) (ir_pair (mz) "
      "(ir_pair (mz) (ir_pair (mz) (cz)))))) (xs_dts0 sBT))));")
    H = '(BT: class) (sBT: $ ir_isSet BT $) (src: $ bk_src xs_L (xs_D BT) $)'
    D = '(xs_D BT)'
    sl.addr(lay.bs[2])
    for V in (None, 8, 7):
        bt = BITS[V] if V else None
        cells = cells_of(lay, bt)
        rng = range(192) if V is None else range(192, 208)
        tag = '' if V is None else f'{V}_'
        hyp = H if V is None else ''
        Dt = D if V is None else f'xs_D{V}'
        for c in rng:
            term, v = cells[c]
            if c < 4:
                i = 3 - c
                hv = (f"(Teqtr (bkS_fencCong (Teqtr (xi_k_bk_at_0 xs_sig0) (AT ({' '.join([W64] * 4)}) {i}))) (Teqtr bkK_encW "
                      f"(Teqtr (xi_k_bk_at_0 (xs_dpB sBT)) (Teqtr (AT ((ms (mz)) (mz) (mz) (mz)) {i}) (EV {term})))))")
                dc = (f"(xs_dcFr (LT {c} 64) (NAT {i}) (mpbir (ordLtCongR xs_k0) (LT {i} 4)) (Teqtr (ADD1 {c} {i}) (Teqcom xs_k0)) {hv})")
            elif c < 64:
                nl = '(ordIrrefl (NAT 4))' if c == 4 else f'(ax_mp (LT 4 {c}) (ax_mp (NAT 4) xs_asym))'
                dc = f"(xs_dcZ (LT {c} 64) (mt (bi1i (ordLtCongR xs_k0)) {nl}))"
            else:
                r, i = divmod(c - 64, 16)
                if r == 8:
                    els = ' '.join(f'({b})' for b in bt)
                elif r == 0:
                    els = '(pMul (ms (mz)) (u100000000))' + ' (mz)' * 15
                else:
                    els = ' '.join(['(mz)'] * 16)
                at = f"(Teqtr (xi_k_bk_at_0 (xs_tc{r} sBT)) (AT ({els}) {i}))"
                if r in (6, 7):
                    hv = (f"(Teqtr (bkS_fencCong (xs_te{r} sBT)) (Teqtr (xs_encC (ISS (fe_S0))) (Teqtr (xi_k_bk_cv_1 {at}) "
                          f"(Teqtr (xs_cvI src (NAT 2) (mpbir (ordLtCongR xs_nb) (LT 2 14)) xs_bv2) "
                          f"(Teqtr (xi_k_bk_addr_0 xs_bs2) xs_addr{lay.bs[2]})))))")
                elif r == 8:
                    hv = f"(Teqtr (bkS_fencCong (xs_te{r} sBT)) (Teqtr xs_encW1 (Teqtr {at} (EV {term}))))"
                else:
                    hv = f"(Teqtr (bkS_fencCong (xs_te{r} sBT)) (Teqtr bkK_encW (Teqtr {at} (EV {term}))))"
                hc = (f"(Teqtr (Taddeq2 (Teqtr (Taddeq1 (Teqtr (Tmuleq2 (xs_ncB sBT)) (MUL {r} 16))) (ADD {16 * r} {i}))) "
                      f"(ADD 64 {16 * r + i}))")
                dc = (f"(xs_dcT (NAT {r}) (mpbir (ordLtCongR (xs_nt sBT)) (LT {r} 9)) (NAT {i}) (mpbir (ordLtCongR (xs_ncB sBT)) "
                      f"(LT {i} 16)) {hc} {dc_hv(hv)})")
            pf = f"(xs_dvAt src (NAT {c}) (xi_natSet (NAT {v})) {dc})"
            if V is not None:
                pf = pf.replace('sBT', f'xs_sBT{V}').replace('src', f'xs_srcB{V}')
                w(f"theorem xs_V{tag}{c}: $ x_at (bk_DV xs_L {Dt}) {num(c)} = {num(v)} $ = (xg-pf '{pf});")
            else:
                hs = '(BT: class)' + (' (sBT: $ ir_isSet BT $)' if 'sBT' in pf else '') + ' (src: $ bk_src xs_L (xs_D BT) $)'
                VUSE[c] = 'sBT' in pf
                w(f"theorem xs_V{c} {hs}: $ x_at (bk_DV xs_L {Dt}) {num(c)} = {num(v)} $ = (xg-pf '{pf});")
        # the prefix chain
        start = 0 if V is None else 192
        if V is None:
            w(f"theorem xs_DP0 (BT: class): $ xg_dpre (bk_DV xs_L {D}) mz = xc_d0 $ = 'xg_dpreZero;")
        for n in range(start, 192 if V is None else 208):
            v = cells[n][1]
            prev = (f'(xs_DP{n} sBT src)' if n else 'xs_DP0') if n < 192 else (f'xs_DP{V}_{n}' if n > 192 else f'(xs_DP{n} xs_sBT{V} xs_srcB{V})')
            val = (f'(xs_V{n} sBT src)' if VUSE[n] else f'(xs_V{n} src)') if n < 192 else f'xs_V{V}_{n}'
            tgt = f'xc_d{n + 1}' if n + 1 <= 199 else f'xc_d{V}_{n + 1}'
            pf = (f"(Teqtr (xg_dpreCong (Teqcom (SUC {n}))) (Teqtr (xg_dpreSucc (NAT {n}) (mpbir (bNatCong {val}) (NAT {v})) "
                  f"(mpbir (word_ltCongL {val}) (LT {v} {2 ** 64}))) (Teqtr (xi_k_bytes_cat_0 {prev}) (Teqtr (xi_k_bytes_cat_1 "
                  f"(MUL 8 {n})) (xi_k_bytes_cat_2 (Teqtr (wrCode_le64Cong {val}) {sl.le(v)}))))))")
            if V is None:
                w(f"theorem xs_DP{n + 1} {H}: $ xg_dpre (bk_DV xs_L {D}) {num(n + 1)} = {tgt} $ = (xg-pf '{pf});")
            else:
                w(f"theorem xs_DP{V}_{n + 1}: $ xg_dpre (bk_DV xs_L xs_D{V}) {num(n + 1)} = {tgt} $ = (xg-pf '{pf});")


def dc_hv(hv):
    return hv


def code_chain(w, sl):
    """`xs_K<n>`: the first `n` slots are the literal prefix `xc_k<n>`; `xs_Q<d>`, `xs_KS<n>`: octet sequences"""
    H = '(BT: class) (sBT: $ ir_isSet BT $) (src: $ bk_src xs_L (xs_D BT) $)'
    E = 'bk_E xs_L (xs_D BT)'
    for d in range(len(sl.distinct)):
        w(f"theorem xs_Q{d}: $ bytes_seq xc_q{d} {num(10)} $ = (xg-seq 'xc_q{d});")
    kuse = {}

    def kref(k):
        return 'xs_K0' if k == 0 else (f'(xs_K{k} sBT src)' if kuse[k] else f'(xs_K{k} src)')
    w(f"theorem xs_K0 (BT: class): $ xg_pre ({E}) mz = xc_k0 $ = 'xg_preZero;")
    w("theorem xs_KS0: $ bytes_seq xc_k0 mz $ = 'bytes_emptySeq;")
    for k, uses in sl.out:
        d = sl.distinct[sl.slots[k]]
        S = f'(xs_S{k} sBT src)' if uses else f'(xs_S{k} src)'
        pf = (f"(Teqtr (xg_preCong (Teqcom (SUC {k}))) (Teqtr (xg_preSucc (NAT {k}) (mpbir (wrW_seqCongM {S}) xs_Q{d})) "
              f"(Teqtr (xi_k_bytes_cat_0 {kref(k)}) (Teqtr (xi_k_bytes_cat_1 (MUL 10 {k})) (xi_k_bytes_cat_2 {S})))))")
        kuse[k + 1] = 'sBT' in pf
        hk = '(BT: class)' + (' (sBT: $ ir_isSet BT $)' if kuse[k + 1] else '') + ' (src: $ bk_src xs_L (xs_D BT) $)'
        w(f"theorem xs_K{k + 1} {hk}: $ xg_pre ({E}) {num(k + 1)} = xc_k{k + 1} $ = (xg-pf '{pf});")
        w(f"theorem xs_KS{k + 1}: $ bytes_seq xc_k{k + 1} {num(10 * k + 10)} $ = (xg-pf '(mpbi (xSqCong (ADD {10 * k} 10)) "
          f"(bytes_catSeq xs_KS{k} xs_Q{d})));")


def final_section(w, sl, lay):
    """The code of `xs_L` under `xs_D8` / `xs_D7` as a literal, the writer's bounds, the image"""
    T = lay.total
    vals = sorted({v for V in (8, 7) for _, v in cells_of(lay, BITS[V])})
    for v in vals:
        w(f"theorem xs_WS{v}: $ bytes_seq xc_v{v} u8 $ = (xg-pf '(mpbi (wrW_seqCongM {sl.le(v)}) "
          f"(wr_le64Seq (NAT {v}) (LT {v} {2 ** 64}))));")
    w("theorem xs_DS0: $ bytes_seq xc_d0 mz $ = 'bytes_emptySeq;")
    for V in (8, 7):
        cells = cells_of(lay, BITS[V])
        for n in range(208):
            if n + 1 <= 199 and V == 7:
                continue
            nm1 = f'xc_d{n + 1}' if n + 1 <= 199 else f'xc_d{V}_{n + 1}'
            sn1 = f'xs_DS{n + 1}' if n + 1 <= 199 else f'xs_DS{V}_{n + 1}'
            sn = f'xs_DS{n}' if n <= 199 else f'xs_DS{V}_{n}'
            w(f"theorem {sn1}: $ bytes_seq {nm1} {num(8 * n + 8)} $ = (xg-pf '(mpbi (xSqCong (ADD {8 * n} 8)) "
              f"(bytes_catSeq {sn} xs_WS{cells[n][1]})));")
    nc = 64 + 9 * 16
    csz = 10 * T + 8 * nc
    size = 120 + 10 + csz
    sl.le(size)
    cat_ = sl.ca(nc)
    for V in (8, 7):
        D = f'xs_D{V}'
        w(f"theorem xs_ncs{V}: $ bk_ncells {D} = {num(nc)} $ = (xg-pf '(Teqtr (Taddeq2 (Teqtr (pMulEq (xs_nt xs_sBT{V}) xs_nc{V}) "
          f"(MUL 9 16))) (ADD 64 144)));")
        lit = f'bytes_cat xc_k{T} {num(10 * T)} xc_d{V}_{nc}'
        w(f"theorem xs_code{V}: $ bk_code xs_L {D} = {lit} $ = (xg-pf '(Teqtr xg_code (Teqtr (xi_k_bytes_cat_0 (Teqtr "
          f"(xg_preCong xs_total) (xs_K{T} xs_sBT{V} xs_srcB{V}))) (Teqtr (xi_k_bytes_cat_1 (Teqtr (Tmuleq2 xs_total) (MUL 10 {T}))) "
          f"(xi_k_bytes_cat_2 (Teqtr (xg_dpreCong xs_ncs{V}) xs_DP{V}_{nc}))))));")
        w(f"theorem xs_cseq{V}: $ bytes_seq (bk_code xs_L {D}) {num(csz)} $ = (xg-pf '(mpbir (wrW_seqCongM xs_code{V}) "
          f"(mpbi (xSqCong (ADD {10 * T} {8 * nc})) (bytes_catSeq xs_KS{T} xs_DS{V}_{nc}))));")
        w(f"theorem xs_size{V}: $ wr_size bk_T0 u1 (bk_code xs_L {D}) = {num(size)} $ = (xg-pf '(Teqtr (Taddeq2 (Teqtr "
          f"(pAddEq xg_off (x_seqLength xs_cseq{V})) (ADD 10 {csz}))) (ADD 120 {10 + csz})));")
        w(f"theorem xs_wr{V}: $ wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code xs_L {D}) /\\ paLT (bk_ca xs_L (bk_ncells {D})) u80000000 $ = "
          f"(xg-pf '(iani (iani (iani xg_list xg_ne1) (iani (x_seqView xs_cseq{V}) (mpbir (word_ltCongL xs_size{V}) "
          f"(mpbir (ordLtCongR (SUC {2 ** 31})) (LT {size} {2 ** 31 + 1}))))) (mpbir (word_ltCongL (Teqtr (xi_k_bk_ca_1 xs_ncs{V}) "
          f"{cat_})) (LT {sl.db + 8 * nc} {2 ** 31}))));")
        w(f"theorem xs_image{V}: $ bk_image xs_L {D} = xc_elf{V} $ = (xg-pf '(Teqtr (xg_patch (Teqtr (wrCode_le64Cong xs_size{V}) "
          f"xs_W{size})) (xi_k_bytes_cat_2 (Teqtr (xi_k_bytes_cat_0 xg_entry) (Teqtr (xi_k_bytes_cat_1 xg_off) "
          f"(xi_k_bytes_cat_2 xs_code{V}))))));")


PUBLIC = """--| The closed images and the writer's bounds (this file is generated by `gen/genimg.py`)
pub theorem xc_wr8: $ wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code xc_L xc_D8) /\\ paLT (bk_ca xc_L (bk_ncells xc_D8)) u80000000 $ = 'xs_wr8;
pub theorem xc_wr7: $ wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code xc_L xc_D7) /\\ paLT (bk_ca xc_L (bk_ncells xc_D7)) u80000000 $ = 'xs_wr7;
pub theorem xc_image8: $ bk_image xc_L xc_D8 = xc_elf8 $ = 'xs_image8;
pub theorem xc_image7: $ bk_image xc_L xc_D7 = xc_elf7 $ = 'xs_image7;"""


def main():
    out = Path(sys.argv[1])
    full = all(os.environ.get(v) for v in ('XS_SLOTS', 'XS_DATA', 'XS_CHAIN')) and 'XS_MAXK' not in os.environ
    if out.name == 'image.mm1' and not full:
        sys.exit('x/image.mm1 needs XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 and no XS_MAXK; write partial images elsewhere')
    defs = gen.mmterm.load(gen.FE)
    blocks = gen.blocks_of_prog()
    lay = Layout(blocks, defs)
    slots, db, codes, eidx = emit.compile_blocks(xprog.blocks(), {h: h for h in range(9)})
    assert lay.total == len(slots), (lay.total, len(slots))
    for (j, m, t), k in eidx.items():
        assert lay.bs[j] + lay.gs[j, m] + lay.ns[j, m, t] == k, (j, m, t)
    L = []
    w = L.append
    # few imports, no extra files: mm0-rs copies every lisp global once per import path into every importing env
    w('import "xiImg.mm1";')
    w('import "xsGen.mm1";')
    w('')
    w('-- The generated `xg-pf` walks run close to the default 5 s, so a loaded machine times them out')
    w('do { (set-timeout 60000) };')
    w('')
    layout_section(w, lay)
    data_pre(w)
    sl = Slots(w, lay, blocks, slots)
    for r in range(9):
        c = 64 + 16 * r
        cl = sl.ca(c)
        w(f"theorem xs_taB{r} (BT: class) (sBT: $ ir_isSet BT $): $ bk_ta xs_L (xs_D BT) {num(r)} = {num(sl.db + 8 * c)} $ = "
          f"(xg-pf '(Teqtr (xi_k_bk_ca_1 (Teqtr (Taddeq2 (Teqtr (Tmuleq2 (xs_ncB sBT)) (MUL {r} 16))) (ADD 64 {16 * r}))) {cl}));")
    if os.environ.get('XS_SLOTS'):
        sl.run()
    if os.environ.get('XS_DATA'):
        for V in (8, 7):
            w(f"theorem xs_srcB{V}: $ bk_src xs_L xs_D{V} $ = '(xs_src{V} (mpbir (fev_validP xs_prog) fe_xValid));")
        data_section(w, sl, lay)
    if os.environ.get('XS_CHAIN'):
        code_chain(w, sl)
        final_section(w, sl, lay)
        w('')
        w(PUBLIC)
    out.write_text('\n'.join(L) + '\n')
    print('wrote', out, len(L), 'lines')


if __name__ == '__main__':
    main()
