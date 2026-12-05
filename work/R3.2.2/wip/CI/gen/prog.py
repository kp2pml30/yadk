"""Generated closed evaluation of `sum`: block facts, slot entries, the code literal.

Mirrors `sum/prog.mm1` and the layout of `sum/emit.py`; every fact is checked by mm0-rs, the tables here only choose
which proofs to emit.
"""


def num(n):
    return 'mz' if n == 0 else f'({"Tb1" if n & 1 else "Tb0"} {num(n >> 1)})'


IRN = ['cz', 'ir_n1', 'ir_n2', 'ir_n3', 'ir_n4', 'ir_n5']
LIT = {3: ('c3', 'sxv_c3Set'), 0: ('cz', 'ir_czIsSet'), 1: ('c1', 'ir_c1IsSet'), 6: ('c6', 'sxv_c6Set')}
SIG = {0: 'cz', 1: 'sx_sigD', 2: 'sx_sigL'}

# (params, signature list proof, nodes); nodes as in emit.SUM, with the jump target blocks of `addr`
BLOCKS = [
    (0, 'sxa_czList', [('c64', 3), ('c64', 0), ('addr', 1, 2), ('jmp', 0, [1, 2])]),
    (2, '(sxa_l2list _ _)', [('c64', 0), ('eq', 1, 0), ('addr', 3, 1), ('addr', 2, 2),
                             ('br', 2, (1, [5]), (0, [5, 4]))]),
    (2, '(sxa_l2list _ _)', [('add', 1, 0), ('c64', 1), ('sub', 2, 0), ('addr', 1, 2), ('jmp', 0, [3, 1])]),
    (1, '(sxa_l1list _)', [('c64', 6), ('eq', 1, 0), ('exit', 0)]),
]


def args_term(a):
    return f'(ir_l1 {IRN[a[0]]})' if len(a) == 1 else f'(ir_l2 {IRN[a[0]]} {IRN[a[1]]})'


def node_term(nodes, m):
    n = nodes[m]
    kind = n[0]
    if kind == 'jmp':
        return f'(ir_jmp {IRN[n[1]]} {args_term(n[2])})'
    if kind == 'br':
        (x1, a1), (x2, a2) = n[2], n[3]
        return (f'(ir_br {IRN[n[1]]} (ir_jmp {IRN[x1]} {args_term(a1)}) '
                f'(ir_jmp {IRN[x2]} {args_term(a2)}))')
    if kind == 'exit':
        return f'(ir_exit {IRN[n[1]]})'
    rest = node_term(nodes, m + 1)
    if kind == 'c64':
        return f'(ir_op (ir_fConst64 {LIT[n[1]][0]}) cz {rest})'
    if kind == 'addr':
        return f'(ir_op (ir_fAddr {IRN[n[1]]} {SIG[n[2]]}) cz {rest})'
    f = {'eq': 'ir_fEq64', 'add': 'ir_fAdd64', 'sub': 'ir_fSub64'}[kind]
    return f'(ir_op {f} (ir_l2 {IRN[n[1]]} {IRN[n[2]]}) {rest})'


def jsz(a):
    return 2 * len(a) + 2


def jszp(a):
    return f'(sxiL_jsz{len(a)}{" _" * len(a)})'


def size(n):
    return {'c64': 1, 'addr': 1, 'add': 3, 'sub': 3, 'eq': 5, 'exit': 3}.get(n[0]) or (
        jsz(n[2]) if n[0] == 'jmp' else 2 + jsz(n[2][1]) + jsz(n[3][1]))


def layout():
    bs, at = [], 0
    nos = []
    for _, _, nodes in BLOCKS:
        bs.append(at)
        o, no = 0, []
        for n in nodes:
            no.append(o)
            o += size(n)
        no.append(o)
        nos.append(no)
        at += o
    return bs + [at], nos


def block_facts():
    out = ['', '--| Block facts of `sum`: nodes, parameter counts, terminators, slot counts and offsets']
    bs, nos = layout()
    for j, (k0, sl, nodes) in enumerate(BLOCKS):
        J = num(j)
        n = len(nodes) - 1
        for m in range(len(nodes)):
            t = node_term(nodes, m)
            pf = (f"'(Teqtr bk_nodeZero (ax_mp sxa_at{j} (sxa_atBody _ _ _)))" if m == 0 else
                  f"'(sxiL_nodeS ,(bkNat {m - 1}) ,(bkSuc {m - 1}) _ _ _ sxiB_nd{j}_{m - 1})")
            out.append(f'theorem sxiB_nd{j}_{m}: $ bk_node sx_L {J} {num(m)} = {t} $ = (sx-by {pf});')
        out.append(f"theorem sxiB_k{j}: $ bk_k sx_L {J} = {num(k0)} $ = (sx-by '(ax_mp sxa_at{j} ,(sx-kG '{sl})));")
        here = "(fn (a) '(exp (mpbird (Lsyl sxik_bk_isOp0 (Lsyl sxik_bk_node2 anr)) (La1i (sxiL_isOpAt _ _ _ ,(sxiB-nd " \
            f"{j} a))))))"
        out.append(f'theorem sxiB_n{j}: $ bk_n sx_L {J} = {num(n)} $ =\n'
                   f"  (sx-by '(sxiL_n ,(bkNat {n}) (sxiL_notOpAt _ _ sxiB_nd{j}_{n}) (sxiL_below ,(sxiB-below {n} {here}))));")
        for m, nd in enumerate(nodes):
            kind = nd[0]
            h = f'sxiB_nd{j}_{m}'
            if kind == 'c64':
                pf = f"(sx-by '(sxiL_szC64 {LIT[nd[1]][1]} _ _ {h}))"
            elif kind == 'addr':
                pf = f"(sx-by '(sxiL_szAddr _ _ _ _ {h}))"
            elif kind in ('add', 'sub'):
                pf = f"(sx-by '(sxiL_sizeK3 _ _ _ {h} (ax_mp mEqId {'orl' if kind == 'add' else 'orr'})))"
            elif kind == 'eq':
                pf = f"(sx-by '(sxiL_sizeK5 _ _ {h}))"
            elif kind == 'exit':
                pf = f"(sx-by '(sxiL_sizeExit _ {h}))"
            elif kind == 'jmp':
                pf = f"(sx-by '(Teqtr (sxiL_sizeJmp _ _ {h}) {jszp(nd[2])}))"
            else:
                a1, a2 = nd[2][1], nd[3][1]
                pf = (f"(sx-by '(Teqtr (sxiL_sizeBr _ _ _ _ _ {h}) (Teqtr (Taddeq2 (Teqtr (pAddEq {jszp(a1)} "
                      f"{jszp(a2)}) ,(bkAdd {jsz(a1)} {jsz(a2)}))) ,(bkAdd 2 {jsz(a1) + jsz(a2)}))))")
            out.append(f'theorem sxiB_sz{j}_{m}: $ bk_size sx_L {J} {num(m)} = {num(size(nd))} $ = {pf};')
        no = nos[j]
        out.append(f"theorem sxiB_no{j}_0: $ bk_no sx_L {J} mz = mz $ = 'sxiL_no0;")
        for m in range(len(nodes)):
            out.append(f'theorem sxiB_no{j}_{m + 1}: $ bk_no sx_L {J} {num(m + 1)} = {num(no[m + 1])} $ =\n'
                       f"  '(sxiL_noS ,(bkNat {m}) ,(bkSuc {m}) sxiB_no{j}_{m} sxiB_sz{j}_{m} ,(bkAdd {no[m]} {size(nodes[m])}));")
        out.append(f"theorem sxiB_bsz{j}: $ bk_bsz sx_L {J} = {num(no[-1])} $ = '(sxiL_bsz sxiB_n{j} ,(bkSuc {n}) sxiB_no{j}_{n + 1});")
    out.append("theorem sxiB_bs0: $ bk_bs sx_L mz = mz $ = 'sxiL_bs0;")
    for j in range(len(BLOCKS)):
        out.append(f'theorem sxiB_bs{j + 1}: $ bk_bs sx_L {num(j + 1)} = {num(bs[j + 1])} $ =\n'
                   f"  '(sxiL_bsS ,(bkNat {j}) ,(bkSuc {j}) sxiB_bs{j} sxiB_bsz{j} ,(bkAdd {bs[j]} {bs[j + 1] - bs[j]}));")
    out.append(f"theorem sxiB_total: $ bk_total sx_L = {num(bs[-1])} $ = '(Teqtr (sxik_bk_bs1 sxv_nb) sxiB_bs4);")
    return out


def lines():
    return block_facts()


CODE = 0x400082
LITEQ = {3: 'sxv_c3', 6: 'sxv_c6', 0: 'sxa_ecz', 1: 'sxa_ec1'}


def reg_p(j, k0, m):
    """bk_reg (pAdd (bk_k sx_L J) M) = 5 + k0 + m"""
    return f'(Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k{j}) ,(bkAdd {k0} {m}))) ,(bkAdd 5 {k0 + m}))'


def slot_of(k0, m, n):
    return k0 + m - 1 - n


def regof_p(j, k0, m, n):
    """bk_regOf (bk_k sx_L J) M (ir_n n) = 5 + slot"""
    s = slot_of(k0, m, n)
    km = f'(Teqtr (Taddeq1 sxiB_k{j}) ,(bkAdd {k0} {m}))'
    es = f'(Teqtr (Teqtr (Taddeq1 ,(bkAdd {s} {n})) ,(bkAdd {s + n} 1)) (Teqcom {km}))'
    ne = f'(sxiL_ne1 {km} ,(bkLt 1 {k0 + m}))'
    return f'(Teqtr (sxiL_regOf ,(bkNat {n}) ,(bkNat {s}) sxa_i{n} {es} {ne}) ,(bkAdd 5 {s}))'


def len_p(a):
    return f'(bk_listLen (sxa_l{len(a)}list{" _" * len(a)}))'


def at_p(a, t):
    nth = f'(sxa_l1n0 _)' if len(a) == 1 else f'(sxa_l2n{t} _ _)'
    return f'(ax_mp {nth} (sxa_nthAt _))'


def addr_p(j, nodes, m, x):
    i = m - 1 - x
    tb = nodes[i][1]
    of = (f'(sxiL_addrOf ,(bkNat {x}) ,(bkNat {i}) sxa_i{x} (Teqtr (Taddeq1 ,(bkAdd {i} {x})) ,(bkAdd {i + x} 1)) '
          f'(sxiL_ne1 mEqId ,(bkLt 1 {m})) _ _ _ sxiB_nd{j}_{i})')
    tgt = f'(sxiL_tgt {of} sxa_i{tb} ,(bkNat {tb}) ,(bkLt {tb} 4))'
    return tb, f'(Teqtr (sxik_bk_addr0 (Teqtr (sxik_bk_bs1 {tgt}) sxiB_bs{tb})) sxiA_addr{tb})'


def jcode(j, k0, nodes, m, x, a, o, oeq, p):
    """jump code phase p of a jump to x with arguments a at offset o: (proof, canonical E)"""
    n = len(a)
    if p < n:
        t = p
        regd = (f'(Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k{j}) ,(bkAdd {k0} {m}))) '
                f',(bkAdd {k0 + m} {t}))) ,(bkAdd 5 {k0 + m + t}))')
        e = (f'(Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 {at_p(a, t)}) {regof_p(j, k0, m, a[t])})) '
             f'(sxik_bk_eMovR1 {regd})))')
        q = f'(Teqcom (Teqtr (Taddeq1 {oeq}) ,(bkAdd {o} {t})))'
        lt = f'(mpbir (ordLtCongR {len_p(a)}) ,(bkLt {t} {n}))'
        return (f'(sxiJ_1 ,(bkNat {t}) {lt} {q} {e})',
                f'bk_eMovR {num(5 + slot_of(k0, m, a[t]))} {num(5 + k0 + m + t)}')
    if p < 2 * n:
        t = p - n
        regd = (f'(Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k{j}) ,(bkAdd {k0} {m}))) '
                f',(bkAdd {k0 + m} {t}))) ,(bkAdd 5 {k0 + m + t}))')
        e = f'(Teqcom (Teqtr (sxik_bk_eMovR0 {regd}) (sxik_bk_eMovR1 ,(bkAdd 5 {t}))))'
        q = f'(Teqcom (Teqtr (pAddEq {oeq} (Teqtr (Taddeq1 {len_p(a)}) ,(bkAdd {n} {t}))) ,(bkAdd {o} {n + t})))'
        lt = f'(mpbir (ordLtCongR {len_p(a)}) ,(bkLt {t} {n}))'
        return f'(sxiJ_2 ,(bkNat {t}) {lt} {q} {e})', f'bk_eMovR {num(5 + k0 + m + t)} {num(5 + t)}'
    if p == 2 * n:
        tb, ad = addr_p(j, nodes, m, x)
        q = f'(Teqcom (Teqtr (pAddEq {oeq} (Tb0eq {len_p(a)})) ,(bkAdd {o} {2 * n})))'
        bs, _ = layout()
        return f'(sxiJ_3 {q} (Teqcom (sxik_bk_eMovI1 {ad})))', f'bk_eMovI (Tb1 mz) {num(CODE + 10 * bs[tb])}'
    q = f'(Teqcom (Teqtr (pAddEq {oeq} (Teqtr (Taddeq1 (Tb0eq {len_p(a)})) ,(bkAdd {2 * n} 1))) ,(bkAdd {o} {2 * n + 1})))'
    return f'(sxiJ_4 {q} mEqId)', 'bk_eJmp'


def ins(j, k0, nodes, m, q):
    """(bk_ins proof, canonical E) of phase q of node m of block j"""
    nd = nodes[m]
    kind = nd[0]
    h = f'sxiB_nd{j}_{m}'
    g = num(5 + k0 + m)
    if kind == 'c64':
        lit = nd[1]
        return (f'(sxiI_c64 _ _ _ {LIT[lit][1]} {h} mEqId mEqId (Teqcom (Teqtr (sxik_bk_eMovI0 {reg_p(j, k0, m)}) '
                f'(sxik_bk_eMovI1 {LITEQ[lit]}))))', f'bk_eMovI {g} {num(lit)}')
    if kind == 'addr':
        return f'(sxiI_addr _ _ _ _ _ {h} mEqId mEqId mEqId)', 'bk_eNop'
    if kind in ('add', 'sub', 'eq'):
        x, y = nd[1], nd[2]
        rx, ry = num(5 + slot_of(k0, m, x)), num(5 + slot_of(k0, m, y))
        if q == 0:
            d = {'add': '(Lsyl orl orl)', 'sub': '(Lsyl orl orr)', 'eq': 'orr'}[kind]
            return (f'(sxiI_bin0 _ _ _ _ _ {h} mEqId (ax_mp mEqId {d}) mEqId (Teqcom (sxik_bk_eMovR0 {regof_p(j, k0, m, x)})))',
                    f'bk_eMovR {rx} (Tb1 mz)')
        if q == 1 and kind == 'add':
            return (f'(sxiI_add1 _ _ _ _ _ {h} mEqId mEqId mEqId (Teqcom (sxik_bk_eAdd0 {regof_p(j, k0, m, y)})))',
                    f'bk_eAdd {ry} (Tb1 mz)')
        if q == 1:
            d = 'orl' if kind == 'sub' else 'orr'
            return (f'(sxiI_sub1 _ _ _ _ _ {h} mEqId (ax_mp mEqId {d}) mEqId (Teqcom (sxik_bk_eSub0 {regof_p(j, k0, m, y)})))',
                    f'bk_eSub {ry} (Tb1 mz)')
        if kind != 'eq':
            d = 'orl' if kind == 'add' else 'orr'
            return (f'(sxiI_bin2 _ _ _ _ _ {h} mEqId (ax_mp mEqId {d}) mEqId (Teqcom (sxik_bk_eMovR1 {reg_p(j, k0, m)})))',
                    f'bk_eMovR (Tb1 mz) {g}')
        if q == 2:
            return (f'(sxiI_eq2 _ _ _ {h} mEqId mEqId (Teqcom (sxik_bk_eMovI0 {reg_p(j, k0, m)})))',
                    f'bk_eMovI {g} (Tb1 mz)')
        if q == 3:
            return f'(sxiI_eq3 _ _ _ {h} mEqId mEqId mEqId)', f'bk_eJrcxz {num(18)}'
        return f'(sxiI_eq4 _ _ _ {h} mEqId mEqId (Teqcom (sxik_bk_eMovI0 {reg_p(j, k0, m)})))', f'bk_eMovI {g} mz'
    if kind == 'exit':
        if q == 0:
            return (f'(sxiI_exit0 _ {h} mEqId (Teqcom (sxik_bk_eMovR0 {regof_p(j, k0, m, nd[1])})))',
                    f'bk_eMovR {num(5 + slot_of(k0, m, nd[1]))} {num(7)}')
        if q == 1:
            return f'(sxiI_exit1 _ {h} mEqId mEqId)', f'bk_eMovI mz {num(60)}'
        return f'(sxiI_exit2 _ {h} mEqId mEqId)', 'bk_eSys'
    if kind == 'jmp':
        pf, e = jcode(j, k0, nodes, m, nd[1], nd[2], 0, 'mEqId', q)
        return f'(sxiI_jmp _ _ {h} {pf})', e
    (x1, a1), (x2, a2) = nd[2], nd[3]
    if q == 0:
        return (f'(sxiI_br0 _ _ _ _ _ {h} mEqId (Teqcom (sxik_bk_eMovR0 {regof_p(j, k0, m, nd[1])})))',
                f'bk_eMovR {num(5 + slot_of(k0, m, nd[1]))} (Tb1 mz)')
    if q == 1:
        n1 = len(a1)
        return (f'(sxiI_br1 _ _ _ _ _ {h} mEqId (Teqcom (sxik_bk_eJrcxz0 (Teqtr (Taddeq1 (Teqtr (Tmuleq2 {len_p(a1)}) '
                f',(bkMul 20 {n1}))) ,(bkAdd {20 * n1} 28)))))', f'bk_eJrcxz {num(20 * n1 + 28)}')
    if q < 2 + jsz(a1):
        pf, e = jcode(j, k0, nodes, m, x1, a1, 2, 'mEqId', q - 2)
        return f'(sxiI_brJ1 _ _ _ _ _ {h} {pf})', e
    o = 2 + jsz(a1)
    pf, e = jcode(j, k0, nodes, m, x2, a2, o, f'(Teqtr (Taddeq2 {jszp(a1)}) ,(bkAdd 2 {jsz(a1)}))', q - o)
    return f'(sxiI_brJ2 _ _ _ _ _ {h} {pf})', e


def slots():
    """[(k, canonical E)] and the slot theorems `sxiS_k: x_at (bk_E sx_L) k = E`"""
    bs, nos = layout()
    out = ['', '--| Code addresses of the blocks',
           f"theorem sxiA_base: $ bk_base = {num(CODE)} $ = '(Teqtr (Teqcom (Teqtr (Taddeq2 (Tmul0 ,(bkNat 10))) "
           f"(Tadd0 bkE_baseNat))) (Teqtr (Teqcom bk_entryNext) (Teqtr (Taddeq1 ,(bkAdd {0x400000} 120)) "
           f",(bkAdd {0x400078} 10))));"]
    for b in range(len(BLOCKS)):
        out.append(f"theorem sxiA_addr{b}: $ bk_addr {num(bs[b])} = {num(CODE + 10 * bs[b])} $ = '(Teqtr (Taddeq1 sxiA_base) "
                   f"(Teqtr (Taddeq2 ,(bkMul 10 {bs[b]})) ,(bkAdd {CODE} {10 * bs[b]})));")
    out += ['', '--| The slot table of `sum`']
    es = []
    for j, (k0, _, nodes) in enumerate(BLOCKS):
        n = len(nodes) - 1
        for m, nd in enumerate(nodes):
            o = nos[j][m]
            for q in range(size(nd)):
                k = bs[j] + o + q
                h, e = ins(j, k0, nodes, m, q)
                eat = (f'(sxiL_EAt sx_src ,(bkNat {j}) (mpbir (ordLtCongR sxv_nb) ,(bkLt {j} 4)) ,(bkNat {m}) '
                       f'(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n{j}) ,(bkSuc {n}))) ,(bkLt {m} {n + 1})) ,(bkNat {q}) '
                       f'(mpbir (ordLtCongR sxiB_sz{j}_{m}) ,(bkLt {q} {size(nd)})) {h})')
                idx = f'(sxiL_idx sxiB_bs{j} sxiB_no{j}_{m} ,(bkAdd {o} {q}) ,(bkAdd {bs[j]} {o + q}))'
                out.append(f"theorem sxiS_{k}: $ x_at (bk_E sx_L) {num(k)} = {e} $ =\n"
                           f"  (sx-by '(Teqtr (x_atCong (Teqcom {idx})) {eat}));")
                es.append((k, e))
    return es, out


def lines():
    return block_facts() + slots()[1]


# Literal trees in the shape of `sum/genelf.py`: ('one', v) | ('cat', a, n, b) | ('pad', n) | ('var', name)
def t_one(v):
    return ('one', v)


def t_cat(a, n, b):
    return ('cat', a, n, b)


def t_pad(n):
    return t_one(0x90) if n == 1 else t_cat(t_pad(n // 2), n // 2, t_pad(n - n // 2))


def t_le64(bs):
    o = [t_one(v) for v in bs]
    return t_cat(t_cat(t_cat(o[0], 1, o[1]), 2, t_cat(o[2], 1, o[3])), 4,
                 t_cat(t_cat(o[4], 1, o[5]), 2, t_cat(o[6], 1, o[7])))


PADS = {7: 'sx_pad7', 8: 'sx_pad8', 10: 'sx_pad10'}


def t_str(t, pads=True):
    if t[0] == 'one':
        return f'(bytes_one {t[1] if isinstance(t[1], str) else num(t[1])})'
    if t[0] == 'pad':
        return PADS[t[1]]
    return f'(bytes_cat {t_str(t[1])} {num(t[2])} {t_str(t[3])})'


def t_bel(t):
    """(length, proof of bkE_bel t length)"""
    if t[0] == 'one':
        return 1, 'bkE_belOne'
    if t[0] == 'pad':
        return t_bel(t_pad(t[1]))
    la, pa = t_bel(t[1])
    assert la == t[2]
    lb, pb = t_bel(t[3])
    return t[2] + lb, f'(bkE_belCat ,(bkNat {t[2]}) ,(bkNat {lb}) ,(bkAdd {t[2]} {lb}) {pa} {pb})'


def le_bytes(x):
    return [(x >> (8 * i)) & 255 for i in range(7)] + [x >> 56]


def s_e3(b, c, d):
    return t_cat(t_cat(t_cat(t_one(b), 1, t_one(c)), 2, t_one(d)), 3, ('pad', 7))


def s_e2(b, c):
    return t_cat(t_cat(t_one(b), 1, t_one(c)), 2, ('pad', 8))


def s_movI(b0, b1, bs):
    return t_cat(t_cat(t_one(b0), 1, t_one(b1)), 2, t_le64(bs))


def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()

    def go(i):
        if toks[i] == '(':
            out, i = [], i + 1
            while toks[i] != ')':
                x, i = go(i)
                out.append(x)
            return out, i + 1
        return toks[i], i + 1
    out, i = [], 0
    while i < len(toks):
        x, i = go(i)
        out.append(x)
    return out


def val(e):
    if e == 'mz':
        return 0
    return 2 * val(e[1]) + (1 if e[0] == 'Tb1' else 0)


def e_struct(e):
    p = parse(e)
    return (p[0],) + tuple(val(a) for a in p[1:])


OPC = {'bk_eMovR': 0x89, 'bk_eAdd': 0x01, 'bk_eSub': 0x29}


def rex(r, b):
    return 0x48 | (r >> 3) << 2 | (b >> 3)


def modrm(r, b):
    return 0xC0 | (r & 7) << 3 | (b & 7)


def e_lit(es):
    k = es[0]
    if k == 'bk_eMovI':
        g, x = es[1:]
        return s_movI(0x48 | g >> 3, 0xB8 + (g & 7), le_bytes(x))
    if k in OPC:
        s, d = es[1:]
        return s_e3(rex(s, d), OPC[k], modrm(s, d))
    if k == 'bk_eNop':
        return ('pad', 10)
    if k == 'bk_eJrcxz':
        return s_e2(0xE3, es[1])
    return s_e2(*{'bk_eJmp': (0xFF, 0xE1), 'bk_eSys': (0x0F, 0x05)}[k])


def hi_p(r):
    if r < 8:
        return f"'(ax_mp ,(bkLt {r} 8) wr_iteT)"
    nl = f'(ordIrrefl ,(bkNat 8))' if r == 8 else f'(sxa_nlt ,(bkNat 8) ,(bkLt 8 {r}))'
    return f"'(ax_mp {nl} wr_iteF)"


def rex_p(s, d):
    hs, hd = s >> 3, d >> 3
    return (f'(Teqtr (Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi{s}) ,(bkMul 4 {hs})) sxiR_hi{d}) ,(bkAdd {4 * hs} {hd}))) '
            f',(bkAdd 72 {4 * hs + hd}))')


def modrm_p(s, d):
    ls, ld = s & 7, d & 7
    return (f'(Teqtr (Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo{s}) ,(bkMul 8 {ls})) sxiR_lo{d}) ,(bkAdd {8 * ls} {ld}))) '
            f',(bkAdd 192 {8 * ls + ld}))')


def le_p(x):
    """proof of wr_le64 x = its literal"""
    def dm(v):
        r, q = v & 255, v >> 8
        xd = f'(Teqtr (Taddeq2 ,(bkMul 256 {q})) ,(bkAdd {r} {256 * q}))'
        return f'(ax_mp {xd} (ax_mp ,(bkNat {q}) (ax_mp ,(bkLt {r} 256) (ax_mp ,(bkNat {r}) wr_divmodEq))))'
    h = [None]
    for k in range(1, 8):
        v = x >> (8 * (k - 1))
        h.append(f'(anri {dm(v)})' if k == 1 else f'(Teqtr (sxiW_hiEq {h[k - 1]}) (anri {dm(v)}))')
    lo = [f'(anli {dm(x)})'] + [f'(Teqtr (sxiW_loEq {h[k]}) (anli {dm(x >> (8 * k))}))' for k in range(1, 7)]
    o = [f'(sxik_bytes_one0 {p})' for p in lo + [h[7]]]

    def c(a, b):
        return f'(Teqtr (sxik_bytes_cat0 {a}) (sxik_bytes_cat2 {b}))'
    return c(c(c(o[0], o[1]), c(o[2], o[3])), c(c(o[4], o[5]), c(o[6], o[7])))


def literal():
    es, _ = slots()
    regs, les, out = set(), set(), ['', '--| Slot octets: registers, immediates, the literal slots']
    structs = [e_struct(e) for _, e in es]
    for s in structs:
        if s[0] in OPC:
            regs |= {s[1], s[2]}
        if s[0] == 'bk_eMovI':
            regs.add(s[1])
            les.add(s[2])
    for r in sorted(regs):
        out.append(f'theorem sxiR_hi{r}: $ bk_hi {num(r)} = {num(r >> 3)} $ = {hi_p(r)};')
        out.append(f"theorem sxiR_lo{r}: $ bk_lo {num(r)} = {num(r & 7)} $ = '(ax_mp (iani ,(bkNat {r & 7}) "
                   f"(Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi{r}) ,(bkMul 8 {r >> 3}))) ,(bkAdd {8 * (r >> 3)} {r & 7}))) bkE_loEq);")
    for x in sorted(les):
        out.append(f"theorem sxiW_{x}: $ wr_le64 {num(x)} = {t_str(t_le64(le_bytes(x)))} $ = '{le_p(x)};")
    # length bounds of the slot shapes, at classes
    shapes = {
        'e3': (s_e3('B', 'C', 'D'), 'B C D'),
        'e2': (s_e2('B', 'C'), 'B C'),
        'movI': (s_movI('P', 'Q', ['B0', 'B1', 'B2', 'B3', 'B4', 'B5', 'B6', 'B7']), 'P Q B0 B1 B2 B3 B4 B5 B6 B7'),
        'nop': (('pad', 10), ''),
    }
    for name, (t, vs) in shapes.items():
        n, pf = t_bel(t)
        assert n == 10
        binders = f' ({vs}: class)' if vs else ''
        out.append(f"theorem sxiBel_{name}{binders}: $ bkE_bel {t_str(t)} bk_ten $ = '{pf};")
    seen = {}
    for k, s in enumerate(structs):
        e = es[k][1]
        if e in seen:
            continue
        seen[e] = k
        kind = s[0]
        if kind == 'bk_eMovI':
            g = s[1]
            pf = (f"'(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi{g}) ,(bkAdd 0 {g >> 3}))) ,(bkAdd 72 {g >> 3})) "
                  f"(Teqtr (Taddeq2 sxiR_lo{g}) ,(bkAdd 184 {g & 7})) sxiW_{s[2]})")
        elif kind in OPC:
            pf = f"'(sxiE_e3 {rex_p(s[1], s[2])} {modrm_p(s[1], s[2])})"
        elif kind == 'bk_eNop':
            pf = "'sxiP_10"
        else:
            pf = "'sxiE_e2"
        out.append(f'theorem sxiE_{k}: $ {e} = {t_str(e_lit(s))} $ = {pf};')
    shape = {'bk_eMovI': 'movI', 'bk_eNop': 'nop', 'bk_eJrcxz': 'e2', 'bk_eJmp': 'e2', 'bk_eSys': 'e2'}
    out += ['', '--| The code, slot by slot', 'local def sxiC_c0: class = $ bytes_empty $;',
            "theorem sxiC_s0: $ sxiC_pre (bk_E sx_L) mz = sxiC_c0 $ = 'sxiC_zero;"]
    for k, s in enumerate(structs):
        eq = f'(Teqtr sxiS_{k} sxiE_{seen[es[k][1]]})'
        bel = f'(mpbir (sxiC_belCong {eq}) sxiBel_{shape.get(s[0], "e3")})'
        out.append(f'local def sxiC_c{k + 1}: class = $ bytes_cat sxiC_c{k} {num(10 * k)} {t_str(e_lit(s))} $;')
        out.append(f"theorem sxiC_s{k + 1}: $ sxiC_pre (bk_E sx_L) {num(k + 1)} = sxiC_c{k + 1} $ =\n"
                   f"  '(Teqtr (sxiC_preCong (Teqcom ,(bkSuc {k}))) (Teqtr (sxiC_succ ,(bkNat {k}) {bel}) (Teqtr "
                   f"(sxik_bytes_cat0 sxiC_s{k}) (Teqtr (sxik_bytes_cat1 ,(bkMul 10 {k})) (sxik_bytes_cat2 {eq})))));")
    out.append(f"theorem sxiC_code: $ bk_code sx_L = sxiC_c{len(structs)} $ =\n  (fresh '(Teqtr (sxiC_preCong sxiB_total) sxiC_s{len(structs)}));")
    return out


def lines():
    return block_facts() + slots()[1] + literal()


def seq_e(s):
    """bytes_seq of a canonical slot, from the encoding lemmas of `bk/enc.mm1`"""
    k = s[0]
    if k in OPC:
        f = {'bk_eMovR': 'bk_eMovRSeq', 'bk_eAdd': 'bk_eAddSeq', 'bk_eSub': 'bk_eSubSeq'}[k]
        return f'({f} ,(bkNat {s[1]}) ,(bkLt {s[1]} 16) ,(bkNat {s[2]}) ,(bkLt {s[2]} 16))'
    if k == 'bk_eMovI':
        return f'(bk_eMovISeq ,(bkNat {s[1]}) ,(bkLt {s[1]} 16) ,(bkNat {s[2]}) ,(bkLt {s[2]} {2 ** 64}))'
    if k == 'bk_eJrcxz':
        return f'(bk_eJrcxzSeq ,(bkNat {s[1]}) ,(bkLt {s[1]} 256))'
    return {'bk_eNop': 'bk_eNopSeq', 'bk_eJmp': 'bk_eJmpSeq', 'bk_eSys': 'bk_eSysSeq'}[k]


SIZE = 650


def final():
    es, _ = slots()
    structs = [e_struct(e) for _, e in es]
    n = len(structs)
    out = ['', '--| The code is a sequence of 520 octets']
    seen = {}
    for k, s in enumerate(structs):
        if es[k][1] in seen:
            continue
        seen[es[k][1]] = k
        out.append(f"theorem sxiQe_{k}: $ bytes_seq {t_str(e_lit(s))} {num(10)} $ = '(mpbi (wrCode_seqCongL sxiE_{k}) {seq_e(s)});")
    out.append("theorem sxiQ_0: $ bytes_seq sxiC_c0 mz $ = 'bytes_emptySeq;")
    for k in range(n):
        out.append(f"theorem sxiQ_{k + 1}: $ bytes_seq sxiC_c{k + 1} {num(10 * k + 10)} $ = "
                   f"'(mpbi (xSqCong ,(bkAdd {10 * k} 10)) (bytes_catSeq sxiQ_{k} sxiQe_{seen[es[k][1]]}));")
    out.append(f"theorem sxiQ_code: $ bytes_seq (bk_code sx_L) {num(10 * n)} $ = '(mpbir (wrCode_seqCongL sxiC_code) sxiQ_{n});")
    off = "(Teqtr (wrCode_offCong Tb10) (Teqtr (wr_offSucc pZeroNat) (Teqtr (pAddEq wr_offZero (wr_insLenMov bkE_notSys)) ,(bkAdd 0 10))))"
    out.append(f"theorem sxiH_off: $ wr_off bk_T0 u1 = {num(10)} $ = '{off};")
    out.append(f"theorem sxiH_size: $ wr_size bk_T0 u1 (bk_code sx_L) = {num(SIZE)} $ =\n"
               f"  '(Teqtr (Taddeq2 (Teqtr (pAddEq sxiH_off (x_seqLength sxiQ_code)) ,(bkAdd 10 {10 * n}))) ,(bkAdd 120 {10 + 10 * n}));")
    out.append(f"theorem sxiW_{SIZE}: $ wr_le64 {num(SIZE)} = {t_str(t_le64(le_bytes(SIZE)))} $ = '{le_p(SIZE)};")
    le = f'(Teqtr (wrCode_le64Cong sxiH_size) sxiW_{SIZE})'
    out.append(f"theorem sxiH_header: $ wr_header (wr_size bk_T0 u1 (bk_code sx_L)) = bytes_cat (bytes_cat wr_ehdr {num(96)} "
               f"{t_str(t_le64(le_bytes(SIZE)))}) {num(104)} (bytes_cat {t_str(t_le64(le_bytes(SIZE)))} {num(8)} wr_align) $ =\n"
               f"  '(Teqtr (sxik_bytes_cat0 (sxik_bytes_cat2 {le})) (sxik_bytes_cat2 (sxik_bytes_cat0 {le})));")
    entry = t_str(s_movI(0x48, 0xB8, le_bytes(0)))
    enc = "(Teqtr (wr_encMovEq bkE_notSys) (Teqtr (ax_mp tru (wrCode_movCong (La1i bkE_T0) (La1i bkE_wimm))) (sxik_bytes_cat2 sxiW_0)))"
    out.append(f"theorem sxiH_enc: $ wr_enc bk_T0 bk_Z0 bk_Z0 u1 mz = {entry} $ = '{enc};")
    out.append(f"theorem sxiH_code: $ wr_code bk_T0 bk_Z0 bk_Z0 u1 u1 = {entry} $ =\n"
               "  (fresh '(Teqtr (wrCode_codeCong Tb10) (Teqtr (wr_codeSucc pZeroNat) (Teqtr (sxik_bytes_cat0 wr_codeZero)\n"
               "    (Teqtr (sxik_bytes_cat1 wr_offZero) (Teqtr (sxiH_catE (mpbir (wrCode_seqCongL (wr_encMovEq bkE_notSys))\n"
               "      (wrCode_movSeq (ax_mp bkE_T0 (Lsyl orl orl)) (mpbir (bNatCong bkE_wimm) pZeroNat)\n"
               "        (mpbir (word_ltCongL bkE_wimm) sxa_mCz)))) sxiH_enc))))));")
    ins0 = ("(iani (iani (ax_mp bkE_T0 (Lsyl orl (Lsyl orl orl))) (ax_mp bkE_Z0 orl)) (iani (iani (mpbir (bNatCong bkE_Z0) "
            "pZeroNat) (mpbir (word_ltCongL bkE_wimm) sxa_mCz)) (La1i (iani bkE_Z0 bkE_Z0))))")
    lst = f"(iani tu1 (!! ax_gen k (mpbird (Lsyl wrCode_insOkCong (sylc sxa_lt1 (Lsyl indNatCv anl) anr)) (La1i {ins0}))))"
    lim = 2 ** 31
    out += ['', '--| The writer accepts the code of `sum`, and its image is the literal `sx_elf`',
            "pub theorem sx_wrOk: $ wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code sx_L) $ =",
            f"  (fresh '(iani (iani {lst} (mt Teqcom (bkT_neOf pZeroNat ,(bkLt 0 1))))",
            f"    (iani (x_seqView sxiQ_code) (mpbir (word_ltCongL sxiH_size) (mpbir (ordLtCongR ,(bkSuc {lim})) ,(bkLt {SIZE} {lim + 1}))))));",
            "pub theorem sx_image: $ bk_image sx_L = sx_elf $ =",
            "  '(Teqtr (sxik_bytes_cat0 sxiH_header) (sxik_bytes_cat2 (Teqtr (sxik_bytes_cat0 sxiH_code)",
            "    (Teqtr (sxik_bytes_cat1 sxiH_off) (sxik_bytes_cat2 sxiC_code)))));"]
    return out


def lines():
    return block_facts() + slots()[1] + literal() + final()
