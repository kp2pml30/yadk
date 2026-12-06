"""Generate x/xsImg.mm1: the slot layout, the slot table and the data cells of `xs_L`, and the literal image.

Usage: python3 -I genimg.py OUT
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen  # noqa: E402
from gen import num, sx, show, irlist, idx  # noqa: E402

sys.path.insert(0, str(gen.R323 / 'gen'))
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
                'ir_fEq64': 7, 'ir_fGet': 9}[nd.f[0]]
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
                elif h == 'ir_fEq64':
                    pf = f"(xs_szEq (ISS {sx(nd.a)}) {K} {d})"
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


def main():
    out = Path(sys.argv[1])
    defs = gen.mmterm.load(gen.FE)
    blocks = gen.blocks_of_prog()
    lay = Layout(blocks, defs)
    slots, db, codes, eidx = emit.compile_blocks(xprog.blocks(), {h: h for h in range(9)})
    assert lay.total == len(slots), (lay.total, len(slots))
    for (j, m, t), k in eidx.items():
        assert lay.bs[j] + lay.gs[j, m] + lay.ns[j, m, t] == k, (j, m, t)
    L = []
    w = L.append
    w('import "xsImgLib.mm1";')
    w('import "xsGen.mm1";')
    w('')
    layout_section(w, lay)
    out.write_text('\n'.join(L) + '\n')
    print('wrote', out, len(L), 'lines')


if __name__ == '__main__':
    main()
