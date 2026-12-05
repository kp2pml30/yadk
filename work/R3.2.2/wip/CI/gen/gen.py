"""Write sum/image.mm1: the hand-written lemmas of gen/lib.mm1 followed by the generated closed evaluation of `sum`.

Usage: python3 -I gen/gen.py OUT.mm1
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent

HEAD = '''import "elf.mm1";
import "accept.mm1";
import "../bk/enc.mm1";
'''


# Congruence lemmas `sxik_<def><i>`, in dependency order: (definition, class params, set params, kind, argument indexes);
# existing lemmas are registered as they are
CONG = [
    ('ir_pair', 'A B', '', 'c', [0, 1]),
    ('x_at', 'M I', '', 'c', [0]),
    ('pThe', 'C', '', 'c', [0]),
    ('bytes_one', 'L', '', 'c', [0]),
    ('bytes_cat', 'A N B', '', 'c', [0, 1, 2]),
    ('bk_hi', 'G', '', 'c', [0]),
    ('bk_lo', 'G', '', 'c', [0]),
    ('a64_rex', 'R B', '', 'c', [0, 1]),
    ('a64_modrm', 'G E', '', 'c', [0, 1]),
    ('bk_pad', 'N', '', 'c', [0]),
    ('bk_e2', 'B C', '', 'c', [0, 1]),
    ('bk_e3', 'B C D', '', 'c', [0, 1, 2]),
    ('bk_eMovI', 'G X', '', 'c', [0, 1]),
    ('bk_eMovR', 'S D', '', 'c', [0, 1]),
    ('bk_eAdd', 'S D', '', 'c', [0, 1]),
    ('bk_eSub', 'S D', '', 'c', [0, 1]),
    ('bk_eJrcxz', 'B', '', 'c', [0]),
    ('foldVal', 'R', 'z n v', 'w', [1]),
    ('bk_drop', 'L J', 'l', 'w', [0, 1]),
    ('bk_nth', 'L J X', '', 'w', [0, 1, 2]),
    ('bk_at', 'L J', '', 'c', [0, 1]),
    ('bk_fst', 'X', '', 'c', [0]),
    ('bk_snd', 'X', '', 'c', [0]),
    ('bk_bv', 'L J', '', 'c', [1]),
    ('bk_sig', 'L J', '', 'c', [1]),
    ('bk_body', 'L J', '', 'c', [1]),
    ('bk_len', 'L', '', 'c', [0]),
    ('bk_k', 'L J', '', 'c', [1]),
    ('bk_node', 'L J M', '', 'c', [1, 2]),
    ('bk_isOp', 'T', '', 'w', [0]),
    ('bk_chain', 'L J N', '', 'w', [1, 2]),
    ('bk_n', 'L J', '', 'c', [1]),
    ('bk_size', 'L J M', '', 'c', [1, 2]),
    ('bk_szG', 'L J', '', 'c', [1]),
    ('bk_sumStep', 'F', '', 'c', [0]),
    ('bk_sum', 'F N', '', 'c', [0, 1]),
    ('bk_no', 'L J M', '', 'c', [1, 2]),
    ('bk_bs', 'L J', '', 'c', [1]),
    ('bk_idx', 'L J M Q', '', 'c', [1, 2, 3]),
    ('bk_num', 'N', '', 'c', [0]),
    ('bk_reg', 'S', '', 'c', [0]),
    ('bk_slotOf', 'K M X', '', 'c', [0, 1, 2]),
    ('bk_regOf', 'K M X', '', 'c', [0, 1, 2]),
    ('bk_addrOf', 'L J M X', '', 'c', [1, 2, 3]),
    ('bk_tgt', 'L J M X', '', 'c', [1, 2, 3]),
    ('bk_addr', 'K', '', 'c', [0]),
    ('bk_jsz', 'A', '', 'c', [0]),
    ('bk_jcode', 'L J M X A O Q E', '', 'w', [1, 2, 3, 4, 5, 6, 7]),
    ('bk_ins', 'L J M Q E', '', 'w', [1, 2, 3, 4]),
]
KNOWN = {('x_at', 1): 'x_atCong', ('wr_le64', 0): 'wrCode_le64Cong'}


def cong_lines():
    out = ['', '--| Congruences of the definitions in each argument', 'do {',
           "  (sxic-lemma! 'wr_le64 'wrCode_le64Cong)", '};']
    for f, cls, sets, kind, idx in CONG:
        ps = cls.split()
        args = ps + sets.split()
        if f == 'foldVal':
            args = ['z', 'R', 'n', 'v']
        names = []
        for i in range(len(args)):
            if i not in idx and (f, i) not in KNOWN:
                names.append('#undef')
                continue
            if (f, i) in KNOWN:
                names.append(KNOWN[f, i])
                continue
            name = f'sxik_{f}{i}'
            names.append(name)
            a = [('Xc' if j == i else x) for j, x in enumerate(args)]
            b = [('Yc' if j == i else x) for j, x in enumerate(args)]
            keep = ' '.join(x for j, x in enumerate(args) if j != i and x in ps)
            binders = f'({keep} Xc Yc: class)' + (f' ({sets}: set)' if sets else '')
            rel = '<->' if kind == 'w' else '='
            out.append(f'theorem {name} {binders}: $ Xc = Yc -> ({f} {" ".join(a)} {rel} {f} {" ".join(b)}) $ ='
                       f" (sxic-cong '{f} {i});")
        out.append(f"do {{ (sxic-lemma! '{f} {' '.join(chr(39) + n if n != '#undef' else n for n in names)}) }};")
    return out


def main(out):
    sys.path.insert(0, str(HERE))
    import prog
    lib = (HERE / 'lib1.in').read_text()
    Path(out).write_text(HEAD + '\n' + lib + '\n'.join(cong_lines()) + '\n' + (HERE / 'lib2.in').read_text() +
                         (HERE / 'lib3.in').read_text() + '\n'.join(prog.lines()) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
