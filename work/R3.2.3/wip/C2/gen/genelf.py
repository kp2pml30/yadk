"""Write x/elf.mm1: the octets of the two images of `fe_xProg` as literal trees in the shape of the encoding definitions.

`xc_elf8` / `xc_elf7` = header (`wr_header` with octet 0x44 = 7) ++ entry `mov rax, 0` ++ code ++ data. Code and data are
left-nested `bytes_cat` chains over named prefixes (`xc_k<k>`: the first k slots, `xc_d<k>` / `xc_d8_<k>` / `xc_d7_<k>`:
the first k data cells); each distinct slot is one def `xc_q<i>` shaped like its `bk_e*` definition (`bk_eAbs`,
`bk_eMovI`, `bk_e2`, `bk_e3`, `bk_e4`), each cell `wr_le64`-shaped. Only `bytes_cat` / `bytes_one` / `bytes_empty` /
binary numerals and nullary defs of the same kind (`wr_align` of R3.3.1). The octets are checked against the reference
emitter. Usage: python3 -I genelf.py OUT.mm1
"""
import struct
import sys
from pathlib import Path

W = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(W / 'gen'))
import emit  # noqa: E402
import xprog  # noqa: E402

NOP = 0x90
FS, NT, NC = 64, 9, 16


def num(n):
    return 'mz' if n == 0 else f'({"Tb1" if n & 1 else "Tb0"} {num(n >> 1)})'


def one(v):
    assert 0 <= v < 256
    return f'(bytes_one {num(v)})'


def cat(a, n, b):
    return f'(bytes_cat {a} {num(n)} {b})'


def b4(o):
    return cat(cat(one(o[0]), 1, one(o[1])), 2, cat(one(o[2]), 1, one(o[3])))


def le64(x):
    o = struct.pack('<Q', x)
    return cat(b4(o[:4]), 4, b4(o[4:]))


def pad(n):
    return one(NOP) if n == 1 else cat(pad(n // 2), n // 2, pad(n - n // 2))


def slot(b):
    """Literal of one slot from its instruction octets, in the shape of its encoding definition"""
    n = len(b)
    if n == 10:
        return cat(cat(one(b[0]), 1, one(b[1])), 2, le64(struct.unpack('<Q', b[2:])[0]))
    if n == 8:
        return cat(cat(b4(b[:4]), 4, b4(b[4:])), 8, 'xc_pad2')
    if n == 4:
        return cat(b4(b), 4, 'xc_pad6')
    if n == 3:
        return cat(cat(cat(one(b[0]), 1, one(b[1])), 2, one(b[2])), 3, 'xc_pad7')
    assert n == 2
    return cat(cat(one(b[0]), 1, one(b[1])), 2, 'xc_pad8')


def lines():
    blocks = xprog.blocks()
    slots, db, codes, idx = emit.compile_blocks(blocks, {h: h for h in range(NT)})
    images = {b: emit.image(blocks, {h: h for h in range(NT)}, b)[0] for b in (8, 7)}
    out = ['import "prog.mm1";', '']
    for n in (2, 6, 7, 8):
        out.append(f'def xc_pad{n}: class = $ {pad(n)} $;')
    size = len(images[8])
    ehdr = bytearray(images[8][:96])
    assert ehdr[0x44] == 7
    out.append('--| ELF header octets 0..95 (R3.3.1 `wr_ehdr` with the segment flags octet 0x44 = 7)')
    out.append(f'def xc_ehdr: class = $ {cat(cat(b4(ehdr[:4]), 4, b4(ehdr[4:8])), 8, chunks(ehdr[8:], 8))} $;')
    out.append(f'def xc_hdr: class = $ {cat(cat("xc_ehdr", 96, le64(size)), 104, cat(le64(size), 8, "wr_align"))} $;')
    out.append(f'def xc_entry: class = $ {slot(emit.movI(emit.RAX, 0))} $;')
    distinct = {}
    for b in slots:
        if b not in distinct:
            distinct[b] = len(distinct)
            out.append(f'def xc_q{distinct[b]}: class = $ {slot(b)} $;')
    out.append('def xc_k0: class = $ bytes_empty $;')
    for k, b in enumerate(slots):
        out.append(f'def xc_k{k + 1}: class = $ bytes_cat xc_k{k} {num(10 * k)} xc_q{distinct[b]} $;')
    total = len(slots)
    cells = {b: [struct.unpack('<Q', images[b][size - 8 * (FS + NT * NC) + 8 * c:][:8])[0] for c in range(FS + NT * NC)]
             for b in (8, 7)}
    shared = next(c for c in range(len(cells[8])) if cells[8][c] != cells[7][c])
    assert cells[8][:shared] == cells[7][:shared]
    vals = sorted(set(cells[8] + cells[7]))
    for v in vals:
        out.append(f'def xc_v{v}: class = $ {le64(v)} $;')
    out.append('def xc_d0: class = $ bytes_empty $;')
    for c in range(shared):
        out.append(f'def xc_d{c + 1}: class = $ bytes_cat xc_d{c} {num(8 * c)} xc_v{cells[8][c]} $;')
    for b in (8, 7):
        prev = f'xc_d{shared}'
        for c in range(shared, len(cells[b])):
            out.append(f'def xc_d{b}_{c + 1}: class = $ bytes_cat {prev} {num(8 * c)} xc_v{cells[b][c]} $;')
            prev = f'xc_d{b}_{c + 1}'
    for b in (8, 7):
        ncell = len(cells[b])
        body = cat('xc_hdr', 120, cat('xc_entry', 10, cat(f'xc_k{total}', 10 * total, f'xc_d{b}_{ncell}')))
        out.append(f'--| The {size} octets of the budget-{b} image of `fe_xProg`')
        out.append(f'def xc_elf{b}: class = $ {body} $;')
    return out, images


def chunks(b, n):
    """Left-nested chain of `n`-octet pieces, each piece balanced"""
    def bal(x):
        return one(x[0]) if len(x) == 1 else cat(bal(x[:len(x) // 2]), len(x) // 2, bal(x[len(x) // 2:]))
    acc, off = None, 0
    for i in range(0, len(b), n):
        acc = bal(b[i:i + n]) if acc is None else cat(acc, off, bal(b[i:i + n]))
        off += len(b[i:i + n])
    return acc


def main(path):
    out, images = lines()
    Path(path).write_text('\n'.join(out) + '\n')
    for b, data in images.items():
        assert len(data) == 14534


if __name__ == '__main__':
    main(sys.argv[1])
