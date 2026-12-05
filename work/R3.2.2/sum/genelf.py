"""Write sum/elf.mm1: the octets of `sum`'s image as a literal tree in the shape of the encoding definitions.

`sx_elf` = header (R3.3.1's literal `wr_ehdr` / `wr_align` around the size) ++ entry `mov rax, 0` ++ code, the code a
left-nested `bytes_cat` of 10-octet slots, each shaped like its `bk_e*` definition; `sx_pad7` / `sx_pad8` /
`sx_pad10` are NOP runs. Only `bytes_cat` / `bytes_one` / `bytes_empty` / binary numerals. Usage: python3 -I genelf.py ELF OUT
"""
import struct
import sys

sys.path.insert(0, __import__('os').path.dirname(__file__))
import emit  # noqa: E402


def num(n):
    return 'mz' if n == 0 else '(Tb1 mz)' if n == 1 else f'({"Tb1" if n & 1 else "Tb0"} {num(n >> 1)})'


def one(v):
    return f'(bytes_one {num(v)})'


def cat(a, n, b):
    return f'(bytes_cat {a} {num(n)} {b})'


def le64(x):
    o = [one(v) for v in struct.pack('<Q', x)]
    return cat(cat(cat(o[0], 1, o[1]), 2, cat(o[2], 1, o[3])), 4, cat(cat(o[4], 1, o[5]), 2, cat(o[6], 1, o[7])))


def pad(n):
    return one(0x90) if n == 1 else cat(pad(n // 2), n // 2, pad(n - n // 2))


def slot(s):
    b = emit.octets(s)
    kind = s[0]
    if kind == 'movI':
        return cat(cat(one(b[0]), 1, one(b[1])), 2, le64(s[2]))
    if kind in emit.OPC:
        return cat(cat(cat(one(b[0]), 1, one(b[1])), 2, one(b[2])), 3, 'sx_pad7')
    if kind == 'nop':
        return 'sx_pad10'
    return cat(cat(one(b[0]), 1, one(b[1])), 2, 'sx_pad8')


def main():
    slots = emit.compile_blocks(emit.SUM)
    data = open(sys.argv[1], 'rb').read()
    assert data == emit.image(slots)
    code = 'bytes_empty'
    for k, s in enumerate(slots):
        code = cat(code, 10 * k, slot(s))
    header = cat(cat('wr_ehdr', 96, le64(len(data))), 104, cat(le64(len(data)), 8, 'wr_align'))
    body = cat(header, 120, cat(slot(('movI', emit.RAX, 0)), 10, code))
    with open(sys.argv[2], 'w') as f:
        f.write('import "prog.mm1";\n\n')
        for n in (7, 8, 10):
            f.write(f'def sx_pad{n}: class = $ {pad(n)} $;\n')
        f.write(f'--| The {len(data)} octets of the compiled `sum` ELF\n')
        f.write(f'def sx_elf: class = $ {body} $;\n')


if __name__ == '__main__':
    main()
