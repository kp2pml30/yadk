"""Exercise the compare lowering in a real ELF, independently of the YAIR evaluator: the a64 model's `shr`/`jrcxz`
slots, which fe_xProg's images do not use, run on the machine."""
import itertools
import struct
import subprocess
import tempfile
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import emit

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'R3.2.2'))
import extract


# The literal octet trees x/elf's defs are written in (the shapes of the encoding definitions)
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
    return one(emit.NOP) if n == 1 else cat(pad(n // 2), n // 2, pad(n - n // 2))


def literal_slot(b):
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


def compare(x, y):
    body = ('op', ('c64', x), [], ('op', ('c64', y), [],
            ('op', ('ltu',), [1, 0], ('exit', 0))))
    blocks = [('mz', [], body), ('ws_xRet', ['word1'], ('exit', 0))]
    image, count = emit.image(blocks, {}, 0)
    assert count == 2 + 2 + 14 + 3 + 3, count
    k = emit.CODE - emit.BASE + 4 * 10
    slot = lambda q: image[k + 10*q:k + 10*(q+1)]
    assert slot(11) == b'\xe3\x12' + b'\x90'*8
    assert slot(11)[1] + 11*10 + 2 == 13*10
    assert slot(3) == slot(6) == slot(9) == b'\x48\xc1\xe9\x3f' + b'\x90'*6
    if x == y == 0:
        # Round-trip the 14 literal slot trees with the stock MM0 octet extractor.
        raw, *_ = emit.compile_blocks(blocks, {})
        defs = [f'def xc_pad{n}: class = $ {pad(n)} $;' for n in (2, 6, 7, 8)]
        defs.extend(f'def q{i}: class = $ {literal_slot(b)} $;' for i, b in enumerate(raw[4:18]))
        literal = extract.Expander(extract.statements('\n'.join(defs)))
        for i in range(14):
            assert literal.named(f'q{i}') == slot(i), i
    return image


def main():
    half = 1 << 63
    values = (0, 1, half-1, half, half+1, 2*half-2, 2*half-1)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp, 'compare')
        for x, y in itertools.product(values, repeat=2):
            exe.write_bytes(compare(x, y))
            exe.chmod(0o700)
            got = subprocess.run([exe], timeout=2, check=False).returncode
            assert got == int(x < y), (x, y, got)
    print('49 unsigned ELF comparisons passed')


if __name__ == '__main__':
    main()
