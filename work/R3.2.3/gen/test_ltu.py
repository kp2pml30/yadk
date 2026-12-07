"""Exercise the compare lowering in a real ELF, independently of the YAIR evaluator."""
import itertools
import subprocess
import tempfile
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import emit
import genelf

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'R3.2.2'))
import extract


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
        defs = [f'def xc_pad{n}: class = $ {genelf.pad(n)} $;' for n in (2, 6, 7, 8)]
        defs.extend(f'def q{i}: class = $ {genelf.slot(b)} $;' for i, b in enumerate(raw[4:18]))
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
