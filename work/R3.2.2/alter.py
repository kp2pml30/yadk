"""Write altered copies of the joined spec: the last literal octet of `sx_elf` flipped in bit 0, and `sx_compile` naming
another image.

Usage: python3 -I alter.py JOINED.mm0 OUTDIR"""
from pathlib import Path
import re
import sys


def num(v):
    return 'mz' if v == 0 else f'(Tb{v & 1} {num(v >> 1)})'


spec = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
m = re.search(r'(?ms)^def sx_elf: class = \$.*?\$;', spec)
assert m and spec.count('def sx_elf:') == 1
i = m[0].rindex('(bytes_one ')
bits = re.match(r'\(bytes_one ((?:\(Tb[01] )*)mz', m[0][i:])
k = bits[1].count('(')
o = bits[0] + ')' * (k + 1)
assert m[0][i:].startswith(o), m[0][i:i + 200]
v = int(''.join(re.findall(r'Tb([01])', bits[1]))[::-1] or '0', 2)
n = f'(bytes_one {num(v ^ 1)})'
(out / 'payload-sum.mm0').write_text(spec[:m.start() + i] + n + spec[m.start() + i + len(o):])
m = re.search(r'(?ms)^theorem sx_compile:.*?;', spec)
assert m and m[0].count('bk_okv sx_elf') == 1
(out / 'stale-endpoint.mm0').write_text(spec[:m.start()] + m[0].replace('bk_okv sx_elf', 'bk_okv (bk_image cz)') + spec[m.end():])
print('2 altered endpoints written')
