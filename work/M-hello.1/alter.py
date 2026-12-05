"""Write altered copies of the joined spec: a changed last octet of each literal ELF, and a stale endpoint.

Usage: python3 -I alter.py JOINED.mm0 OUTDIR"""
from pathlib import Path
import re
import sys


def num(v):
    return 'mz' if v == 0 else f'(Tb{v & 1} {num(v >> 1)})'


spec = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
# def, its last octet (the last data octet) and the replacement
for name, d, old, new in (('payload-hello', 'cp_helloElf', 0x0a, 0x0b), ('payload-two', 'cp_twoElf', 0x20, 0x21)):
    m = re.search(rf'(?ms)^def {d}: class = \$.*?\$;', spec)
    assert m and spec.count(f'def {d}:') == 1, d
    o, n = f'(bytes_one {num(old)})', f'(bytes_one {num(new)})'
    i = m[0].rindex('(bytes_one ')
    assert m[0][i:].startswith(o) and m[0][i + len(o):].strip(') $;') == '', (d, m[0][i:])
    text = m[0][:i] + n + m[0][i + len(o):]
    (out / f'{name}.mm0').write_text(spec[:m.start()] + text + spec[m.end():])
m = re.search(r'(?ms)^theorem cp_helloCompile:.*?;', spec)
assert m and m[0].count('cp_ok cp_helloElf') == 1
(out / 'stale-endpoint.mm0').write_text(spec[:m.start()] + m[0].replace('cp_ok cp_helloElf', 'cp_ok cp_twoElf') + spec[m.end():])
print('3 altered endpoints written')
