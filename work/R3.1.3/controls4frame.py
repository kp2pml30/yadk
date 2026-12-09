"""Audit the packed frame spec and produce well-formed statement mismatches."""
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
spec = (out / 'joined.mm0').read_text()
basis = Path('stage/R0.2b/basis/set.mm0').read_text()
for kind in ('axiom', 'sort', 'term'):
    pattern = rf'^{kind}\b[^;]*;'
    declarations = re.findall(pattern, spec, re.M)
    if declarations != re.findall(pattern, basis, re.M) or kind == 'axiom' and len(declarations) != 23:
        raise ValueError(f'{kind} declarations differ from the pinned basis')


def control(label, name, old, new):
    match, = re.finditer(rf'^(?:theorem|def) {name}\b[^;]*;', spec, re.M)
    text = match.group()
    if text.count(old) != 1:
        raise ValueError(f'{name}: expected one occurrence of {old}')
    (out / f'negative-{label}.mm0').write_text(spec[:match.start()] + text.replace(old, new) + spec[match.end():])


control('store-width', 'p4_put8', '(bytes_one V) u1', '(bytes_one V) u8')
control('write-past-end', 'p4_lastStore', '(x_addr (pAdd (p4_heapOff L D) J))', '(x_addr (ms (pAdd (p4_heapOff L D) J)))')
control('exclude-last-cell', 'p4_heapOff', '(bk_ncells D)', '(ms (bk_ncells D))')
control('frame-byte', 'p4_lastFrame', '= x_at M i', '= x_at M (ms i)')
