"""Audit the P3 basis and memory-enabled headlines, and generate certificate mismatches."""
from pathlib import Path
import re

spec = Path('build/p3.flat.mm0').read_text()
basis = Path('stage/R0.2b/basis/set.mm0').read_text()
for kind in ('axiom', 'sort', 'term'):
    pattern = re.compile(rf'^{kind}\b[^;]*;', re.M)
    declarations = pattern.findall(spec)
    if declarations != pattern.findall(basis) or kind == 'axiom' and len(declarations) != 23:
        raise ValueError(f'{kind} declarations differ from the pinned basis')


def statement(name, kind='theorem'):
    match, = re.finditer(rf'^{kind} {name}\b[^;]*;', spec, re.M)
    return match


# Removing the obsolete premise is a no-op. Both unaltered certificates must pass.
if re.search(r'\bfe_noMem\b', spec):
    raise ValueError('obsolete fe_noMem in P3 spec')
for name in ('fe_simGen', 'fe_simGen2', 'fe_termGen'):
    text = statement(name).group()
    if 'fe_mentry M Args' not in text or 'ws_valid M ->' not in text:
        raise ValueError(f'{name}: missing memory entry or validity')

out = Path('build/controls3')
out.mkdir(exist_ok=True)


def mutate(label, name, *pairs, kind='theorem'):
    match = statement(name, kind)
    text = match.group()
    for old, new in pairs:
        if text.count(old) != 1:
            raise ValueError(f'{name}: expected one occurrence of {old!r}')
        text = text.replace(old, new)
    (out / f'{label}.flat.mm0').write_text(spec[:match.start()] + text + spec[match.end():])


mutate('hit-at-limit', 'fe_rLoadHit', ('ws_w64 Z -> paLT E Z ->', 'ws_w64 Z -> paLT E (ms Z) ->'))
mutate('miss-before-limit', 'fe_rLoadMiss', ('~ paLT E Z', '~ paLT (ms E) Z'))
mutate('table-write-changes-byte', 'fe_upHb', ('fe_hb d Q B', 'fe_hb d Q (ms B)'))
mutate('helper-drops-heap-frame', 'fg_same', (' /\\ fem_msame w e', ''), kind='def')
shape = 'fe_heap (fe_hz M) w'
for label, name, byte in [('hr', 'fg_hr', '(ws_at Mem i)'), ('hinit', 'fe_hinit', '(fe_hval M i)')]:
    relation = rf'$ {shape} /\ A. i (word_below (fe_hz M) i -> fe_hb w i {byte}) $'
    mutate(f'{label}-shape-only', name, (relation, f'$ {shape} $'), kind='def')
mutate('hr-zero', 'fg_hr', ('(ws_at Mem i)', 'mz'), kind='def')
mutate('store-operands', 'fe_rStoreHit', ('fe_cl w fe_hOS SP1 Vw', 'fe_cl w fe_hOS SP2 Vw'),
       ('fe_cl w fe_hOS SP2 Xw', 'fe_cl w fe_hOS SP1 Xw'))
mutate('helper-exits-zero', 'fgxm_exit', ('bit = u1', 'bit = mz'))
mutate('callee-write-exits-zero', 'fg2_exit', ('bit = u1', 'bit = mz'))
mutate('wrong-exit-bit', 'fe_termGen', ('bit = u1 /\\ fe_wTrap', 'bit = mz /\\ fe_wTrap'))
