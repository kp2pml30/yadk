"""Compare trusted declarations and produce syntactically valid, stronger endpoints."""
from pathlib import Path
import re
import sys

build = Path(sys.argv[1])
original = (build / 'slice.flat.mm0').read_text()
if not __debug__:
    raise SystemExit('audit requires Python assertions')


def declarations(text):
    # MM0 comments and math strings are not declaration boundaries.
    result, parts = [], []
    for m in re.finditer(r'--[^\n]*|\$[^$]*\$|[^;$-]+|.', text, re.S):
        token = m[0]
        if token.startswith('--'):
            parts.append(' ')
        elif token == ';':
            result.append(' '.join(''.join(parts).split()))
            parts.clear()
        elif token == '$':
            raise ValueError('unterminated MM0 math string')
        else:
            parts.append(token)
    if ''.join(parts).strip():
        raise ValueError('unterminated MM0 declaration')
    return result


def primitives(text):
    trusted = []
    for stmt in declarations(text):
        kind = stmt.split(' ', 1)[0]
        if kind in {'axiom', 'term', 'sort', 'strict', 'pure', 'provable', 'free'}:
            trusted.append(stmt)
        elif kind not in {'def', 'theorem', 'delimiter', 'notation', 'infixl', 'infixr', 'prefix', 'coercion'}:
            raise ValueError(f'unsupported declaration: {stmt[:60]}')
    return trusted


reference = [s for s in primitives(Path('../../third-party/mm0/examples/set.mm0').read_text())
             if not s.startswith('axiom ax_ac ')]
assert sum(s.startswith('axiom ') for s in reference) == 23
assert primitives((build / 'work/R0.2b/basis/set.mm0').read_text()) == reference
assert primitives(original) == reference
assert not any(re.search(r'\b(?:sorry|ax_ac)\b', stmt) for stmt in declarations(original))
assert primitives('term t: set;  axiom extra: $ T. $;') == ['term t: set', 'axiom extra: $ T. $']
print('23 foundation axioms and all primitive sorts/terms matched; no choice')

controls = {
    'fixture-opcode': ('x_fixtureTail1', '= Tb1 u2', '= u4'),
    'decoder-next-rip': ('x_decodeSys', '(pAdd P u2)', 'P'),
    'wrong-machine': ('x_elfWrongMachine', '~ x_elfMachine M = x_elf3e', 'x_elfMachine M = x_elf3e'),
    'wrong-extent': ('x_elfWrongExtent', '~ x_elfFilesz M = x_len M', 'x_elfFilesz M = x_len M'),
    'loaded-entry': ('x_startEntry', '-> P = x_entry', '-> P = mz'),
    'syscall-fd': ('x_writeArgs', '/\\ x_reg R x_rdi = u1', '/\\ x_reg R x_rdi = mz'),
    'terminal': ('x_faultNotExit', '-> ~ x_exitStep', '-> x_exitStep'),
    'event-request': ('x_labelFields', 'B = C', 'D = C'),
    'loaded-slice-offset': ('x_loadedSlice', '(bytes_slice M A C)', '(bytes_slice M mz C)'),
}
negative = build / 'negative'
negative.mkdir()
for name, (thm, old, new) in controls.items():
    m = re.search(rf'(?ms)^theorem {thm}\b.*?;', original)
    assert m and m[0].count(old) == 1, thm
    (negative / f'{name}.mm0').write_text(original[:m.start()] + m[0].replace(old, new) + original[m.end():])
