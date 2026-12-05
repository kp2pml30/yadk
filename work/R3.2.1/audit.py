"""Gate the joined spec against the choice-free basis and write the statement controls (controls.json)."""
from pathlib import Path
import json
import re
import sys

build = Path(sys.argv[1])
spec = (build / 'joined.mm0').read_text()
if not __debug__:
    raise SystemExit('audit requires Python assertions')


def declarations(text):
    # MM0 comments and math strings are not declaration boundaries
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
assert primitives(spec) == reference
assert not any(re.search(r'\b(?:sorry|ax_ac)\b', s) for s in declarations(spec))
assert primitives('term t: set;  axiom extra: $ T. $;') == ['term t: set', 'axiom extra: $ T. $']
print('23 foundation axioms and all primitive sorts/terms matched; no choice')

negative = build / 'negative'
negative.mkdir()
controls = json.loads(Path('controls.json').read_text())
for name, theorem, old, new in controls:
    m = re.search(rf'(?ms)^theorem {theorem}\b.*?;', spec)
    assert m and m[0].count(old) == 1 and old != new, name
    (negative / f'{name}.mm0').write_text(spec[:m.start()] + m[0].replace(old, new) + spec[m.end():])
print(f'{len(controls)} controls written')
