"""Count public declarations using the prior R1.3 MM0 lexer; run at repository root."""
from collections import Counter
from pathlib import Path
import sys

work = Path('.local/work')
sys.path.insert(0, str(work / 'R1.3-proto'))
from manifest import statements, canonical_spec

examples = Path('.local/third-party/mm0/examples')
base = (examples / 'peano.mm0').read_bytes()
rows = statements(base)
print('Peano', len(rows), Counter(r[0] for r in rows))
for name in ['peano_hex', 'x86']:
    from manifest import split_imports
    deps, body = split_imports((examples / (name + '.mm0')).read_bytes())
    rs = statements(body)
    print(name, deps, len(rs), Counter(r[0] for r in rs), 'opaque defs', sum(r[0] == 'def' and '=' not in r for r in rs))

for path in ['R0.3/fast/fast.mm0', 'R0.2c/assets/sample.mm0', 'R0.5-pa/out/release/joined.mm0', 'R1.2-design/example/expected.mm0', 'R1.2-framing2/integrated/joined.mm0', 'R2.2-slice/out/release/joined.mm0']:
    data = (work / path).read_bytes()
    rs = statements(data)
    assert rs[:len(rows)] == rows
    suffix = rs[len(rows):]
    print(path, Counter(r[0] for r in suffix), 'opaque:', [r[1] for r in suffix if r[0] == 'def' and '=' not in r])
    try:
        canonical_spec(base, data)
    except ValueError as exc:
        print('  R1.3 extension policy rejects:', exc)
    else:
        print('  R1.3 extension policy accepts')
