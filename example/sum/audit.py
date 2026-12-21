"""Audit the public endpoints and construct one well-formed, false control."""
from pathlib import Path
import re
import sys


def text(path):
    return re.sub(r'--[^\n]*', '', path.read_text())


def declarations(src, keyword):
    return re.findall(rf'(?ms)^{keyword}\s+.*?;', src)


def canonical(s):
    return ' '.join(s.split())


build = Path(sys.argv[1])
flat = text(build / 'model.flat.mm0')
basis = text(Path('../../logic/zf/set.mm0'))
upstream = text(Path('../../third-party/mm0/examples/set.mm0'))
axioms = lambda s: list(map(canonical, declarations(s, 'axiom')))
assert axioms(flat) == axioms(basis) == [a for a in axioms(upstream) if not a.startswith('axiom ax_ac ')]
for primitive in (r'(?:strict |pure )?(?:provable )?sort', 'term'):
    assert list(map(canonical, declarations(flat, primitive))) == list(map(canonical, declarations(upstream, primitive)))
assert not re.search(r'\b(?:sorry|ax_ac)\b', flat)
theorems = {s.split()[1].rstrip(':'): canonical(s) for s in declarations(flat, 'theorem')}
assert theorems['word_sumLaws'] == 'theorem word_sumLaws: $ sumLaws word_V $;'
assert theorems['word_sumSafe'] == canonical('''theorem word_sumSafe (asum aret: set) (hne: $ ~ asum =s aret $):
    $ ySafe (sumPc word_V asum aret) (sumD asum aret) (sumC word_V asum aret) $;''')
assert theorems['word_lawLtZero'] == 'theorem word_lawLtZero: $ wLawLtZero word_V c64 $;'
assert theorems['word_sumNonvac'] == canonical('''theorem word_sumNonvac {c: set} (asum aret: set) (hne: $ ~ asum =s aret $):
    $ E. c c ec. sumCA word_V (sumPc word_V asum aret) (sumD asum aret) asum $;''')
old = 'wNum V c1 c1 x /\\ wNum V c1 cz x'
new = 'wNum V c1 c1 x /\\ wNum V c1 c1 x'
original = (build / 'model.flat.mm0').read_text()
assert flat.count(old) == original.count(old) == 1
(build / 'false-bool.mm0').write_text(original.replace(old, new))
