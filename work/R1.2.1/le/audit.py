"""Check the exact choice-free basis and mutate one physical lookup."""
from pathlib import Path
import re
import sys

build = Path(sys.argv[1])
work = Path(__file__).resolve().parent.parent.parent
flat = (build / 'example.flat.mm0').read_text()
basis = (work / 'R0.2b/basis/set.mm0').read_text()
upstream = (work.parent / 'third-party/mm0/examples/set.mm0').read_text()


def declarations(src, kind):
    src = re.sub(r'--[^\n]*', '', src)
    return [' '.join(d.split()) for d in re.findall(rf'(?ms)^{kind}\s+.*?;', src)]


axioms = declarations(flat, 'axiom')
assert len(axioms) == 23 and axioms == declarations(basis, 'axiom')
assert axioms == [s for s in declarations(upstream, 'axiom') if not s.startswith('axiom ax_ac ')]
for kind in ('term', '(?:strict |pure )?(?:provable )?sort'):
    assert declarations(flat, kind) == declarations(upstream, kind)
assert not re.search(r'\b(?:sorry|ax_ac)\b', flat)
before = 'h = bytes_x12 /\\ bytes_at (bytes_le u2 x) z l /\\ bytes_at (bytes_le u2 x) o h'
after = 'h = bytes_x12 /\\ bytes_at (bytes_le u2 x) z h /\\ bytes_at (bytes_le u2 x) o l'
assert flat.count(before) == 1
(build / 'swapped.mm0').write_text(flat.replace(before, after))
print('Basis: 23 axioms, upstream primitives, no choice')
