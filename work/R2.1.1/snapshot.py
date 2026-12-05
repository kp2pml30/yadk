"""Freeze both transitive import graphs in one scratch tree, preserving relative imports."""
from hashlib import sha256
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
work = here.parent
out = Path(sys.argv[1]).resolve()
seen = set()


def stage(path):
    path = path.resolve()
    rel = path.relative_to(work)
    if path in seen:
        return
    seen.add(path)
    data = path.read_bytes()
    target = out / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    text = re.sub(r'--[^\n]*', '', data.decode())
    if re.search(r'\bsorry\b', text):
        raise ValueError(f'unfinished proof: {rel}')
    for src in re.findall(r'^\s*import\s+"([^"]+)"\s*;', text, re.M):
        stage(path.parent / src)


for suffix in ('mm0', 'mm1'):
    stage(here / f'slice.{suffix}')
    basis = {p.relative_to(work) for p in seen if p.name == f'set.{suffix}'}
    assert basis == {Path('R0.2b/basis') / f'set.{suffix}'}, basis
with (out / 'manifest.sha256').open('w') as f:
    for path in sorted(seen):
        relative = path.relative_to(work)
        print(sha256((out / relative).read_bytes()).hexdigest(), relative, file=f)
print(f'{len(seen)} source files staged; single R0.2b foundation')
