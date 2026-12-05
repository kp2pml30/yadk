"""Replay gates over a fresh output directory: import closure, basis, negative controls."""
import json, re, subprocess, sys
from pathlib import Path

out = Path(sys.argv[1])
here = Path(__file__).resolve().parent
work = here.parent


def closure(top):
    seen, todo = [], [top.resolve()]
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.append(f)
        for imp in re.findall(r'^import "([^"]*)";', f.read_text(), re.M):
            todo.append((f.parent / imp).resolve())
    return seen


files = closure(here / 'zf1a.mm1')
allowed = [work / d for d in ('R0.2b', 'R0.2c', 'R1.1.1', 'R1.2.1')] + [here]
bad = [f for f in files if not any(f.is_relative_to(a) for a in allowed)]
assert not bad, bad
names = {}
for f in files:
    if f.is_relative_to(work / 'R0.2b'):
        assert f.relative_to(work / 'R0.2b') not in names, f
        names[f.relative_to(work / 'R0.2b')] = f
print(f'Import closure: {len(files)} files, {len(names)} from the single R0.2b copy, none outside R0.2b/R0.2c/R1.1.1/R1.2.1/R2.2-zf.1a')


def decls(text, kw):
    clean = re.sub(r'--[^\n]*', '', text)
    return [' '.join(d.split()) for d in re.findall(rf'(?ms)^{kw}\s+.*?;', clean)]


flat = (out / 'joined.mm0').read_text()
base = (work.parent / 'third-party/mm0/examples/set.mm0').read_text()
for kw in ('axiom', 'term', r'(?:strict |pure )?(?:provable )?sort'):
    assert decls(flat, kw) == [d for d in decls(base, kw) if not d.startswith('axiom ax_ac ')], kw
assert len(decls(flat, 'axiom')) == 23
assert not re.search(r'\b(ax_ac|sorry)\b', flat)
print('Basis: 23 axioms, primitive sorts/terms/axioms equal upstream set.mm0 minus ax_ac, no sorry')

checker = work.parent / 'tools/bin/mm0-c'
for name, before, after in json.loads((here / 'controls.json').read_text()):
    assert flat.count(before) == 1 and before != after, name
    bad_spec = out / f'{name}.mm0'
    bad_spec.write_text(flat.replace(before, after))
    for mode in ('normal', 'stripped'):
        with bad_spec.open('rb') as spec, (out / f'{name}.{mode}.log').open('wb') as log:
            rc = subprocess.run([checker, out / f'{mode}.mmb'], stdin=spec, stdout=log, stderr=subprocess.STDOUT).returncode
        assert rc == 255, (name, mode, rc)
    print(f'control {name}: rejected (255, normal and stripped)')
