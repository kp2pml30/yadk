"""Replay gates over a fresh output directory: import closure, basis, and altered statements rejected by mm0-c."""
import json, re, subprocess, sys
from pathlib import Path

out = Path(sys.argv[1])
here = Path(__file__).resolve().parent
work = here.parent
tools = work.parent / 'tools/bin'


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


for top in ('r311.mm1', 'r311.mm0'):
    files = closure(here / top)
    own = [f for f in files if not f.is_relative_to(here / 'stage')]
    assert all(f.parent in (here, here / 'fe') for f in own), own
    assert not [f for f in files if 'Stub' in f.name], 'a stub is in the import closure'
    r02b = [f for f in files if f.is_relative_to(here / 'stage/R0.2b')]
    for f in r02b:
        assert f.read_bytes() == (work / 'R0.2b' / f.relative_to(here / 'stage/R0.2b')).read_bytes(), f
    tasks = sorted({f.relative_to(here / 'stage').parts[0] for f in files if f.is_relative_to(here / 'stage')})
    print(f'Import closure of {top}: {len(files)} files, {len(own)} own, {len(r02b)} from the single R0.2b copy '
          f'(byte-identical), producers {", ".join(tasks)}; no stub')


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

controls = json.loads((here / 'controls.json').read_text())
for name, before, after in controls:
    if before is None:
        text = after
    elif before == '':
        text = flat + after
    else:
        assert flat.count(before) == 1 and before != after, name
        text = flat.replace(before, after)
    bad = out / f'{name}.mm0'
    bad.write_text(text)
    for mode in ('normal', 'stripped'):
        with bad.open('rb') as spec, (out / f'{name}.{mode}.log').open('wb') as log:
            rc = subprocess.run([tools / 'mm0-c', out / f'{mode}.mmb'], stdin=spec, stdout=log, stderr=subprocess.STDOUT).returncode
        assert rc == 255, (name, mode, rc)
    print(f'control {name}: rejected (255, normal and stripped)')
