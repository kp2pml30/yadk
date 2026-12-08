"""Replay gates over a fresh output directory: import closure, basis, and altered statements rejected by mm0-c.

gate.py --closure ROOT prints the own .mm1 files of the import closure of ROOT, one per line."""
import json, re, subprocess, sys
from pathlib import Path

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


if sys.argv[1] == '--iface':
    # R2.3's mkmm0.py, plus temporary `axiom` statements so that mm0-c sees them until they are proved
    src = Path(sys.argv[2]).read_text()
    gap = r'(?: *(?:--[^\n]*)?\n)*'
    import_after = re.compile(gap + r' *import\b')
    # Skip strings and formulas: --| can be literal text there
    for m in re.finditer(r'"(?:\\.|[^"\\])*"|\$[^$]*\$|--[^\n]*', src):
        if m[0].startswith('--|') and import_after.match(src, m.end()):
            line = src.count('\n', 0, m.start()) + 1
            sys.exit(f'{sys.argv[2]}:{line}: mm0-rs ignores this import; use -- instead of --|')
    out = []
    for m in re.finditer(rf'(?ms)^(import "[^"]*\.mm1";|(?: *--\|[^\n]*\n)+(?={gap}(?:def |pub theorem |axiom ))|'
                         r'def .*?\$;|axiom .*?\$;|pub theorem .*?\$ =|delimiter[^\n]*)', src):
        t = m.group(0)
        if t.startswith('import'): t = t.replace('.mm1"', '.mm0"')
        elif t.startswith('pub theorem'): t = t[4:-2].rstrip() + ';'
        out.append(t.rstrip('\n'))
    Path(sys.argv[3]).write_text('\n'.join(out) + '\n')
    sys.exit(0)

if sys.argv[1] == '--closure':
    for f in sorted(closure(here / sys.argv[2])):
        if not f.is_relative_to(here / 'stage'):
            print(f.relative_to(here))
    sys.exit(0)

out = Path(sys.argv[1])
for top in ('r312.mm1', 'r312.mm0'):
    files = closure(here / top)
    own = [f for f in files if not f.is_relative_to(here / 'stage')]
    assert all(f.parent in (here, here / 'fe', here / 'fg') for f in own), own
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
for kw in (r'(?:strict |pure )?(?:provable )?sort', 'term'):
    assert decls(flat, kw) == decls(base, kw), kw
basis = [d for d in decls(base, 'axiom') if not d.startswith('axiom ax_ac ')]
axioms = decls(flat, 'axiom')
extra = [a for a in axioms if a not in basis]
assert [a for a in axioms if a in basis] == basis
assert not re.search(r'\b(ax_ac|sorry)\b', flat)
if extra:
    print(f'Basis: {len(basis)} axioms of upstream set.mm0 minus ax_ac, plus {len(extra)} TEMPORARY axioms:')
    for a in extra:
        print('  ' + a.split(':')[0])
else:
    print('Basis: 23 axioms, primitive sorts/terms/axioms equal upstream set.mm0 minus ax_ac, no sorry')
    assert len(axioms) == 23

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
sys.exit(1 if extra else 0)
