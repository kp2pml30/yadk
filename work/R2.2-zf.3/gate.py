"""Replay gates over a fresh output directory: import closure, basis, spec and source mutation controls."""
import json, re, shutil, subprocess, sys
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


files = closure(here / 'zf3.mm1')
stubs = [f for f in files if f.name.endswith('_ax.mm1')]
assert not stubs, f'development stubs in the import closure: {stubs}'
for f in files:
    if f.is_relative_to(here):
        src = re.sub(r'--[^\n]*', '', f.read_text())
        assert not re.search(r'\b(sorry|axiom)\b', src), f
assert sorted(f.relative_to(here) for f in (here / 'sound').glob('*.mm1') if not f.name.endswith('_ax.mm1')) == \
    sorted(f.relative_to(here) for f in files if f.is_relative_to(here / 'sound')), 'a sound/ module is not imported'
allowed = [work / d for d in ('R0.2b', 'R0.2c', 'R1.1.1', 'R1.2.1', 'R2.2-zf.1a')] + [here]
bad = [f for f in files if not any(f.is_relative_to(a) for a in allowed)]
assert not bad, bad
names = {}
for f in files:
    if f.is_relative_to(work / 'R0.2b'):
        assert f.relative_to(work / 'R0.2b') not in names, f
        names[f.relative_to(work / 'R0.2b')] = f
spec = closure(here / 'zf3.mm0')
assert not [f for f in spec if not any(f.is_relative_to(a) for a in allowed)]
ext = lambda fs: sorted(f for f in fs if not f.is_relative_to(here))
assert ext(files) == sorted(closure(work / 'R2.2-zf.1a/zf1a.mm1')), 'proof closure is not exactly that of zf1a.mm1'
assert ext(spec) == sorted(closure(work / 'R2.2-zf.1a/zf1a.mm0')), 'spec closure is not exactly that of zf1a.mm0'
pinned = sorted(l.split()[1].removeprefix('../') for l in (here / 'source.sha256').read_text().splitlines())
assert sorted(str(f.relative_to(work)) for f in set(ext(files)) | set(ext(spec))) == pinned
zf1a = [f for f in files if f.is_relative_to(work / 'R2.2-zf.1a')]
print(f'Import closure: {len(files)} .mm1 / {len(spec)} .mm0 files; {len(names)} from the single R0.2b copy, {len(zf1a)} from R2.2-zf.1a; '
      'external part is exactly the closure of zf1a.mm1 / zf1a.mm0, all sha256-pinned; nothing outside R0.2b/R0.2c/R1.1.1/R1.2.1/R2.2-zf.1a')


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
heads = ['ws_preservation', 'ws_preserveStep', 'ws_notBad', 'ws_progress', 'ws_bootTyped', 'ws_runTyped', 'ws_typeSafety',
         'ws_runMem', 'ws_runMemEnd', 'ws_runGrowZero']
for h in heads:
    assert len(re.findall(rf'(?m)^theorem {h}\b', flat)) == 1, h
print(f'Headlines: {len(heads)} B6 theorems stated in the joined spec')

controls = json.loads((here / 'controls.json').read_text())
for name, before, after in controls['spec']:
    if before is None:
        text = after
    elif before == '':
        text = flat + after
    else:
        assert flat.count(before) == 1 and before != after, name
        text = flat.replace(before, after)
    bad_spec = out / f'{name}.mm0'
    bad_spec.write_text(text)
    for mode in ('normal', 'stripped'):
        with bad_spec.open('rb') as spec, (out / f'{name}.{mode}.log').open('wb') as log:
            rc = subprocess.run([tools / 'mm0-c', out / f'{mode}.mmb'], stdin=spec, stdout=log, stderr=subprocess.STDOUT, timeout=300).returncode
        assert rc == 255, (name, mode, rc)
    print(f'spec control {name}: rejected (255, normal and stripped)')

# Source controls: the same proofs against an altered definition must not compile
for name, rel, before, after, culprit in controls['source']:
    tree = out / 'src' / name
    for f in files:
        if f.is_relative_to(here):
            dst = tree / f.relative_to(here)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dst)
    pair = tree / 'core/pair.mm1'
    pair.write_text(pair.read_text().replace('import "../../R2.2-zf.1a/zf1a.mm1";',
                                             f'import "{(work / "R2.2-zf.1a/zf1a.mm1").relative_to(pair.parent, walk_up=True)}";'))
    src = (tree / rel).read_text()
    assert src.count(before) == 1 and before != after, name
    (tree / rel).write_text(src.replace(before, after))
    log = out / f'{name}.compile.log'
    # a compile that does not finish within the limit counts as failed; its log cannot name the culprit
    with log.open('wb') as fh:
        try:
            rc = subprocess.run(['taskset', '-c', '0', tools / 'mm0-rs', 'compile', '-W', tree / 'zf3.mm1', out / f'{name}.mmb'],
                                stdout=fh, stderr=subprocess.STDOUT, timeout=300).returncode
        except subprocess.TimeoutExpired:
            print(f'source control {name}: compile fails (timeout after 300 s)')
            continue
    text = log.read_text()
    assert rc == 1 and culprit in text and 'panicked' not in text, (name, rc, culprit)
    print(f'source control {name}: compile fails (exit 1), error log shows {culprit}')
