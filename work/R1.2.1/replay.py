"""Replay a milestone spec in a fresh directory, with both kernels reading the same public text."""
from pathlib import Path
from statistics import median
from subprocess import run, STDOUT
from tempfile import TemporaryDirectory
from shutil import copyfile
from fcntl import flock, LOCK_EX
from time import perf_counter
import json
import os
import re
import sys


def declarations(text, pattern):
    clean = re.sub(r'--[^\n]*', '', text)
    return [' '.join(d.split()) for d in re.findall(rf'(?ms)^{pattern}\s+.*?;', clean)]


def replay(out):
    if not __debug__:
        raise RuntimeError('Replay requires Python assertions enabled')
    os.environ['RUST_MIN_STACK'] = '67108864'
    stem = sys.argv[1]
    print(f'Fresh output: {out}', flush=True)
    tools = Path('../../tools/bin')
    rs, checker = tools / 'mm0-rs', tools / 'mm0-c'
    ref = Path('../R0.2b')
    copy = Path('../R2.3/lib')
    # R2.3 is committed as .scm since its switch: its lib/ at its switch commit
    switch = Path('../R2.3/switch.sha').read_text().strip()
    listed = run(['git', 'ls-tree', '-r', '--name-only', switch, '--', copy], check=True, capture_output=True, text=True).stdout
    matches = sorted(Path(p) for p in listed.splitlines() if p.endswith(('.mm0', '.mm1')))
    assert matches
    for p in matches:
        old = run(['git', 'show', f'{switch}:./{p}'], check=True, capture_output=True).stdout
        assert old == (ref / p.relative_to(copy)).read_bytes(), p
    print(f'Matched {len(matches)} common library files', flush=True)
    for mode, opts in [('normal', []), ('stripped', ['-s'])]:
        start = perf_counter()
        cert = out / f'{mode}.mmb'
        run([rs, 'compile', '-W', *opts, f'{stem}.mm1', cert], check=True)
        print(f'{mode}: {cert.stat().st_size} bytes, compile {perf_counter()-start:.3f} s', flush=True)
    joined = out / 'joined.mm0'
    run([rs, 'join', f'{stem}.mm0', joined], check=True)
    flat = joined.read_text()
    assert run(['grep', '-c', '^axiom', joined], check=True, capture_output=True, text=True).stdout.strip() == '23'
    base = Path('../../third-party/mm0/examples/set.mm0').read_text()
    for kw in ('axiom', 'term', r'(?:strict |pure )?(?:provable )?sort'):
        assert declarations(flat, kw) == [d for d in declarations(base, kw) if not d.startswith('axiom ax_ac ')]
    assert not re.search(r'\b(ax_ac|sorry)\b', flat)
    for mode in ('normal', 'stripped'):
        times = []
        for _ in range(5):
            with joined.open('rb') as spec:
                start = perf_counter()
                run([checker, out / f'{mode}.mmb'], stdin=spec, check=True)
                times.append(perf_counter()-start)
        print(f'{mode}: stock C median {median(times)*1000:.3f} ms (5 processes)', flush=True)
    for name, before, after in json.loads(Path('controls.json').read_text()):
        assert flat.count(before) == 1 and before != after, name
        bad = out / f'{name}.mm0'
        bad.write_text(flat.replace(before, after))
        with bad.open('rb') as spec, (out / f'{name}.log').open('wb') as log:
            rc = run([checker, out/'stripped.mmb'], stdin=spec, stdout=log, stderr=STDOUT).returncode
        assert rc == 255, (name, rc)
        print(f'{name}: rejected ({rc})')
    print(f'Joined {len(flat.splitlines())} lines / {joined.stat().st_size} bytes; 23 axioms')


if __name__ == '__main__':
    root = Path('build').resolve()
    assert root == Path.cwd() / 'build'
    root.mkdir(exist_ok=True)
    with (root / '.replay-lock').open('a') as lock, TemporaryDirectory(prefix='proof.', dir=root) as tmp:
        flock(lock, LOCK_EX)
        out = Path(tmp)
        assert out.resolve().parent == root
        replay(out)
        for artifact in out.iterdir():
            assert (root / artifact.name).resolve().parent == root
            copyfile(artifact, root / artifact.name)
    print('OK')
