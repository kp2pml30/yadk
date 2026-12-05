"""Build and check the public aggregate, never using a producer's MMB."""
from fcntl import flock, LOCK_EX
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from statistics import median
from subprocess import run, STDOUT
from tempfile import TemporaryDirectory
from time import perf_counter
import re

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent.parent / 'tools/bin'
OUTPUT = HERE / 'build'
CONTROLS = (
    ('drop-trace', 'src_rawErase', '<-> yRun P c o', '<-> ~ yRun P c o'),
    ('wrap-read', 'src_readableIndex', 'pAdd a i = q', 'pAdd n i = q'),
    ('wrong-first-offset', 'img_twoWorld', 'sys_request s h f f', 'sys_request s h z f'),
    ('swap-calls', 'raw_twoInv', 'fix_twoTrace tr img_head R D img_tail S F', 'fix_twoTrace tr img_tail S F img_head R D'),
    ('erase-error-record', 'hello_eintr', 'sys_eintr bytes_empty', 'sys_eintr img_hello'),
    ('substitute-short-output', 'hello_short', 'bytes_slice img_hello mz img_5', 'img_hello'),
    ('reverse-stdout', 'hello_twoStdout', 'bytes_cat img_head img_5 img_tail', 'bytes_cat img_tail img_5 img_head'),
    ('wrong-bit', 'fix_helloInv', 'yX o z', 'yU o'),
    ('sparse-wrong-address', 'src_sparseRequest', 'sys_request s h a n', 'sys_request s h n n'),
    ('block-swap-trace', 'block_twoInv', 'fix_twoTrace tr img_head R D img_tail S F', 'fix_twoTrace tr img_tail S F img_head R D'),
    ('block-wrong-stdout', 'block_helloStdout', 'D = img_hello', 'D = img_head'),
    ('start-no-heap', 'block_helloStart', 'sys_request s h z n img_hello ->', ''),
    ('mem-wrong-heap', 'block_twoMem', 'm = img_two', 'm = img_hello'),
    ('safe-wrong-entry', 'block_helloSafe', 'A (block_entries pc)', 'A (block_entries h)'),
)


def declarations(text, pattern):
    clean = re.sub(r'--[^\n]*', '', text)
    return [' '.join(decl.split()) for decl in re.findall(rf'(?ms)^\s*({pattern}\s+[^;]+;)', clean)]


def closure(file):
    seen, stack = set(), [file.resolve()]
    while stack:
        f = stack.pop()
        if f in seen:
            continue
        assert f.is_relative_to(HERE) and not f.is_symlink(), f
        seen.add(f)
        text = re.sub(r'--[^\n]*', '', f.read_text())
        assert not re.search(r'\b(?:sorry|ax_ac)\b', text), f
        stack.extend((f.parent / rel).resolve() for rel in re.findall(r'^\s*import\s+"([^"]+)";', text, re.M))
    return seen


def verify(tmp, stem='verified'):
    stats = []
    for ext in ('mm1', 'mm0'):
        files = closure(HERE / (stem + '.' + ext))
        stats.append(f'{len(files)} reachable .{ext} files without holes')
    rs, checker = TOOLS / 'mm0-rs', TOOLS / 'mm0-c'
    joined = tmp / 'joined.mm0'
    run([rs, 'join', stem + '.mm0', joined], check=True)
    flat = joined.read_text()
    basis = (HERE.parent.parent / 'third-party/mm0/examples/set.mm0').read_text()
    for pat in ('axiom', 'term', r'(?:(?:strict|pure|provable)\s+)*sort'):
        assert declarations(flat, pat) == [d for d in declarations(basis, pat) if not d.startswith('axiom ax_ac ')], pat
    assert len(declarations(flat, 'axiom')) == 23
    stats.append(f'Joined: {len(flat.splitlines())} lines; {joined.stat().st_size} bytes; 23 axioms; identical primitive terms/sorts')
    for mode, flags in [('normal', []), ('stripped', ['-s'])]:
        cert = tmp / (mode + '.mmb')
        start = perf_counter()
        run([rs, 'compile', '-W', *flags, stem + '.mm1', cert], check=True)
        elapsed = perf_counter() - start
        samples = []
        for _ in range(5):
            with joined.open('rb') as source:
                start = perf_counter()
                run([checker, cert], stdin=source, check=True)
                samples.append(perf_counter()-start)
        stats.append(f'{mode}: {cert.stat().st_size} bytes, compile {elapsed:.3f} s, stock C median of 5 fresh processes {1000*median(samples):.3f} ms')
    for name, theorem, before, after in CONTROLS:
        decl = re.search(rf'(?ms)^theorem {theorem}\b[^;]+;', flat)
        assert decl and decl[0].count(before) == 1, (name, theorem)
        mutated = flat[:decl.start()] + decl[0].replace(before, after) + flat[decl.end():]
        with (tmp / (name + '.log')).open('wb') as log:
            rc = run([checker, tmp / 'stripped.mmb'], input=mutated.encode(), stdout=log, stderr=STDOUT).returncode
        diagnostic = (tmp / (name + '.log')).read_bytes()
        assert rc == 255 and any(tag in diagnostic for tag in (b'expression mismatch', b'unify failure')), (name, rc)
        stats.append(f'{name}: stock C rejected altered {theorem} (255)')
    stats += [f'{p.name} SHA-256 {sha256(p.read_bytes()).hexdigest()}' for p in (joined, tmp/'normal.mmb', tmp/'stripped.mmb')]
    report = '\n'.join(stats) + '\n'
    print(report, end='')
    (tmp/'metrics.txt').write_text(report)


if __name__ == '__main__':
    OUTPUT.mkdir(exist_ok=True)
    with (OUTPUT/'.replay-lock').open('a') as lock:
        flock(lock, LOCK_EX)
        with TemporaryDirectory(dir=OUTPUT, prefix='fresh.') as dirname:
            tmp = Path(dirname)
            verify(tmp)
            for file in sorted(tmp.iterdir()):
                copyfile(file, OUTPUT / file.name)
    print('OK')
