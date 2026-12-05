from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
import os
import re


HERE = Path(__file__).resolve().parent
WORK = HERE.parent
OUT = HERE / 'stage'
ROOTS = ('R1.1.1/model', 'R2.3.2/yair/verified', 'R2.4.1/examples/examples', 'R1.2.1/bytes')
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')


def normalized(path):
    return Path(os.path.normpath(path))


def canonical(path):
    task, folder, *rest = path.parts
    if (task, folder) == ('R2.3.2', 'lib'):
        return Path('R0.2b', *rest)
    if (task, folder) == ('R1.1.1', 'yair'):
        return Path('R2.3.2/yair', *rest)
    return path


def closure():
    files, inputs = {}, {}
    stack = [Path(root + ext) for root in ROOTS for ext in ('.mm0', '.mm1')]
    while stack:
        path = stack.pop()
        if path in files:
            continue
        if path.parts[0] not in {'R2.3.2', 'R1.2.1', 'R2.4.1', 'R1.1.1', 'R0.2b', 'R0.2c'}:
            raise ValueError(f'Unexpected dependency: {path}')
        data = (WORK / path).read_bytes()
        inputs[path] = sha256(data).hexdigest()

        def link(match):
            orig = normalized(path.parent / match[1].decode())
            dest = canonical(orig)
            stack.append(dest)
            rel = os.path.relpath(dest, path.parent)
            return f'import "{rel}";'.encode()

        data = IMPORT.sub(link, data)
        if path.parent == Path('R1.1.1') and path.stem == 'model':
            # The stateful sum takes a heap handle and a singleton return domain.
            for old, new in ((b'(asum aret: set)', b'(heap asum aret: set)'),
                             (b'sumPc word_V asum', b'sumPc word_V heap asum'),
                             (b'sumC word_V asum', b'sumC word_V heap asum'),
                             (b'(sumD asum aret) asum', b'(sumD asum aret) (yAt1 aret) heap asum')):
                if old not in data:
                    raise ValueError(f'Missing model adapter site {old!r} in {path}')
                data = data.replace(old, new)
        files[path] = data
    return files, inputs


def manifest(inputs):
    return ''.join(f'{inputs[path]}  {path}\n' for path in sorted(inputs))


def stage():
    files, inputs = closure()
    if manifest(inputs) != (HERE / 'stage.sha256').read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage')
    for entry in OUT.rglob('*'):
        if entry.is_symlink() or (entry.is_file() and entry.relative_to(OUT) not in files):
            raise ValueError(f'Unpinned entry in stage: {entry}')
    for path, data in files.items():
        dest = OUT / path
        if dest.resolve() != dest:
            raise ValueError(f'Unsafe stage destination {dest}')
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or dest.read_bytes() != data:
            dest.write_bytes(data)
        if path.parts[0] == 'R0.2b':
            run(['cmp', '--', dest, WORK / path], check=True)
    print(f'Staged {len(files)} pinned inputs, including {sum(p.parts[0] == "R0.2b" for p in files)} byte-identical R0.2b files', flush=True)


def verify():
    hashes = {}
    if OUT.is_symlink():
        raise ValueError(f'Snapshot must not be a symlink: {OUT}')
    for entry in OUT.rglob('*'):
        if entry.is_symlink() or not (entry.is_dir() or entry.is_file()):
            raise ValueError(f'Snapshot contains a nonregular entry: {entry}')
        if entry.is_file():
            hashes[entry.relative_to(OUT)] = sha256(entry.read_bytes()).hexdigest()
    if manifest(hashes) != (HERE / 'snapshot.sha256').read_text():
        raise ValueError('Snapshot file set or SHA-256 differs from snapshot.sha256')
    for path in hashes:
        if path.parts[0] == 'R0.2b' or path in (Path('R2.4.1/sys/write.mm0'), Path('R2.4.1/sys/event.mm0')):
            run(['cmp', '--', OUT / path, WORK / path], check=True)
    print(f'Verified snapshot of {len(hashes)} files against snapshot.sha256, common library and frozen sys interfaces', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--verify', action='store_true', help='check staged bytes without reading mutable producers')
    if parser.parse_args().verify:
        verify()
    else:
        stage()
