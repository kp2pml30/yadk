"""Stage one import tree for R3.1.1: the R2.2-zf.1b WASM semantics and the R2.3.2b YAIR core, read-only.

One copy of each producer file, imports rewritten to the canonical paths under OUT:
- R2.3.2b `lib/X` is R0.2b `X` (byte-identical, checked);
- R2.3.2b `stage/R0.2c/X`, `stage/R1.1.1/X` are R0.2c / R1.1.1 `X` (its staging only rewrote imports);
- R1.1.1 `yair/word` and `yair/sum` are R2.3.2b `yair/word` (same .mm1 bytes, checked) and `yair/sumDefs`, as R2.3.2b
  stages them; no other R1.1.1 YAIR file may be reached.
Usage: stage.py OUT [--pin] (--pin rewrites stage.sha256)."""
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R2.2-zf.1b/zf1b.mm1', 'R2.2-zf.1b/zf1b.mm0', 'R2.3.2b/yair/verified.mm1', 'R2.3.2b/yair/verified.mm0')
TASKS = {'R0.2b', 'R0.2c', 'R1.1.1', 'R1.2.1', 'R2.2-zf.1a', 'R2.2-zf.1b', 'R2.3.2b'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
REDIRECT = {
    'R1.1.1/yair/word.mm1': 'R2.3.2b/yair/word.mm1',
    'R1.1.1/yair/word.mm0': 'R2.3.2b/yair/word.mm0',
    'R1.1.1/yair/sum.mm1': 'R2.3.2b/yair/sumDefs.mm1',
    'R1.1.1/yair/sum.mm0': 'R2.3.2b/yair/sumDefs.mm0',
}


def canonical(path):
    p = path.as_posix()
    if p in REDIRECT:
        return Path(REDIRECT[p])
    parts = path.parts
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    if parts[:2] == ('R2.3.2b', 'stage'):
        return Path(*parts[2:])
    if parts[:2] == ('R1.1.1', 'yair'):
        raise ValueError(f'unexpected R1.1.1 YAIR dependency {path}')
    if parts[0] not in TASKS:
        raise ValueError(f'unexpected dependency {path}')
    return path


def main():
    out = Path(sys.argv[1]).resolve()
    if (WORK / 'R1.1.1/yair/word.mm1').read_bytes() != (WORK / 'R2.3.2b/yair/word.mm1').read_bytes():
        raise ValueError('R1.1.1 and R2.3.2b YAIR word interfaces differ')
    files, stack = {}, [Path(r) for r in ROOTS]
    while stack:
        path = canonical(stack.pop())
        if path in files:
            continue
        data = (WORK / path).read_bytes()

        def link(match, path=path):
            target = canonical(Path(os.path.normpath(path.parent / match[1].decode())))
            stack.append(target)
            return f'import "{os.path.relpath(target, path.parent)}";'.encode()

        files[path] = (data, IMPORT.sub(link, data))
    # Staged R2.3.2b copies must be the originals up to import lines
    for sub in ('lib', 'stage/R0.2c', 'stage/R1.1.1'):
        for f in (WORK / 'R2.3.2b' / sub).rglob('*.mm[01]'):
            rel = f.relative_to(WORK / 'R2.3.2b' / sub)
            orig = Path('R0.2b' if sub == 'lib' else sub.split('/')[1]) / rel
            strip = lambda b: IMPORT.sub(b'', b)
            if strip(f.read_bytes()) != strip((WORK / orig).read_bytes()):
                raise ValueError(f'R2.3.2b copy {f} differs from {orig} beyond imports')
            if sub == 'lib' and f.read_bytes() != (WORK / orig).read_bytes():
                raise ValueError(f'R2.3.2b lib copy {f} differs from {orig}')
    pinned = ''.join(f'{sha256(d).hexdigest()}  {p}\n' for p, (d, _) in sorted(files.items()))
    pin = HERE / 'stage.sha256'
    if '--pin' in sys.argv:
        pin.write_text(pinned)
    elif pinned != pin.read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage (re-pin with --pin)')
    for path, (_, data) in files.items():
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or dest.read_bytes() != data:
            dest.write_bytes(data)
        if path.parts[0] == 'R0.2b' and dest.read_bytes() != (WORK / path).read_bytes():
            raise ValueError(f'staged {dest} differs from its producer')
    r02b = sum(p.parts[0] == 'R0.2b' for p in files)
    print(f'Staged {len(files)} files ({r02b} R0.2b, each byte-identical to its producer)')


if __name__ == '__main__':
    main()
