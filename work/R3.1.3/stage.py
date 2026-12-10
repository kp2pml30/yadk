"""Stage the R2.3.2b YAIR core read-only, with the 3 catalog files overridden by this task's `yair/` copies.

One copy of each producer file under `stage/`, imports rewritten:
- R2.3.2b `lib/X` is read from R0.2b `X` directly (staged copies byte-identical, checked);
- R2.3.2b `stage/R0.2c/X`, `stage/R1.1.1/X` are R0.2c / R1.1.1 `X` (its staging only rewrote imports);
- R1.1.1 `yair/word` and `yair/sum` are R2.3.2b `yair/word` and `yair/sumDefs`, as R2.3.2b stages them;
- R2.3.2b `yair/irDefs`, `irCat`, `irTsem` are `yair/` here: their producer imports must reappear in the override.
The producer bytes of every reached file, overridden ones included, are pinned in `stage.sha256`.
Usage: stage.py [--pin]."""
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R2.3.2b/yair/verified.mm1', 'R2.3.2b/yair/verified.mm0')
TASKS = {'R0.2b', 'R0.2c', 'R1.1.1', 'R2.3.2b'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
REDIRECT = {
    'R1.1.1/yair/word.mm1': 'R2.3.2b/yair/word.mm1',
    'R1.1.1/yair/word.mm0': 'R2.3.2b/yair/word.mm0',
    'R1.1.1/yair/sum.mm1': 'R2.3.2b/yair/sumDefs.mm1',
    'R1.1.1/yair/sum.mm0': 'R2.3.2b/yair/sumDefs.mm0',
}
OVERRIDE = {f'R2.3.2b/yair/{m}.mm{k}' for m in ('irDefs', 'irCat', 'irTsem') for k in '01'}


def canonical(path):
    p = path.as_posix()
    if p in REDIRECT:
        return Path(REDIRECT[p])
    parts = path.parts
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    if parts[:2] == ('R2.3.2b', 'stage'):
        return Path(*parts[2:])
    if parts[:2] == ('R1.1.1', 'yair') or parts[0] not in TASKS:
        raise ValueError(f'unexpected dependency {path}')
    return path


def dest(path):
    return HERE / 'yair' / path.name if path.as_posix() in OVERRIDE else HERE / 'stage' / path


def stage_file(out, data):
    if out.resolve() != out:
        raise ValueError(f'symlink in staged path: {out}')
    out.parent.mkdir(parents=True, exist_ok=True)
    if not out.exists():
        out.write_bytes(data)
    elif not out.is_file() or out.read_bytes() != data:
        raise ValueError(f'stale staged copy: {out}')


def main(repin=False):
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
            return f'import "{os.path.relpath(dest(target), dest(path).parent)}";'.encode()

        files[path] = (data, IMPORT.sub(link, data))
    pinned = ''.join(f'{sha256(d).hexdigest()}  {p}\n' for p, (d, _) in sorted(files.items()))
    pin = HERE / 'stage.sha256'
    if repin:
        pin.write_text(pinned)
    elif pinned != pin.read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage (re-pin with --pin)')
    for path, (_, data) in files.items():
        out = dest(path)
        if path.as_posix() in OVERRIDE:
            continue
        stage_file(out, data)
        if path.parts[0] == 'R0.2b' and out.read_bytes() != (WORK / path).read_bytes():
            raise ValueError(f'staged {out} differs from its producer')
    for p in sorted(OVERRIDE):
        out, data = dest(Path(p)), files[Path(p)][1]
        mine = set(IMPORT.findall(out.read_bytes()))
        missing = set(IMPORT.findall(data)) - mine
        if missing:
            raise ValueError(f'override {out} drops producer imports {sorted(missing)}')
        for imp in mine:
            if not (out.parent / imp.decode()).is_file():
                raise ValueError(f'override {out} imports missing {imp.decode()}')
    print(f'Staged {len(files) - len(OVERRIDE)} files, {len(OVERRIDE)} overridden by yair/')
    return {dest(p) for p in files if p.as_posix() not in OVERRIDE}


if __name__ == '__main__':
    main('--pin' in sys.argv)
