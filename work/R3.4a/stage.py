"""Stage one import tree for R3.4a: the R3.1.2 frontend (`fe_*`, `fg_*`, with R2.2-zf.1b) and the R3.2.3 backend
(`bk_*`, `a64_*`, with R2.1.1 amd64 / ELF and the R3.3.1 writer) over one R2.3.2b core and one R1.1.1 word model.

Rules as R3.2.3 stages them: R2.3.2b `lib/` is R0.2b (byte-identical, checked); R2.3.2b, R3.1.2 and R3.2.3
`stage/X` are X; R1.1.1 `yair/word`, `yair/sum` are R2.3.2b `yair/word`, `yair/sumDefs`; R1.1.1/model only imports. R3.1.1 is
not staged: R3.1.2 `fe/` replaces it. Every staged `.mm1` brings its `.mm0` interface, so any producer module can be
imported by an R3.4a interface. The tree mirrors `work/`: R3.4a files import `../R3.1.2/...`, `../R3.2.3/...`.
Usage: stage.py OUT [--pin] (--pin rewrites stage.sha256)."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R3.2.3/bk/main', 'R3.1.2/r312', 'R3.2.3/x/xsLib', 'R3.2.3/x/folds', 'R3.2.3/x/exit')
TASKS = {'R2.3.2b', 'R2.1.1', 'R3.3.1', 'R1.2.1', 'R2.4.1', 'R1.1.1', 'R0.2b', 'R0.2c', 'R3.1.2', 'R3.2.3',
         'R2.2-zf.1b', 'R2.2-zf.1a'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
MODEL = {'.mm0': b'import "laws/laws.mm0";\nimport "powproof/proof.mm0";\nimport "encoding/empty.mm0";\n',
         '.mm1': b'import "laws/laws.mm1";\nimport "powproof/proof.mm1";\nimport "encoding/empty.mm1";\n'}


def canonical(path):
    parts = path.parts
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    if parts[:2] in (('R2.3.2b', 'stage'), ('R3.1.2', 'stage'), ('R3.2.3', 'stage'), ('R3.4a', 'stage')):
        return canonical(Path(*parts[2:]))
    if parts[:2] == ('R1.1.1', 'yair'):
        name = parts[2]
        if name in ('word.mm0', 'word.mm1'):
            return Path('R2.3.2b/yair', name)
        if name in ('sum.mm0', 'sum.mm1'):
            return Path('R2.3.2b/yair', 'sumDefs' + Path(name).suffix)
        raise ValueError(f'unexpected R1.1.1 yair dependency {path}')
    return path


def main():
    out = Path(sys.argv[1]).resolve()
    stack = [Path(root + ext) for root in ROOTS for ext in ('.mm0', '.mm1')]
    files, inputs = {}, {}
    while stack:
        path = stack.pop()
        if path in files:
            continue
        if path.parts[0] not in TASKS:
            raise ValueError(f'Unexpected dependency: {path}')
        data = (WORK / path).read_bytes()
        inputs[path] = sha256(data).hexdigest()
        if path.parent == Path('R1.1.1') and path.stem == 'model':
            data = MODEL[path.suffix]

        def link(match, path=path):
            dest = canonical(Path(os.path.normpath(path.parent / match[1].decode())))
            stack.append(dest)
            return f'import "{os.path.relpath(dest, path.parent)}";'.encode()

        files[path] = IMPORT.sub(link, data)
        if path.suffix == '.mm1' and (WORK / path.with_suffix('.mm0')).exists():
            stack.append(path.with_suffix('.mm0'))
    pinned = ''.join(f'{d}  {p}\n' for p, d in sorted(inputs.items()))
    if '--pin' in sys.argv:
        (HERE / 'stage.sha256').write_text(pinned)
    elif pinned != (HERE / 'stage.sha256').read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage (re-pin with --pin)')
    for path, data in files.items():
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        if path.parts[0] == 'R0.2b':
            run(['cmp', '--', dest, WORK / path], check=True)
    print(f'Staged {len(files)} files ({sum(p.parts[0] == "R0.2b" for p in files)} byte-identical R0.2b)', flush=True)


if __name__ == '__main__':
    main()
