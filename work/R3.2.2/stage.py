"""Stage one import tree for R3.2.2: the R2.3.2b core (ir_*), R1.1.1 word_V, R2.1.1 amd64 / ELF, R3.3.1 writer.

Rule: R2.3.2b's lib is R0.2b and its stage/ copies are the R1.1.1 / R0.2c producers; R1.1.1's yair copy is R2.3.2b's
(word.mm1 as is, sum.mm1 is R2.3.2b's sumDefs.mm1, as R2.3.2b stages it). R1.1.1/model only imports here: its three
theorems are about R1.1.1's own yair sum and R2.3.2b's verified.mm1 already proves word_lawLtZero. One R1.1.1, one
yair, one R0.2b. Usage: stage.py OUT [--pin] (--pin rewrites stage.sha256)."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R2.3.2b/yair/irTyping', 'R2.3.2b/yair/sumValid','R1.1.1/laws/laws', 'R2.1.1/slice', 'R3.3.1/writer/writer')
TASKS = {'R2.3.2b', 'R2.1.1', 'R3.3.1', 'R1.2.1', 'R2.4.1', 'R1.1.1', 'R0.2b', 'R0.2c'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
MODEL = {'.mm0': b'import "laws/laws.mm0";\nimport "powproof/proof.mm0";\nimport "encoding/empty.mm0";\n',
         '.mm1': b'import "laws/laws.mm1";\nimport "powproof/proof.mm1";\nimport "encoding/empty.mm1";\n'}


def canonical(path):
    parts = path.parts
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    if parts[:2] == ('R2.3.2b', 'stage'):
        return Path(*parts[2:])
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

        def link(match):
            dest = canonical(Path(os.path.normpath(path.parent / match[1].decode())))
            stack.append(dest)
            return f'import "{os.path.relpath(dest, path.parent)}";'.encode()

        files[path] = IMPORT.sub(link, data)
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
