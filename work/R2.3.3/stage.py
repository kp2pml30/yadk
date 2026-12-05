"""Stage the R1.1.1 word-law proof read-only, linked to this task's YAIR word interface and one R0.2b copy."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R1.1.1/laws/laws.mm1', 'R1.1.1/laws/laws.mm0')
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
# The R1.1.1 copy of the YAIR word interface is this task's (byte-identical) one; its sum module
# is this task's `sumDefs`, which holds `sumLaws` with the same text and the same lisp helpers
REDIRECT = {
    Path('R1.1.1/yair/word.mm1'): HERE / 'yair/word.mm1',
    Path('R1.1.1/yair/word.mm0'): HERE / 'yair/word.mm0',
    Path('R1.1.1/yair/sum.mm1'): HERE / 'yair/sumDefs.mm1',
    Path('R1.1.1/yair/sum.mm0'): HERE / 'yair/sumDefs.mm0',
}


def destination(path):
    if path in REDIRECT:
        return REDIRECT[path]
    task, *rest = path.parts
    if task == 'R0.2b':
        return HERE / 'lib' / Path(*rest)
    if task in ('R0.2c', 'R1.1.1'):
        if path.parts[:2] == ('R1.1.1', 'yair'):
            raise ValueError(f'unexpected R1.1.1 YAIR dependency {path}')
        return HERE / 'stage' / path
    raise ValueError(f'unexpected dependency {path}')


def stage():
    seen, stack, manifest = set(), [Path(r) for r in ROOTS], []
    while stack:
        path = stack.pop()
        if path in seen or path in REDIRECT:
            continue
        seen.add(path)
        data = (WORK / path).read_bytes()
        manifest.append(f'{sha256(data).hexdigest()}  {path}\n')
        dest = destination(path)

        def link(match):
            target = Path(os.path.normpath(path.parent / match[1].decode()))
            stack.append(target)
            return f'import "{os.path.relpath(destination(target), dest.parent)}";'.encode()

        out = IMPORT.sub(link, data)
        if path.parts[0] == 'R0.2b':
            if out != data:
                raise ValueError(f'R0.2b file {path} imports outside R0.2b')
            if dest.exists() and dest.read_bytes() != data:
                raise ValueError(f'lib copy {dest} differs from {path}')
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or dest.read_bytes() != out:
            dest.write_bytes(out)
    return ''.join(sorted(manifest))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--pin', action='store_true', help='record the producer input hashes')
    manifest = stage()
    pin = HERE / 'stage.sha256'
    if parser.parse_args().pin:
        pin.write_text(manifest)
    elif manifest != pin.read_text():
        raise SystemExit('R1.1.1 producer inputs changed; refusing to use them')
    print(f'Staged {manifest.count(chr(10))} producer files')
