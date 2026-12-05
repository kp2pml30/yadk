"""Stage one import tree for source (R2.5.1, R2.3.2-hello) and target (R2.1.1, R3.3.1) producers.

The source side runs on R2.3.2-hello's closure rule (R1.1.1's yair copy redirected to R2.3.2/yair, the sum adapter
in R1.1.1/model). The target producers are added on top of the same files, so the tree has 1 R1.1.1, 1 yair and
1 R0.2b. R2.5.1 is read from the read-only snapshot snap/R2.5.1 (R2.5.1b edits it in parallel).
Usage: stage.py OUT [--snap] [--pin] (--snap refreshes snap/ from R2.5.1, --pin rewrites stage.sha256)."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from subprocess import run
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOTS = ('R2.1.1/slice', 'R3.3.1/writer/writer', 'R2.5.1/quote/quote')
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')


def producer():
    spec = spec_from_file_location('hello_stage', WORK / 'R2.3.2-hello/stage.py')
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    out = Path(sys.argv[1]).resolve()
    mod = producer()
    files, inputs = mod.closure()
    if mod.manifest(inputs) != (WORK / 'R2.3.2-hello/stage.sha256').read_text():
        raise ValueError('R2.3.2-hello closure inputs changed; refusing to stage')

    def canonical(path):
        if path.parts[:2] == ('R2.5.1', 'stage'):
            path = Path(*path.parts[2:])
        return mod.canonical(path)

    stack = [Path(root + ext) for root in ROOTS for ext in ('.mm0', '.mm1')]
    extra = {}
    while stack:
        path = stack.pop()
        if path in files:
            continue
        if path.parts[0] not in {'R2.1.1', 'R3.3.1', 'R2.5.1', 'R1.2.1', 'R2.4.1', 'R1.1.1', 'R0.2b', 'R0.2c'}:
            raise ValueError(f'Unexpected dependency: {path}')
        if path.parts[0] == 'R2.5.1':
            if '--snap' in sys.argv:
                (HERE / 'snap' / path).parent.mkdir(parents=True, exist_ok=True)
                (HERE / 'snap' / path).write_bytes((WORK / path).read_bytes())
            data = (HERE / 'snap' / path).read_bytes()
        else:
            data = (WORK / path).read_bytes()
        extra[path] = sha256(data).hexdigest()

        def link(match):
            dest = canonical(mod.normalized(path.parent / match[1].decode()))
            stack.append(dest)
            return f'import "{os.path.relpath(dest, path.parent)}";'.encode()

        files[path] = IMPORT.sub(link, data)
    pinned = ''.join(f'{d}  {p}\n' for p, d in sorted({**inputs, **extra}.items()))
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
    for ext in ('mm0', 'mm1'):
        if (HERE / f'snap/R2.5.1/source/trace.{ext}').read_bytes() != (WORK / f'R2.3.2-hello/source/trace.{ext}').read_bytes():
            raise ValueError('R2.5.1 trace pin differs from R2.3.2-hello source/trace')
    print(f'Staged {len(files)} files ({len(extra)} beyond R2.3.2-hello, '
          f'{sum(p.parts[0] == "R0.2b" for p in files)} byte-identical R0.2b)', flush=True)


if __name__ == '__main__':
    main()
