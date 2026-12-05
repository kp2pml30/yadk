"""Stage one import tree for M-hello.1: R3.2.1's single-yair tree plus R3.2.1's lowering and R3.3.1's hello helpers.

Same rule as R3.2.1/stage.py: R2.3.2-hello's closure (R1.1.1's yair copy redirected to R2.3.2/yair, the sum adapter
in R1.1.1/model), then the target producers, R2.5.1 from R3.2.1's read-only snapshot, and R3.2.1 itself, all with
imports rewritten to the canonical paths. One R1.1.1, one yair, one R0.2b.
Usage: stage.py OUT [--pin] (--pin rewrites stage.sha256)."""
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
SNAP = WORK / 'R3.2.1/snap'
ROOTS = ('R2.1.1/slice.mm0', 'R2.1.1/slice.mm1', 'R3.3.1/writer/writer.mm0', 'R3.3.1/writer/writer.mm1',
         'R2.5.1/quote/quote.mm0', 'R2.5.1/quote/quote.mm1', 'R3.2.1/r321.mm0', 'R3.2.1/r321.mm1',
         'R3.3.1/hello/lemmas.mm1')
TASKS = {'R2.1.1', 'R3.3.1', 'R2.5.1', 'R1.2.1', 'R2.4.1', 'R1.1.1', 'R0.2b', 'R0.2c', 'R3.2.1'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
# Generator inputs read in place (not staged), pinned with the staged files
TOOLS = ('R3.3.1/hello/gen.py', 'R1.2.1/literals/emit.py', 'R2.3/mkmm0.py', 'R3.2.1/audit.py', 'M-hello.0/out/hello',
         'M-hello.0/out/two-writes')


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

    stack = [Path(root) for root in ROOTS]
    extra = {}
    while stack:
        path = stack.pop()
        if path in files:
            continue
        if path.parts[0] not in TASKS:
            raise ValueError(f'Unexpected dependency: {path}')
        data = ((SNAP if path.parts[0] == 'R2.5.1' else WORK) / path).read_bytes()
        extra[path] = sha256(data).hexdigest()

        def link(match):
            dest = canonical(mod.normalized(path.parent / match[1].decode()))
            stack.append(dest)
            return f'import "{os.path.relpath(dest, path.parent)}";'.encode()

        files[path] = IMPORT.sub(link, data)
    tools = {Path(t): sha256((WORK / t).read_bytes()).hexdigest() for t in TOOLS}
    pinned = ''.join(f'{d}  {p}\n' for p, d in sorted({**inputs, **extra, **tools}.items()))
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
        if (SNAP / f'R2.5.1/source/trace.{ext}').read_bytes() != (WORK / f'R2.3.2-hello/source/trace.{ext}').read_bytes():
            raise ValueError('R2.5.1 trace pin differs from R2.3.2-hello source/trace')
    print(f'Staged {len(files)} files ({len(extra)} beyond R2.3.2-hello, '
          f'{sum(p.parts[0] == "R0.2b" for p in files)} byte-identical R0.2b)', flush=True)


if __name__ == '__main__':
    main()
