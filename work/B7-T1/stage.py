"""Pin the import closure; preserve producer-relative paths in a checked local mirror."""
from hashlib import sha256
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
work = here.parent
stage = here / 'stage'
roots = ['R2.4.1/examples/examples']
modules = ['expand', 'provider', 'callTrace', 'stdout', 't1']
token = re.compile(r'--[^\n]*|\bimport\b(?:\s+"([^"\\\n]+)"\s*;)?')


def imports(path):
    for m in token.finditer(path.read_text()):
        if m[0] == 'import':
            raise ValueError(f'unsupported import in {path}')
        if m[1]:
            yield (path.parent / m[1]).resolve(strict=True)


def closure(todo, allowed):
    seen = set()
    while todo:
        p = todo.pop()
        if p not in seen:
            if not allowed(p):
                raise ValueError(f'unapproved dependency: {p}')
            seen.add(p)
            todo.extend(imports(p))
    return seen


src = closure([work / (r + ext) for r in roots for ext in ('.mm0', '.mm1')],
              lambda p: p.is_relative_to(work) and p.relative_to(work).parts[0].startswith('R') and p.suffix in ('.mm0', '.mm1'))
manifest = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(work)}\n' for p in sorted(src))
pin = here / 'stage.sha256'
if sys.argv[1:] == ['--pin']:
    pin.write_text(manifest)
elif manifest != pin.read_text():
    raise ValueError('producer closure or digest changed')
outputs = set()
for p in sorted(src):
    out = stage / p.relative_to(work)
    if out.resolve() != out:
        raise ValueError(f'symlink: {out}')
    out.parent.mkdir(parents=True, exist_ok=True)
    if not out.exists():
        out.write_bytes(p.read_bytes())
    if out.read_bytes() != p.read_bytes():
        raise ValueError(f'stale staged copy: {out}')
    outputs.add(out)
if outputs != {p for p in stage.rglob('*') if not p.is_dir() or p.is_symlink()}:
    raise ValueError('unexpected staged files')
print(f'{len(outputs)} pinned files, including {sum("R0.2b" in p.parts for p in src)} byte-identical R0.2b files')
if not sys.argv[1:]:
    own = {here / (m + ext) for m in modules for ext in ('.mm0', '.mm1')}
    for ext in ('.mm0', '.mm1'):
        reached = closure([here / ('t1' + ext)], (own | outputs).__contains__)
        if reached & own != {p for p in own if p.suffix == ext}:
            raise ValueError(f'incomplete authored {ext} closure')
        print(f'{ext}: {len(reached)} reachable files')
