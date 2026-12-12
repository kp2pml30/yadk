"""Stage the native backend on the pinned P3 core; audit a proof and its interface.

Usage: stagebe.py [--pin] [ROOT ...] (default root p4frame). --pin only updates
stagebe.sha256. Old register-only and current backend modules retain separate paths.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path

import stage
import stagefe

HERE = stage.HERE
WORK = stage.WORK
ROOTS = ('R3.2.2/bk/main', 'R3.4a/a64fwdWrite', 'R3.4a/wrOk', 'R3.4b/a64fwdShift')
TASKS = stagefe.TASKS | {'R3.1.2', 'R3.2.2', 'R3.2.3', 'R3.4a', 'R3.4b', 'R2.1.1', 'R2.4.1', 'R3.3.1'}


def canonical(path):
    parts = path.parts
    if path.is_absolute() or '..' in parts or not parts or parts[0] not in TASKS:
        raise ValueError(f'unexpected producer path {path}')
    if parts[:2] in (('R2.3.2b', 'stage'), ('R3.1.2', 'stage'), ('R3.2.2', 'stage'),
                     ('R3.2.3', 'stage'), ('R3.4a', 'stage')):
        return canonical(Path(*parts[2:]))
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    return Path(stage.REDIRECT.get(path.as_posix(), path))


def destination(here, path, shared):
    if path.as_posix() in stage.OVERRIDE:
        return here / 'yair' / path.name
    if path.as_posix() in stagefe.MINE:
        return here / path.parts[1] / path.name
    common = here / 'stage' / path
    return common if common in shared else here / 'stagebe' / path


def snapshot(here, work, shared, repin=False):
    inputs, outputs = {}, {}
    stack = [Path(f'{root}.mm{k}') for root in ROOTS for k in '01']
    while stack:
        path = stack.pop()
        out = destination(here, path, shared)
        if path in inputs or out.parent == here / 'yair' or path.as_posix() in stagefe.MINE or out in shared:
            continue  # The core and frontend stages already pin and check these.
        data = (work / path).read_bytes()
        inputs[path] = sha256(data).hexdigest()
        if path.parent == Path('R1.1.1') and path.stem == 'model':
            # Match the producers' import-only view; omit the old sum/word theorems.
            data = ''.join(f'import "{name}{path.suffix}";\n' for name in
                           ('laws/laws', 'powproof/proof', 'encoding/empty')).encode()

        def link(match):
            if match.group() == b'import':
                raise ValueError(f'unsupported import syntax in {path}')
            if match[1] is None:
                return match.group()
            target = canonical(Path(os.path.normpath(path.parent / os.fsdecode(match[1]))))
            stack.append(target)
            rel = os.path.relpath(destination(here, target, shared), out.parent)
            lo, hi = match.span(1)
            return data[match.start():lo] + os.fsencode(rel) + data[hi:match.end()]

        outputs[out] = stagefe.IMPORT_TOKEN.sub(link, data)
    pinned = ''.join(f'{digest}  {p}\n' for p, digest in sorted(inputs.items()))
    pin = here / 'stagebe.sha256'
    if repin:
        pin.write_text(pinned)
    elif pinned != pin.read_text():
        raise ValueError('Backend producer input set or SHA-256 changed; refusing to stage')
    for out, data in outputs.items():
        stage.stage_file(out, data)
    actual = {p for p in (here / 'stagebe').rglob('*.mm[01]') if p.is_symlink() or not p.is_dir()}
    if actual != outputs.keys():
        raise ValueError(f'unexpected backend staged set: extra={sorted(actual - outputs.keys())}')
    return set(outputs)


def audit(here, shared, staged, roots):
    authored = {p for d in ('yair', 'fe', 'fg', 'backend') for p in (here / d).glob('*.mm[01]')}
    allowed = authored | shared | staged | {here / r for r in roots}
    allowed.update(here / f'p{n}.mm{k}' for n in (2, 3) for k in '01')
    stagefe.audit_roots(here, roots, shared | staged, allowed)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pin', action='store_true')
    parser.add_argument('roots', nargs='*', default=['p4frame'])
    args = parser.parse_args()
    shared = stagefe.main()
    staged = snapshot(HERE, WORK, shared, args.pin)
    print(f'Staged {len(staged)} backend files')
    audit(HERE, shared, staged, [f'{r}.mm{k}' for r in args.roots for k in '01'])
