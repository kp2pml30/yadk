"""Stage the R3.1.2 frontend and general simulation on the R3.1.3 core.

Closure of the R2.2-zf.1b semantics and R3.1.2's `fe/` and `fg/`, one copy of each producer file:
- R3.1.2 `stage/X` is `X`, then the mapping of `stage.py` (R2.3.2b `lib/X` is R0.2b `X`, R2.3.2b `stage/X` is `X`);
- R3.1.2 `fe/X` and `fg/X` retain their paths below `stage/R3.1.2/`, except for authored overrides here;
  override imports are checked to exist, their producer bytes are pinned;
- missing outputs are created; existing outputs must match. The stage tree must equal the union of both stages;
- imports reachable from p3.mm1 or p3.mm0 must resolve to authored files or those exact outputs.
The frontend producer bytes are pinned in `stagefe.sha256`. Usage: stagefe.py [--pin]."""
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

import stage

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
FE = ('sim', 'xprog', 'vocab', 'kit', 'runKit', 'runA', 'runB', 'runC', 'runD', 'run', 'xblocks', 'xfacts', 'xsim',
      'xworld')
OVERRIDE = ('defs', 'accept', 'valid', 'xcompile')
FG = ('arith', 'layB', 'layF', 'lay', 'layS', 'progCong', 'run2a', 'run2b', 'run2d', 'run2',
      'sCallH', 'sCall', 'sCtl', 'shape', 'termA', 'termRk', 'topA',
      'topB', 'ty', 'xreA', 'xreB', 'xreC')
FG_OVERRIDE = ('defs', 'layN', 'run2c', 'rebuild', 'sData', 'sCtlA', 'sCtlB', 'sCtlC', 'sCtlD', 'sCtlE', 'sCallA', 'sCallB',
               'sCallC', 'sCallD', 'sCallE', 'sCallF', 'sCallG', 'sCallI', 'topC', 'top', 'bnd', 'term', 'termB', 'xre')
ROOTS = ('R2.2-zf.1b/zf1b.mm1', 'R2.2-zf.1b/zf1b.mm0',
         *(f'R3.1.2/fe/{m}.mm{k}' for m in FE + OVERRIDE for k in '01'),
         *(f'R3.1.2/fg/{m}.mm{k}' for m in FG + FG_OVERRIDE for k in '01'))
TASKS = {'R0.2b', 'R0.2c', 'R1.1.1', 'R1.2.1', 'R2.2-zf.1a', 'R2.2-zf.1b', 'R2.3.2b'}
IMPORT = re.compile(rb'(?m)^import "([^"]+)";')
# Match a whole import, including its trailing comment. A bare keyword means unsupported syntax.
IMPORT_TOKEN = re.compile(rb'(?m)^[ \t]*--[^\n]*|\bimport\b(?:\s+"([^"\\\n]+)"\s*;[ \t]*(?:--[^\n]*)?)?')
MINE = {f'R3.1.2/{d}/{m}.mm{k}' for d, ms in (('fe', OVERRIDE), ('fg', FG_OVERRIDE)) for m in ms for k in '01'}
REDIRECT = {f'R1.1.1/yair/{a}.mm{k}': f'R2.3.2b/yair/{b}.mm{k}' for a, b in (('word', 'word'), ('sum', 'sumDefs'))
            for k in '01'}


def canonical(path):
    if path.as_posix() in REDIRECT:
        return Path(REDIRECT[path.as_posix()])
    parts = path.parts
    if parts[:2] == ('R3.1.2', 'stage'):
        path, parts = Path(*parts[2:]), parts[2:]
    if parts[:2] == ('R2.3.2b', 'lib'):
        return Path('R0.2b', *parts[2:])
    if parts[:2] == ('R2.3.2b', 'stage'):
        return Path(*parts[2:])
    if parts[:2] == ('R2.3.2b', 'yair') and path.stem in ('irDefs', 'irCat', 'irTsem'):
        raise ValueError(f'unexpected dependency on a core file overridden by stage.py: {path}')
    if parts[:2] in (('R3.1.2', 'fe'), ('R3.1.2', 'fg')) or parts[0] in TASKS:
        return path
    raise ValueError(f'unexpected dependency {path}')


def dest(path):
    if path.as_posix() in MINE:
        return HERE / path.parts[1] / path.name
    return HERE / 'stage' / path


def audit(staged):
    # the committed .scm of P1's switch live next to the staged .mm0 / .mm1
    actual = {p for p in (HERE / 'stage').rglob('*.mm[01]') if p.is_symlink() or not p.is_dir()}
    if actual != staged:
        raise ValueError(f'unexpected staged set: extra={sorted(actual - staged)}, missing={sorted(staged - actual)}')
    authored = {p for d in ('fg', 'fe', 'yair') for p in (HERE / d).glob('*.mm[01]')}
    allowed = staged | authored | {HERE / f'p{n}.mm{k}' for n in (2, 3) for k in '01'}
    audit_roots(HERE, ('p3.mm1', 'p3.mm0'), staged, allowed)


def audit_roots(here, roots, staged, allowed):
    for root in roots:
        seen, stack = set(), [(here / root).resolve(strict=True)]
        while stack:
            path = stack.pop()
            if path in seen:
                continue
            if path not in allowed:
                raise ValueError(f'unapproved import in {root} closure: {path}')
            seen.add(path)
            text = path.read_bytes()
            # Fail closed on import syntax outside the staging tools' literal-path convention.
            for token in IMPORT_TOKEN.finditer(text):
                if token.group() == b'import':
                    raise ValueError(f'unsupported import syntax in {path}')
                if token[1] is not None:
                    stack.append((path.parent / os.fsdecode(token[1])).resolve(strict=True))
        print(f'{root} closure: {len(seen & staged)} staged, {len(seen - staged)} authored')


def main(repin=False):
    staged = stage.main()
    files, stack = {}, [Path(r) for r in ROOTS]
    while stack:
        path = canonical(stack.pop())
        if path in files:
            continue
        data = (WORK / path).read_bytes()
        if path.as_posix() in MINE:
            files[path] = (data, None)
            continue

        def link(match, path=path):
            target = canonical(Path(os.path.normpath(path.parent / match[1].decode())))
            stack.append(target)
            return f'import "{os.path.relpath(dest(target), dest(path).parent)}";'.encode()

        files[path] = (data, IMPORT.sub(link, data))
    pinned = ''.join(f'{sha256(d).hexdigest()}  {p}\n' for p, (d, _) in sorted(files.items()))
    pin = HERE / 'stagefe.sha256'
    if repin:
        pin.write_text(pinned)
    elif pinned != pin.read_text():
        raise ValueError('Producer input set or SHA-256 changed; refusing to stage (re-pin with --pin)')
    for path, (_, data) in files.items():
        if data is None:
            continue
        out = dest(path)
        stage.stage_file(out, data)
        staged.add(out)
        if path.parts[0] == 'R0.2b' and out.read_bytes() != (WORK / path).read_bytes():
            raise ValueError(f'staged {out} differs from its producer')
    for p in sorted(MINE):
        out = dest(Path(p))
        for imp in IMPORT.findall(out.read_bytes()):
            if not (out.parent / imp.decode()).is_file():
                raise ValueError(f'override {out} imports missing {imp.decode()}')
    print(f'Staged {len(files) - len(MINE)} frontend files, {len(MINE)} overridden by fe/ or fg/')
    audit(staged)
    return staged


if __name__ == '__main__':
    main('--pin' in sys.argv)
