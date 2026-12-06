"""Import-path counts: mm0-rs re-pushes every lisp global of an import once per import path, so the
global statement trace of ROOT holds (number of import paths ROOT -> file) copies of each global of a file.

Usage: python3 -I paths.py ROOT.mm1 [TOP]   (run on the staged tree, e.g. a copy made by mc.sh)
"""
import re
import sys
from functools import lru_cache
from pathlib import Path

IMP = re.compile(r'^import\s+"([^"]+)"\s*;', re.M)


def overrides():
    """`OVR='x/a.mm1=b.mm1,c.mm1;..'`: simulate other import lists (paths relative to the R3.2.3 dir of ROOT)"""
    import os
    out = {}
    for item in filter(None, os.environ.get('OVR', '').split(';')):
        f, imps = item.split('=')
        out[f] = imps.split(',') if imps else []
    return out


OVR = overrides()


def imports(p):
    for f, imps in OVR.items():
        if p.as_posix().endswith('/R3.2.3/' + f):
            return [(p.parent / m).resolve() for m in imps]
    return [(p.parent / m).resolve() for m in IMP.findall(p.read_text())]


def main():
    root = Path(sys.argv[1]).resolve()
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 25

    @lru_cache(None)
    def deps(p):
        return tuple(imports(p))

    @lru_cache(None)
    def closure(p):
        s = {p}
        for q in deps(p):
            s |= closure(q)
        return frozenset(s)

    # paths(f, g): number of import paths from f to g; total globals copies ~ sum_g paths(root, g) * globals(g)
    @lru_cache(None)
    def paths_from(p):
        out = {p: 1}
        for q in deps(p):
            for g, n in paths_from(q).items():
                out[g] = out.get(g, 0) + n
        return out

    pr = paths_from(root)
    print(f'{len(pr)} files, max paths {max(pr.values())}')
    for g, n in sorted(pr.items(), key=lambda x: -x[1])[:top]:
        print(f'{n:>12} {g}')
    print('-- per file in closure: paths to the most duplicated leaf')
    leaf = max(pr, key=pr.get)
    rows = [(paths_from(f).get(leaf, 0), f) for f in closure(root)]
    for n, f in sorted(rows, key=lambda x: -x[0])[:top]:
        print(f'{n:>12} {len(deps(f))} imports {f}')


if __name__ == '__main__':
    main()
