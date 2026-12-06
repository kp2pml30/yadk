"""Estimated global-trace entries held by all envs: sum_f sum_g paths(f, g) * globals(g) (globals ~ `(def` count).

Usage: [OVR=..] python3 -I cost.py ROOT.mm1 [TOP]
"""
import re
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import paths  # noqa: E402

DEF = re.compile(r'\(def\s')


def main():
    root = Path(sys.argv[1]).resolve()
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 15

    @lru_cache(None)
    def deps(p):
        return tuple(paths.imports(p))

    @lru_cache(None)
    def pf(p):
        out = {p: 1}
        for q in deps(p):
            for g, n in pf(q).items():
                out[g] = out.get(g, 0) + n
        return out

    @lru_cache(None)
    def ng(p):
        return len(DEF.findall(p.read_text()))

    rows = []
    for f in pf(root):
        rows.append((sum(n * ng(g) for g, n in pf(f).items()), f.as_posix().split('/tree/')[-1]))
    rows.sort(reverse=True)
    print(f'total {sum(r[0] for r in rows):,}')
    for s, f in rows[:top]:
        print(f'{s:>16,} {f}')


if __name__ == '__main__':
    main()
