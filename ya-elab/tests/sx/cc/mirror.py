"""
Untrusted: the Python mirror's ELF (`emit4.image`, branch byte-example) of the blocks and data dump.scm writes, and
its node layout `(j m t environment-size first-slot slots)`, one node per line.
Usage: python3 -I mirror.py DUMP OUT-ELF OUT-NODES
"""

import sys
import types
from pathlib import Path

# emit4 imports the generator of its own fixture, unused here
sys.modules['xprog'] = types.ModuleType('xprog')
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'data'))
import emit4  # noqa: E402

NAMED = {'fAdd64': 'add', 'fSub64': 'sub', 'fEq64': 'eq', 'fLtU64': 'ltu', 'fGet': 'get', 'eSet': 'set',
         'fShr32': 'shr32', 'fShl32': 'shl32', 'fTrunc8': 'trunc8', 'fZext8': 'zext8', 'fLoad8': 'load8',
         'eStore8': 'store8'}


def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    stack = [[]]
    for t in toks:
        if t == '(':
            stack.append([])
        elif t == ')':
            x = stack.pop()
            stack[-1].append(x)
        else:
            stack[-1].append(int(t) if t.isdigit() else t)
    [x] = stack[0]
    return x


def irl(x):
    out = []
    while x != 'nil':
        _, h, x = x
        out.append(h)
    return out


def idx(i):
    k = 0
    while i != 'cz':
        k, i = k + 1, i[1]
    return k


def key(cv):
    """a code value as the string emit4 names blocks by"""
    return repr(cv)


def desc(f):
    head, args = (f[0], f[1:]) if isinstance(f, list) else (f, [])
    if head in ('fConst1', 'fConst64'):
        return ('c1' if head == 'fConst1' else 'c64', args[0])
    if head == 'fAddr':
        return ('addr', key(args[0]))
    if head == 'fTable':
        return ('tab', idx(args[0]))
    if head == 'fMem':
        return ('mem', idx(args[0]))
    return (NAMED[head],)


def tree(t):
    k = t[0]
    if k in ('op', 'eff'):
        return (k, desc(t[1]), [idx(i) for i in irl(t[2])], tree(t[3]))
    if k == 'br':
        return ('br', idx(t[1]), tree(t[2]), tree(t[3]))
    if k == 'jmp':
        return ('jmp', idx(t[1]), [idx(i) for i in irl(t[2])])
    return ('exit', idx(t[1]))


def val(v):
    if v[0] == 'wordV':
        return v[1]
    if v[0] == 'codeV':
        return key(v[1])
    raise ValueError(v)


def row(cells):
    """(T, X, Y) of a threshold table: cell i is X below T, Y from T on"""
    vs = [val(c) for c in cells]
    t = next((i for i, v in enumerate(vs) if v != vs[0]), len(vs))
    if t == len(vs):
        return (t, vs[0], vs[0]) if vs else (0, 0, 0)
    assert all(v == vs[t] for v in vs[t:]), vs
    return (t, vs[0], vs[t])


def lst(x):
    out = []
    while x != 'Nil':
        _, h, x = x
        out.append(h)
    return out


def main():
    dump, out_elf, out_nodes = sys.argv[1:]
    blocks, data = parse(Path(dump).read_text())
    bl = [(key(b[1]), irl(b[2]), tree(b[3])) for b in irl(blocks)]
    _, old, heaps = data
    _, k, entry, tabs = old
    tabs = irl(tabs)
    rows = [row(irl(t[3])) for t in tabs]
    assert all(len(irl(t[3])) == 2**k for t in tabs)
    tables = {idx(t[1]): i for i, t in enumerate(tabs)}
    hs = [(idx(h[1]), h[2], h[3], bytes(lst(h[4]))) for h in irl(heaps)]
    img, _ = emit4.image(bl, tables, None, hs, k, rows, tuple(val(v) for v in irl(entry)))
    Path(out_elf).write_bytes(img)
    lines, at = [], emit4.K0
    for j, m, t, node, n in emit4.nodes_of(bl):
        lines.append(f'({j} {m} {t} {n} {at} {emit4.size(node)})')
        at += emit4.size(node)
    Path(out_nodes).write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
