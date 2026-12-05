"""Minimal reader for MM0 math terms of R3.1.1's `fe_xProg`: parse `def`s, expand them, evaluate numerals.

Terms are tuples `(head, arg, ...)`; `expand` unfolds the defs named in `UNFOLD` (the templates and helpers),
leaving every other name as an opaque head.
"""
import re
from pathlib import Path

TOK = re.compile(r'\(|\)|[A-Za-z_.][A-Za-z0-9_.]*')
DEF = re.compile(r'(?:^|\n)def (\w+)((?:\s*\([^)]*\)|\s*\{[^}]*\})*)\s*:\s*(\w+)\s*=\s*\$(.*?)\$\s*;', re.S)


def defs_of(text):
    out = {}
    for m in DEF.finditer(text):
        name, binders, _, body = m.groups()
        params = []
        for grp in re.finditer(r'[({]([^)}]*)[)}]', binders):
            names, _, sort = grp[1].partition(':')
            if sort.strip() in ('class', 'wff') or sort.strip().startswith('class') or sort.strip().startswith('wff'):
                params += [n for n in names.split() if not n.startswith('.')]
            elif 'set' in sort:
                params += [n for n in names.split() if not n.startswith('.')]
        if re.search(r'[|\\/<>=~]|E\.|A\.', body):
            continue
        out[name] = (params, parse(body))
    return out


def parse(s):
    toks = TOK.findall(s)
    pos = [0]

    def atom():
        t = toks[pos[0]]
        pos[0] += 1
        if t == '(':
            e = app()
            assert toks[pos[0]] == ')', toks[pos[0]:pos[0] + 5]
            pos[0] += 1
            return e
        return (t,)

    def app():
        h = toks[pos[0]]
        if h == '(':
            return atom()
        pos[0] += 1
        args = []
        while pos[0] < len(toks) and toks[pos[0]] != ')':
            args.append(atom())
        return (h, *args)

    e = app()
    return e


def subst(e, env):
    if len(e) == 1 and e[0] in env:
        return env[e[0]]
    return (e[0], *[subst(a, env) for a in e[1:]])


def expand(e, defs, unfold):
    h = e[0]
    args = [expand(a, defs, unfold) for a in e[1:]]
    if h in unfold and h in defs:
        params, body = defs[h]
        assert len(params) == len(args), (h, params, args)
        return expand(subst(body, dict(zip(params, args))), defs, unfold)
    return (h, *args)


NUM0 = {'mz', 'cz'}
HEX = re.compile(r'u([0-9a-f]+)$')


def num(e, defs):
    """Value of a numeral term, or None"""
    h = e[0]
    if h in NUM0 and len(e) == 1:
        return 0
    if h in ('c1',) and len(e) == 1:
        return 1
    if h in ('c2',) and len(e) == 1:
        return 2
    if h in ('ms', 'cS') and len(e) == 2:
        v = num(e[1], defs)
        return None if v is None else v + 1
    if h in ('Tb0', 'Tb1') and len(e) == 2:
        v = num(e[1], defs)
        return None if v is None else 2 * v + (h == 'Tb1')
    if h == 'pMul' and len(e) == 3:
        a, b = num(e[1], defs), num(e[2], defs)
        return None if a is None or b is None else a * b
    if h == 'pAdd' and len(e) == 3:
        a, b = num(e[1], defs), num(e[2], defs)
        return None if a is None or b is None else a + b
    if len(e) == 1 and HEX.match(h):
        return int(HEX.match(h)[1], 16)
    if len(e) == 1 and h in defs and not defs[h][0]:
        return num(defs[h][1], defs)
    return None


def load(*paths):
    defs = {}
    for p in paths:
        defs.update(defs_of(Path(p).read_text()))
    return defs
