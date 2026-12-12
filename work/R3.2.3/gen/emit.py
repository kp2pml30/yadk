"""Untrusted reference emitter for the R3.2.3 layout, used to cross-check the closed evaluation of `xL`.

Layout (PROGRESS.md "Design"): every micro-op is one 10-octet slot; node (j, m, t) is node t of group m of block j
(t = 0 the spine node, t >= 1 the then-chain of a spine branch); frame cell s at DB + 8 s, table r cell i at
DB + 8 (FS + r 2^K + i), DB the first address after the code.
Usage: python3 -I emit.py OUT8 OUT7  (the budget-8 and budget-7 images of `fe_xProg`)
"""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import xprog  # noqa: E402

BASE = 0x400000
ENTRY = BASE + 0x78
CODE = ENTRY + 10
NOP = 0x90
RAX, RCX, RDX, RDI = 0, 1, 2, 7
FS = 64
KB = 4


def ld(g, a):
    assert a < 2 ** 31
    return bytes([0x48, 0x8B, 0x04 | g << 3, 0x25]) + struct.pack('<I', a)


def st(g, a):
    assert a < 2 ** 31
    return bytes([0x48, 0x89, 0x04 | g << 3, 0x25]) + struct.pack('<I', a)


def movI(g, x):
    assert 0 <= x < 2 ** 64
    return bytes([0x48, 0xB8 + g]) + struct.pack('<Q', x)


def movR(s, d):
    return bytes([0x48, 0x89, 0xC0 | s << 3 | d])


def add(s, d):
    return bytes([0x48, 0x01, 0xC0 | s << 3 | d])


def sub(s, d):
    return bytes([0x48, 0x29, 0xC0 | s << 3 | d])


def jrcxz(b):
    return bytes([0xE3, b])


JMP = bytes([0xFF, 0xE1])
SYS = bytes([0x0F, 0x05])
LDX = bytes([0x48, 0x8B, 0x04, 0xCA])
STX = bytes([0x48, 0x89, 0x04, 0xCA])


def shr(b):
    return bytes([0x48, 0xC1, 0xE9, b])


def pad(b):
    assert len(b) <= 10
    return b + bytes([NOP] * (10 - len(b)))


def spine(body):
    """Groups: [spine node, then-chain nodes...]"""
    groups = []
    while True:
        node = body
        if node[0] == 'br':
            then, chain = node[2], []
            while then[0] in ('op', 'eff'):
                chain.append(then)
                then = then[3]
            assert then[0] in ('jmp', 'exit'), then
            chain.append(then)
            groups.append([node] + chain)
            body = node[3]
        elif node[0] in ('op', 'eff'):
            groups.append([node])
            body = node[3]
        else:
            groups.append([node])
            return groups


def size(node):
    k = node[0]
    if k == 'op':
        f = node[1][0]
        return {'c1': 2, 'c64': 2, 'addr': 2, 'tab': 2, 'add': 4, 'sub': 4, 'eq': 7, 'ltu': 14, 'get': 9}[f]
    if k == 'eff':
        return 9
    if k == 'exit':
        return 3
    if k == 'jmp':
        return 4 * len(node[2]) + 2
    return 6


def nodes_of(blocks):
    """(j, m, t, node, env size) in layout order"""
    out = []
    for j, (_, sig, body) in enumerate(blocks):
        n = len(sig)
        for m, grp in enumerate(spine(body)):
            nt = n
            for t, node in enumerate(grp):
                out.append((j, m, t, node, nt))
                if node[0] == 'op':
                    nt += 1
            if grp[0][0] == 'op':
                n += 1
    return out


def compile_blocks(blocks, tables):
    nodes = nodes_of(blocks)
    idx, at = {}, 0
    for j, m, t, node, _ in nodes:
        idx[j, m, t] = at
        at += size(node)
    total = at
    db = CODE + 10 * total

    def fa(s):
        assert 0 <= s < FS, s
        return db + 8 * s

    def ta(r):
        return db + 8 * (FS + r * 2 ** KB)

    def addr(k):
        return CODE + 10 * k

    codes = {v: j for j, (v, _, _) in enumerate(blocks)}
    codes['fe_cRet'] = codes['ws_xRet']
    slots = []
    for j, m, t, node, n in nodes:
        def x(i):
            assert 0 <= i < n
            return fa(n - 1 - i)
        k = node[0]
        here = len(slots)
        if k == 'op':
            f, a = node[1], node[2]
            if f[0] in ('c1', 'c64', 'addr', 'tab'):
                v = {'c1': lambda: f[1], 'c64': lambda: f[1], 'addr': lambda: addr(idx[codes[f[1]], 0, 0]),
                     'tab': lambda: ta(tables[f[1]])}[f[0]]()
                out = [movI(RAX, v), st(RAX, fa(n))]
            elif f[0] in ('add', 'sub'):
                out = [ld(RAX, x(a[0])), ld(RCX, x(a[1])), (add if f[0] == 'add' else sub)(RCX, RAX), st(RAX, fa(n))]
            elif f[0] == 'ltu':
                # Equal top bits: top(x-y) decides. Unequal: top(y) decides.
                out = [ld(RCX, x(a[0])), ld(RAX, x(a[1])), sub(RAX, RCX), shr(63), movR(RCX, RDX),
                       movR(RAX, RCX), shr(63), movR(RCX, RAX), ld(RCX, x(a[0])), shr(63), sub(RAX, RCX),
                       jrcxz(18), movR(RAX, RDX), st(RDX, fa(n))]
            elif f[0] == 'eq':
                out = [ld(RAX, x(a[0])), ld(RCX, x(a[1])), sub(RAX, RCX), movI(RAX, 1), jrcxz(18), movI(RAX, 0),
                       st(RAX, fa(n))]
            else:
                out = [ld(RCX, x(a[1])), shr(KB), jrcxz(28), movI(RCX, 0), JMP, ld(RCX, x(a[1])), ld(RDX, x(a[0])),
                       LDX, st(RAX, fa(n))]
        elif k == 'eff':
            a = node[2]
            out = [ld(RCX, x(a[1])), shr(KB), jrcxz(28), movI(RCX, 0), JMP, ld(RCX, x(a[1])), ld(RDX, x(a[0])),
                   ld(RAX, x(a[2])), STX]
        elif k == 'exit':
            out = [ld(RDI, x(node[1])), movI(RAX, 60), SYS]
        elif k == 'jmp':
            a = node[2]
            out = [ld(RCX, x(node[1]))]
            for i, y in enumerate(a):
                out += [ld(RAX, x(y)), st(RAX, fa(n + i))]
            for i in range(len(a)):
                out += [ld(RAX, fa(n + i)), st(RAX, fa(i))]
            out += [JMP]
        else:
            out = [ld(RCX, x(node[1])), jrcxz(28), movI(RCX, addr(idx[j, m, 1])), JMP, movI(RCX, addr(idx[j, m + 1, 0])),
                   JMP]
        assert len(out) == size(node)
        assert here == idx[j, m, t]
        slots += out
    return slots, db, codes, idx


def image(blocks, tables, budget):
    slots, db, codes, idx = compile_blocks(blocks, tables)
    code = b''.join(pad(s) for s in slots)
    end_block = CODE + 10 * idx[codes['mz'], 0, 0]
    frame = [1, 0, 0, 0] + [0] * (FS - 4)
    # entry index i is frame cell K0 - 1 - i: sp fp cp u = 1 0 0 0
    frame[:4] = [0, 0, 0, 1]
    cells = []
    for r in range(9):
        if r == 0:
            vals = [2 ** 32] + [0] * 15
        elif r in (6, 7):
            vals = [end_block] * 16
        elif r == 8:
            vals = [1 if i < budget else 0 for i in range(16)]
        else:
            vals = [0] * 16
        cells += vals
    data = b''.join(struct.pack('<Q', v) for v in frame + cells)
    size = 0x78 + 10 + len(code) + len(data)
    ident = b'\x7fELF' + bytes([2, 1, 1, 0]) + bytes(8)
    ehdr = ident + struct.pack('<HHIQQQIHHHHHH', 2, 0x3E, 1, ENTRY, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    phdr = struct.pack('<IIQQQQQQ', 1, 7, 0, BASE, BASE, size, size, 0x1000)
    out = ehdr + phdr + pad(movI(RAX, 0)) + code + data
    assert len(out) == size
    return out, len(slots)


if __name__ == '__main__':
    bl = xprog.blocks()
    tabs = {h: h for h in range(9)}
    for path, b in zip(sys.argv[1:3], (8, 7)):
        data, n = image(bl, tabs, b)
        Path(path).write_bytes(data)
        print(f'{path}: {len(data)} octets, {n} slots')
