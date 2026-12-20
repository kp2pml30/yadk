"""Untrusted P4 reference emitter for the legacy fixture ABI plus packed declared heaps.

Layout (PROGRESS.md "Design"): every micro-op is one 10-octet slot; node (j, m, t) is node t of group m of block j
(t = 0 the spine node, t >= 1 the then-chain of a spine branch); frame cell s at DB + 8 s, table r cell i at
DB + 8 (FS + r 2^K + i), DB the first address after the code.
Usage: python3 -I emit.py OUT8 OUT7  (the budget-8 and budget-7 images of `fe_xProg`)
"""
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'R3.2.3/gen'))
import xprog  # noqa: E402

BASE = 0x400000
ENTRY = BASE + 0x78
CODE = ENTRY + 10
NOP = 0x90
RAX, RCX, RDX, RSI, RDI, R9, R10, R11 = 0, 1, 2, 6, 7, 9, 10, 11
FS = 64
KB = 4
NT = 9
# the startup's slots before the code: reserve, then commit, each checked, a failed one stopping on UD2
K0 = 21
MMAP, PROT_RW, MAP_RESERVE, MAP_COMMIT = 9, 3, 0x104022, 0x32


def ld(g, a):
    assert a < 2 ** 31
    return bytes([0x48, 0x8B, 0x04 | g << 3, 0x25]) + struct.pack('<I', a)


def st(g, a):
    assert a < 2 ** 31
    return bytes([0x48, 0x89, 0x04 | g << 3, 0x25]) + struct.pack('<I', a)


def movI(g, x):
    assert 0 <= x < 2 ** 64
    return bytes([0x48 + (g >> 3), 0xB8 + (g & 7)]) + struct.pack('<Q', x)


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
UD2 = bytes([0x0F, 0x0B])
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
        return {'c1': 2, 'c64': 2, 'addr': 2, 'tab': 2, 'add': 4, 'sub': 4, 'eq': 7, 'ltu': 14, 'get': 9,
                'mem': 2, 'shr32': 3, 'shl32': 3, 'trunc8': 3, 'zext8': 3, 'load8': 18}[f]
    if k == 'eff':
        return {'set': 9, 'store8': 18}[node[1][0]]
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


def heap_end(base, lengths):
    end = base
    for length in lengths:
        if type(length) is not int or length < 0:
            raise ValueError('invalid heap length')
        end += length
    if not 0 <= base <= end < 2**31:
        raise ValueError('packed extent does not fit disp32')
    return end


def compile_blocks(blocks, tables, heaps=(), kb=KB, alias=None):
    nodes = nodes_of(blocks)
    idx, at = {}, 0
    for j, m, t, node, _ in nodes:
        idx[j, m, t] = at
        at += size(node)
    total = at
    db = CODE + 10 * (K0 + total)

    def fa(s):
        assert 0 <= s < FS, s
        return db + 8 * s

    def ta(r):
        return db + 8 * (FS + r * 2 ** kb)

    def addr(k):
        return CODE + 10 * (K0 + k)

    heap = {}
    end = ta(NT)
    # the octets are packed unpadded, so only 1 heap may be short of its length
    if len(heaps) > 1:
        raise ValueError('more than 1 heap')
    for h, length, _, data in heaps:
        if h in heap or type(data) is not bytes or len(data) > length:
            raise ValueError('duplicate handle or invalid packed bytes')
        heap[h] = end, length
        end = heap_end(end, [length])
    heap_end(end, [])

    codes = {v: j for j, (v, _, _) in enumerate(blocks)}
    codes.update({a: codes[b] for a, b in (alias or {}).items()})
    slots, mem_result = [], {}
    for j, m, t, node, n in nodes:
        def x(i):
            assert 0 <= i < n
            return fa(n - 1 - i)
        def guarded(a):
            # Direct mem-result operand only, never a pointer supplied in an entry or a jump.
            x(a[0])
            if (j, n - 1 - a[0]) not in mem_result:
                raise ValueError('expected a direct declared heap handle')
            _, length = heap[mem_result[j, n - 1 - a[0]]]
            # The upper-bit test prevents wrap in the signed-bit test of index minus length.
            # After SHR the result is 1 for a hit. Subtract 1 for the second JRCXZ.
            return [ld(RCX, x(a[1])), shr(63), jrcxz(28), movI(RCX, 0), JMP,
                    ld(RCX, x(a[1])), movI(RAX, length), sub(RAX, RCX), shr(63),
                    movI(RAX, 1), sub(RAX, RCX), jrcxz(28), movI(RCX, 0), JMP,
                    ld(RDX, x(a[0])), ld(RCX, x(a[1]))]

        k = node[0]
        here = len(slots)
        if k == 'op':
            f, a = node[1], node[2]
            mem_result.pop((j, n), None)
            if f[0] == 'mem':
                if f[1] not in heap:
                    raise ValueError('undeclared heap handle')
                mem_result[j, n] = f[1]
                out = [movI(RAX, heap[f[1]][0]), st(RAX, fa(n))]
            elif f[0] == 'load8':
                out = guarded(a) + [b'\x0f\xb6\x04\x0a', st(RAX, fa(n))]
            elif f[0] in ('trunc8', 'zext8'):
                out = [ld(RAX, x(a[0])), b'\x0f\xb6\xc0', st(RAX, fa(n))]
            elif f[0] in ('shr32', 'shl32'):
                shift = shr(32) if f[0] == 'shr32' else b'\x48\xc1\xe1\x20'
                out = [ld(RCX, x(a[0])), shift, st(RCX, fa(n))]
            elif f[0] in ('c1', 'c64', 'addr', 'tab'):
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
                out = [ld(RCX, x(a[1])), shr(kb), jrcxz(28), movI(RCX, 0), JMP, ld(RCX, x(a[1])), ld(RDX, x(a[0])),
                       LDX, st(RAX, fa(n))]
        elif k == 'eff' and node[1][0] == 'store8':
            a = node[2]
            out = guarded(a) + [ld(RAX, x(a[2])), b'\x88\x04\x0a']
        elif k == 'eff':
            a = node[2]
            out = [ld(RCX, x(a[1])), shr(kb), jrcxz(28), movI(RCX, 0), JMP, ld(RCX, x(a[1])), ld(RDX, x(a[0])),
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


def legacy_rows(budget):
    """Tables of the legacy fixture as rows (T, X, Y): cell i is X below T, else Y; a str is a block's code value"""
    return [(1, 2 ** 32, 0)] + [(0, 0, 0)] * 5 + [(0, 'mz', 'mz')] * 2 + [(budget, 1, 0)]


def image(blocks, tables, budget, heaps=(), kb=KB, rows=None, entry=(1, 0, 0, 0), alias=None):
    heaps = tuple(heaps)
    rows = legacy_rows(budget) if rows is None else rows
    k0 = len(blocks[0][1])
    assert len(rows) == NT and len(entry) >= k0
    slots, db, codes, idx = compile_blocks(blocks, tables, heaps, kb, alias)

    def enc(v):
        return CODE + 10 * (K0 + idx[codes[v], 0, 0]) if type(v) is str else v

    # entry index i < k0 is frame cell k0 - 1 - i, the other frame cells 0
    frame = list(reversed(entry[:k0])) + [0] * (FS - k0)
    cells = [enc(x if i < t else y) for t, x, y in rows for i in range(2 ** kb)]
    data = b''.join(struct.pack('<Q', v) for v in frame + cells)
    data += b''.join(payload for _, _, _, payload in heaps)
    size = 0x78 + 10 + 10 * (K0 + len(slots)) + len(data)
    # offsets: the heaps start after the tables, the reservation reaches past every heap at its most
    h0 = db + 8 * (FS + NT * 2 ** kb) - BASE
    extent = h0 + sum(length for _, length, _, _ in heaps)
    rend = h0 + sum(mx for _, _, mx, _ in heaps)
    if not extent <= rend < 2 ** 64:
        raise ValueError('reservation does not hold the heaps')
    ma = BASE + (size + 4095) // 4096 * 4096
    start = [movI(RAX, MMAP), movI(RDI, ma), movI(RSI, rend), movI(RDX, 0), movI(R10, MAP_RESERVE), movI(R9, 0), SYS,
             movI(RCX, ma), sub(RAX, RCX), jrcxz(18), UD2,
             movI(RAX, MMAP), movI(RSI, extent), movI(RDX, PROT_RW), movI(R10, MAP_COMMIT), SYS, movI(R11, 0),
             movI(RCX, ma), sub(RAX, RCX), jrcxz(18), UD2]
    assert len(start) == K0
    code = b''.join(pad(s) for s in start + slots)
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
        data, n = image(bl, tabs, b, alias={'fe_cRet': 'ws_xRet'})
        Path(path).write_bytes(data)
        print(f'{path}: {len(data)} octets, {n} slots')
