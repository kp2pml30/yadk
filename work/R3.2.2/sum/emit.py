"""Untrusted reference emitter for the R3.2.2 layout, used to cross-check the closed evaluation of `sum`.

Blocks are lists of nodes; arguments are de Bruijn indices. Slots are descriptors: ('movI', gpr, imm),
('movR'|'add'|'sub', src, dst), ('jrcxz', rel), ('jmp',), ('sys',), ('nop',).
Usage: python3 -I emit.py OUT
"""
import struct
import sys

BASE = 0x400000
ENTRY = BASE + 0x78
CODE = ENTRY + 10
NOP = 0x90
RCX, RAX, RDI = 1, 0, 7
OPC = {'movR': 0x89, 'add': 0x01, 'sub': 0x29}


def reg(slot):
    assert 0 <= slot < 11
    return 5 + slot


def rex(r, b):
    return 0x48 | (r >> 3) << 2 | (b >> 3)


def modrm(r, b):
    return 0xC0 | (r & 7) << 3 | (b & 7)


def octets(slot):
    kind = slot[0]
    if kind == 'movI':
        g, imm = slot[1:]
        assert 0 <= imm < 2**64
        return bytes([0x48 | g >> 3, 0xB8 + (g & 7)]) + struct.pack('<Q', imm)
    if kind in OPC:
        s, d = slot[1:]
        out = [rex(s, d), OPC[kind], modrm(s, d)]
    elif kind == 'jrcxz':
        assert 0 <= slot[1] < 128
        out = [0xE3, slot[1]]
    else:
        out = {'jmp': [0xFF, 0xE1], 'sys': [0x0F, 0x05], 'nop': []}[kind]
    return bytes(out) + bytes([NOP] * (10 - len(out)))


# (code value, params, nodes); nodes: ('c64', l), ('eq'|'add'|'sub', x, y), ('addr', block),
# ('exit', x), ('jmp', x, [args]), ('br', x, (x1, [args1]), (x2, [args2]))
SUM = [
    (0, 0, [('c64', 3), ('c64', 0), ('addr', 1), ('jmp', 0, [1, 2])]),
    (1, 2, [('c64', 0), ('eq', 1, 0), ('addr', 3), ('addr', 2), ('br', 2, (1, [5]), (0, [5, 4]))]),
    (2, 2, [('add', 1, 0), ('c64', 1), ('sub', 2, 0), ('addr', 1), ('jmp', 0, [3, 1])]),
    (3, 1, [('c64', 6), ('eq', 1, 0), ('exit', 0)]),
]


def jsz(args):
    return 2 * len(args) + 2


def size(node):
    kind = node[0]
    return {'c64': 1, 'addr': 1, 'add': 3, 'sub': 3, 'eq': 5, 'exit': 3}.get(kind) or (
        jsz(node[2]) if kind == 'jmp' else 2 + jsz(node[2][1]) + jsz(node[3][1]))


def compile_blocks(blocks):
    starts, at = [], 0
    for _, _, nodes in blocks:
        starts.append(at)
        at += sum(size(n) for n in nodes)
    slots = []

    def slot_of(k, m, x):
        s = k + m - 1 - x
        assert 0 <= s < k + m
        return s

    def target(nodes, m, x):
        assert x < m and nodes[m - 1 - x][0] == 'addr'
        return nodes[m - 1 - x][1]

    def jump(k, m, nodes, x, args):
        d = k + m
        out = [('movR', reg(slot_of(k, m, a)), reg(d + t)) for t, a in enumerate(args)]
        out += [('movR', reg(d + t), reg(t)) for t in range(len(args))]
        return out + [('movI', RCX, CODE + 10 * starts[target(nodes, m, x)]), ('jmp',)]

    for _, k, nodes in blocks:
        for m, node in enumerate(nodes):
            kind, d = node[0], k + m
            if kind == 'c64':
                out = [('movI', reg(d), node[1])]
            elif kind == 'addr':
                out = [('nop',)]
            elif kind in ('add', 'sub'):
                out = [('movR', reg(slot_of(k, m, node[1])), RCX), (kind, reg(slot_of(k, m, node[2])), RCX),
                       ('movR', RCX, reg(d))]
            elif kind == 'eq':
                out = [('movR', reg(slot_of(k, m, node[1])), RCX), ('sub', reg(slot_of(k, m, node[2])), RCX),
                       ('movI', reg(d), 1), ('jrcxz', 18), ('movI', reg(d), 0)]
            elif kind == 'exit':
                out = [('movR', reg(slot_of(k, m, node[1])), RDI), ('movI', RAX, 60), ('sys',)]
            elif kind == 'jmp':
                out = jump(k, m, nodes, node[1], node[2])
            else:
                (x1, a1), (x2, a2) = node[2], node[3]
                out = [('movR', reg(slot_of(k, m, node[1])), RCX), ('jrcxz', 20 * len(a1) + 28)]
                out += jump(k, m, nodes, x1, a1) + jump(k, m, nodes, x2, a2)
            assert len(out) == size(node)
            slots += out
    return slots


def image(slots):
    code = b''.join(octets(s) for s in slots)
    size = 0x78 + 10 + len(code)
    ident = b'\x7fELF' + bytes([2, 1, 1, 0]) + bytes(8)
    ehdr = ident + struct.pack('<HHIQQQIHHHHHH', 2, 0x3E, 1, ENTRY, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    phdr = struct.pack('<IIQQQQQQ', 1, 5, 0, BASE, BASE, size, size, 0x1000)
    out = ehdr + phdr + octets(('movI', RAX, 0)) + code
    assert len(out) == size
    return out


if __name__ == '__main__':
    data = image(compile_blocks(SUM))
    with open(sys.argv[1], 'wb') as f:
        f.write(data)
    print(f'{len(data)} octets')
