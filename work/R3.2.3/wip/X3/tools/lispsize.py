"""Bytes per global lisp definition in an .mmb `Lisp` table (format: mm0-rs/mmb-lisp.md).

Usage: python3 -I lispsize.py FILE.mmb [TOP]
"""
import struct
import sys
from collections import Counter

sys.setrecursionlimit(1000000)


class R:
    def __init__(self, b, p):
        self.b, self.p, self.heap = b, p, []

    def cmd(self):
        x = self.b[self.p]
        n = (0, 1, 2, 4)[x >> 6]
        d = int.from_bytes(self.b[self.p + 1:self.p + 1 + n], 'little')
        self.p += 1 + n
        return x & 0x3f, d

    def peek(self):
        return self.b[self.p] & 0x3f

    def u32(self):
        self.p += 4

    def u8(self):
        v = self.b[self.p]
        self.p += 1
        return v

    def cstr(self):
        e = self.b.index(b'\0', self.p)
        s = self.b[self.p:e].decode(errors='replace')
        self.p = e + 1
        return s

    def leb(self):
        while self.b[self.p] & 0x80:
            self.p += 1
        self.p += 1

    def seq(self):
        while self.peek() != 0:
            self.value()
        self.p += 1

    depth = 0
    big = []

    def value(self):
        p0 = self.p
        self.depth += 1
        try:
            return self.value1()
        finally:
            self.depth -= 1
            if self.p - p0 > 20_000_000 and self.depth < 60:
                self.big.append((self.depth, self.b[p0] & 0x3f, self.p - p0, p0, len(self.heap)))

    def value1(self):
        c, d = self.cmd()
        if c == 0x13:
            return self.heap[d]
        if c in (1, 2, 3, 9, 10, 0x1B):
            return None
        if c == 4:
            s = self.cstr()
            self.heap.append(s)
            return s
        if c == 5:
            s = self.b[self.p:self.p + d].decode(errors='replace')
            self.p += d
            self.heap.append(s)
            return s
        if c == 6:
            self.cstr()
        elif c == 7:
            self.p += d
        elif c == 8:
            self.leb()
            return None
        elif c in (0x0B, 0x0D, 0x0F):
            self.seq()
            return None
        elif c in (0x0C, 0x0E):
            self.seq()
        elif c == 0x10:
            self.u32(); self.u32(); self.value()
        elif c == 0x11:
            self.value(); self.value()
            return None
        elif c == 0x12:
            self.value()
        elif c == 0x14:
            self.heap.append(None)
            self.value()
            return None
        elif c == 0x16:
            self.seq(); self.value()
            if d & 1:
                self.u32(); self.u32(); self.value()
            self.value()
            return None
        elif c == 0x17:
            if d == 2 or d == 3:
                self.value()
            elif d == 4:
                self.p += 4;
                n, k = 0, 0
                while True:
                    x = self.u8(); n |= (x & 0x7f) << k; k += 7
                    if not x & 0x80:
                        break
                self.p += n
            return None
        elif c == 0x18:
            self.u8(); self.u8()
            self.code()
        elif c == 0x19:
            t = self.u8()
            if t in (2, 3):
                self.value()
            return None
        elif c == 0x1A:
            self.value()
            return None
        else:
            raise ValueError(f'bad value cmd {c:#x} at {self.p}')
        self.heap.append(None)
        return None

    def code(self):
        while True:
            c, d = self.cmd()
            if c == 0:
                return
            if c <= 0x1C:
                continue
            if c in (0x1D, 0x1E, 0x1F, 0x20, 0x21, 0x22, 0x23, 0x24, 0x27):
                self.value()
            elif c in (0x25, 0x26, 0x29, 0x2A, 0x2B):
                self.value(); self.value()
            elif c == 0x28:
                self.value(); self.value(); self.value()
            elif c in (0x2C, 0x2D):
                self.u8()
                self.value(); self.value()
            elif c == 0x2E:
                self.value(); self.u8(); self.u8()
            elif c == 0x2F:
                self.leb(); self.leb()
            elif c == 0x30:
                self.leb()
            elif c == 0x31:
                self.leb()
            elif c == 0x32:
                pass
            elif c == 0x33:
                self.value(); self.value()
            else:
                raise ValueError(f'bad ir cmd {c:#x} at {self.p}')


def main():
    b = open(sys.argv[1], 'rb').read()
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    p_index = struct.unpack_from('<Q', b, 32)[0]
    n = struct.unpack_from('<Q', b, p_index)[0]
    lp = None
    for i in range(n):
        ty, _, ptr = struct.unpack_from('<4sIQ', b, p_index + 8 + 16 * i)
        if ty == b'Lisp':
            lp = ptr
    r = R(b, lp)
    sizes, cnt, mx = Counter(), Counter(), Counter()
    decl = 0
    while True:
        c = r.peek()
        p0 = r.p
        if c == 0:
            break
        if c == 0x1C:
            r.cmd(); r.value(); decl += r.p - p0
        elif c == 0x1D:
            r.cmd(); r.value(); r.value(); r.value(); decl += r.p - p0
        elif c == 0x1E:
            r.cmd(); decl += r.p - p0
        elif c == 0x1F:
            _, k = r.cmd(); r.value(); r.value()
            for _ in range(4 * k):
                r.leb()
            decl += r.p - p0
        else:
            name = r.value()
            r.u32(); r.u32()
            r.value(); r.value(); r.value(); r.value()
            k = name if isinstance(name, str) else '?'
            sizes[k] += r.p - p0
            cnt[k] += 1
            mx[k] = max(mx[k], r.p - p0)
            if r.p - p0 > 10_000_000 and len(sys.argv) > 3:
                print('global', name, r.p - p0, 'at', p0)
                for x in sorted(r.big):
                    print('  depth %d cmd %#x size %d at %d heap %d' % x)
                r.big.clear()
    print(f'lisp table {r.p - lp} B, decl metadata {decl} B, {len(sizes)} globals')
    for k, s in sizes.most_common(top):
        print(f"{s:>12} {cnt[k]:>6} {mx[k]:>12} {k}")


if __name__ == '__main__':
    main()
