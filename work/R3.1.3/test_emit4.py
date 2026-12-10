"""Exercise the packed reference emitter independently of the MM1 slot proofs."""
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

import emit4


def program(ops):
    body = ('exit', 0)
    for kind, descriptor, args in reversed(ops):
        body = kind, descriptor, args, body
    return [('mz', [], body), ('ws_xRet', ['word1'], ('exit', 0))]


class PackedEmitter(unittest.TestCase):
    def test_extent(self):
        blocks = program([('op', ('c1', 1), [])])
        image, _ = emit4.image(blocks, {}, 0)
        packed, _ = emit4.image(blocks, {}, 0, [(7, 0, b''), (2, 3, b'abc'), (9, 1, b'd')])
        self.assertEqual(packed[:96], image[:96])
        self.assertEqual(struct.unpack_from('<QQ', packed, 96), (len(packed), len(packed)))
        self.assertEqual(packed[112:], image[112:] + b'abcd')
        for heaps in ([(0, 1, b'')], [(0, 0, b''), (0, 0, b'')], [(0, -1, b'')]):
            with self.subTest(heaps=heaps), self.assertRaises(ValueError):
                emit4.image(blocks, {}, 0, heaps)
        self.assertEqual(emit4.heap_end(2**31 - 2, [1]), 2**31 - 1)
        with self.assertRaises(ValueError):
            emit4.heap_end(2**31 - 2, [2])

    def test_byte_slots(self):
        def run(index, store):
            # Address and payload differ. Truncate 0x201 after decoding its high half.
            ops = [('op', ('mem', 2), []), ('op', ('c64', index), []),
                   ('op', ('c64', 0x201 << 32), []), ('op', ('shr32',), [0]),
                   ('op', ('trunc8',), [0])]
            if store:
                ops += [('eff', ('store8',), [4, 3, 0])]
            ops += [('op', ('load8',), [4, 3]), ('op', ('zext8',), [0]),
                    ('op', ('shl32',), [0]), ('op', ('c64', (1 if store else 255) << 32), []),
                    ('op', ('eq',), [1, 0])]
            image, _ = emit4.image(program(ops), {}, 0, [(7, 2, b'xy'), (2, 3, b'\x77\x88\xff')])
            with tempfile.TemporaryDirectory(dir='build') as d:
                exe = Path(d, 'byte-test')
                exe.write_bytes(image)
                exe.chmod(0o700)
                return subprocess.run([exe.resolve()], capture_output=True, timeout=2).returncode

        for store in (True, False):
            with self.subTest(store=store):
                self.assertEqual(run(2, store), 1)
                for index in (3, 1 << 32, (1 << 64) - 1):
                    self.assertEqual(run(index, store), -11)


if __name__ == '__main__':
    unittest.main()
