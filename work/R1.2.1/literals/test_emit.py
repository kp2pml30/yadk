import unittest
from emit import balanced, term, depth, num, sample, literal
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, STDOUT

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[2] / 'tools/bin'
KERNEL = TOOLS / 'mm0-c'
COMPILER = TOOLS / 'mm0-rs'


def check(*args, **options):
    p = run(args, stdout=PIPE, stderr=STDOUT, **options)
    if p.returncode:
        raise AssertionError(p.stdout.decode(errors='replace'))


class LiteralTests(unittest.TestCase):
    def test_shape(self):
        for n in (0, 1, 2, 3, 5, 12, 127, 256, 257):
            data = bytes(i % 256 for i in range(n))
            t = balanced(data)
            self.assertEqual(t.data, data)
            self.assertEqual(depth(t), (max(1, n) - 1).bit_length())
            self.assertEqual(term(t).count('bytes_one'), n)
        self.assertEqual(term(balanced(b'')), 'bytes_empty')
        self.assertEqual(term(balanced(bytes([255]))), f'(bytes_one {num(255)})')

    def test_frozen(self):
        for output, ext in zip(sample(), ('mm0', 'mm1')):
            self.assertEqual(output, (HERE / f'sample.{ext}').read_text())

    def test_kernel(self):
        with TemporaryDirectory(dir=HERE) as directory:
            tmp = Path(directory)
            for data in [b'', b'\x00', b'\xff', bytes.fromhex('ff000d80ff')]:
                for output, ext in zip(literal('testlit', data), ('mm0', 'mm1')):
                    (tmp / f'input.{ext}').write_text(output.replace('import "', 'import "../'))
                check(COMPILER, 'compile', '-W', tmp/'input.mm1', tmp/'input.mmb')
                check(COMPILER, 'join', tmp/'input.mm0', tmp/'flat.mm0')
                check(KERNEL, tmp/'input.mmb', input=(tmp/'flat.mm0').read_bytes())
            check(COMPILER, 'compile', '-W', HERE/'sample.mm1', tmp/'sample.mmb')
            check(COMPILER, 'join', HERE/'checked.mm0', tmp/'flat.mm0')
            good = (tmp/'flat.mm0').read_text()
            check(KERNEL, tmp/'sample.mmb', input=good.encode())
            for name, start, wrong in [('lit_image_at4', num(4), num(3)),
                                       ('lit_changed_at0', num(72), num(104))]:
                before, rest = good.split(f'theorem {name} ', 1)
                goal, after = rest.split(';', 1)
                self.assertIn(start, goal)
                bad = f'{before}theorem {name} {goal.replace(start, wrong, 1)};{after}'
                self.assertEqual(run([KERNEL, tmp/'sample.mmb'], input=bad.encode(),
                                     stdout=PIPE, stderr=STDOUT).returncode, 255)


if __name__ == '__main__':
    unittest.main()
