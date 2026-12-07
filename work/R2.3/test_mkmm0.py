from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class Mkmm0Test(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.src = Path(tmp.name) / 'unit.mm1'
        self.out = self.src.with_suffix('.mm0')

    def generate(self, text):
        self.src.write_text(text)
        return subprocess.run([sys.executable, Path(__file__).with_name('mkmm0.py'),
                               self.src, self.out], capture_output=True, text=True)

    def test_public_docs(self):
        docs = '--| first\n--|\n  --| last\n'
        result = self.generate('-- dependency\nimport "lib.mm1";\n' + docs +
                               'def d: wff = $ T $;\n--| private\ntheorem hidden: $ T $ = p;\n' +
                               docs + 'pub theorem visible: $ T $ = p;\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.out.read_text(), 'import "lib.mm0";\n' + docs +
                         'def d: wff = $ T $;\n' + docs + 'theorem visible: $ T $;\n')

    def test_doc_gap(self):
        result = self.generate('--| first\n--| last\n\n-- note\ndef d: wff = $ T $;\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.out.read_text(), '--| first\n--| last\ndef d: wff = $ T $;\n')

    def test_trailing_import_doc(self):
        result = self.generate('import "a.mm1"; --| dependency\nimport "b.mm1";\n')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(f'{self.src}:1:', result.stderr)

    def test_literal_doc_marker(self):
        result = self.generate('do "text\n--| not documentation\nimport";\n'
                               '-- ordinary comment mentioning --|\nimport "lib.mm1";\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.out.read_text(), 'import "lib.mm0";\n')

    def test_import_docs(self):
        for gap in ('', '\n  -- ordinary comment\n  '):
            with self.subTest(gap=gap):
                self.out.write_text('untouched')
                result = self.generate('-- header\n--| dependency\n' + gap + 'import "lib.mm1";\n')
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f'{self.src}:2:', result.stderr)
                self.assertIn('import', result.stderr)
                self.assertEqual(self.out.read_text(), 'untouched')


if __name__ == '__main__':
    unittest.main()
