import unittest
from verify import WORK, basis


class Audit(unittest.TestCase):
    def test_declarations(self):
        text = (WORK / 'basis/set.mm0').read_text()
        for suffix in ['  axiom x: $ T. $;', 'term x: wff;', ' strict sort bad;']:
            self.assertNotEqual(basis(text), basis(text.rstrip() + suffix))
        self.assertEqual(basis(text), basis(text + '\n-- axiom y: $ T. $;\n'))
        self.assertEqual(basis(text), basis(text + '\ndelimiter $ ; $ $ , $;'))
        with self.assertRaises(ValueError):
            basis(text + 'def unknown: wff;')
