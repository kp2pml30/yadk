import unittest
from transport import parse, source, roots

class TestExport(unittest.TestCase):
    def test_source_apps(self):
        decls = source(['addass','addb00'])
        self.assertEqual(decls['addass'][3][1][0], 'ind')
        self.assertIn('add4', roots(decls['addb00'][3][1]))

    def test_partial(self):
        with self.assertRaises(ValueError): parse('(a) garbage')
