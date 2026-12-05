from pathlib import Path
import unittest
from signature import capture, translate


class Signature(unittest.TestCase):
    def test_opaque_and_coercion(self):
        ds = capture()
        out = translate(ds)
        self.assertIn('paDiv', out)
        self.assertIn('paPset', out)
        self.assertIn('paNs', out)
        self.assertNotIn('axiom ', out)
        self.assertNotIn('term ', out)
        self.assertEqual(len(ds), 170)
