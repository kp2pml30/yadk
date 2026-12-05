import re
import unittest
from pathlib import Path

D = Path(__file__).resolve().parent


class Domain(unittest.TestCase):
    def test_full_signature(self):
        log = (D.parent/'signature/capture.log').read_text()
        names = set(re.findall(r'^info: \(def (\w+) \([^\n]*?\) \(nat \(', log, re.M))
        spec = (D/'domain.mm0').read_text()
        self.assertEqual(len(names), 86)
        self.assertEqual(names, set(re.findall(r'^theorem dom_(\w+) ', spec, re.M)))
        sbn = next(s for s in spec.splitlines() if s.startswith('theorem dom_sbn '))
        self.assertIn('G -> pAll v1 (pNat v2)', sbn)
        self.assertNotIn('G -> pNat v1', sbn)
        rlam = next(s for s in spec.splitlines() if s.startswith('theorem dom_rlam '))
        self.assertIn('G -> pAll v0 (pNat v2)', rlam)


if __name__ == '__main__':
    unittest.main()
