import subprocess
import unittest
from pathlib import Path

D = Path(__file__).resolve().parent


class Checks(unittest.TestCase):
    def test_derived_binder_logic(self):
        subprocess.run([D.parents[2]/'tools/bin/mm0-rs', 'compile', '-W','-s',D/'nf.mm1',D/'nf.mmb'],check=True)
