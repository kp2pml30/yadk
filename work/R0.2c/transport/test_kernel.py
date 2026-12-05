import unittest
import subprocess
from transport import D,MM

class TestKernel(unittest.TestCase):
    def test_cancel(self):
        from replay import cancel
        cancel()
        subprocess.run([MM,'compile','-W','-s',D/'cancel.mm1',D/'cancel.mmb'],check=True)

    def test_ring(self):
        from replay import generate
        generate()
        subprocess.run([MM,'compile','-W','-s',D/'ring.mm1',D/'ring.mmb'],check=True)

    def test_logic(self):
        subprocess.run([MM,'compile','-W','-s',D/'class.mm1',D/'class.mmb'],check=True)
