import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE.parents[3] / 'tools/bin'

class Checked(unittest.TestCase):
    def test_natural_witness(self):
        from ordgen import generate
        from witness import witness
        with tempfile.TemporaryDirectory(dir=HERE) as tmp:
            d = Path(tmp)
            generate(d, 'mul', [(15,15)], 4)
            witness(d,'mul',[(15,15)],4)
            subprocess.run([BIN/'mm0-rs','compile','-W','-s',d/'nat.mm1',d/'nat.mmb'], check=True)
            subprocess.run([BIN/'mm0-rs','join',d/'nat.mm0',d/'nat.flat.mm0'], check=True)
            with (d/'nat.flat.mm0').open() as f:
                subprocess.run([BIN/'mm0-c',d/'nat.mmb'],stdin=f,check=True)

    def test_closed(self):
        from ordgen import generate
        for op in ('add', 'mul'):
            with tempfile.TemporaryDirectory(dir=HERE) as tmp:
                d = Path(tmp)
                generate(d, op, [(0,0), (1,1), (15,15), (10,13)], 4)
                subprocess.run([BIN/'mm0-rs','compile','-W','-s',d/'o.mm1',d/'o.mmb'], check=True)
                subprocess.run([BIN/'mm0-rs','join',d/'o.mm0',d/'flat.mm0'], check=True)
                with (d/'flat.mm0').open() as f:
                    subprocess.run([BIN/'mm0-c',d/'o.mmb'],stdin=f,check=True)
