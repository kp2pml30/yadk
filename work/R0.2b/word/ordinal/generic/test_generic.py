from pathlib import Path
import subprocess
import tempfile
import unittest
from checksum import generate, HERE
from bench import BIN
from wrap import wrap

class Generic(unittest.TestCase):
    def test_boundary_kernels(self):
        for op in ('add','mul'):
            with tempfile.TemporaryDirectory(dir=HERE) as tmp:
                d=Path(tmp);pairs=[(0,0),(1,0),(0,7),(1,7),(7,7),(3,6)]
                generate(d,op,pairs,width=3);wrap(d,op,pairs,width=3)
                subprocess.run([BIN/'mm0-rs','compile','-W','-s',d/'final.mm1',d/'final.mmb'],check=True)
                subprocess.run([BIN/'mm0-rs','join',d/'final.mm0',d/'flat.mm0'],check=True)
                with (d/'flat.mm0').open('rb') as spec: subprocess.run([BIN/'mm0-c',d/'final.mmb'],stdin=spec,check=True)
