"""Replay staging against isolated destinations; never corrupt the checkout to test the gate."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import stage
import stagefe


class StagingTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=stagefe.HERE, prefix='c-stage-')
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ('fe', 'fg', 'yair'):
            shutil.copytree(stagefe.HERE / name, self.root / name)
        for name in ('stage.sha256', 'stagefe.sha256'):
            shutil.copyfile(stagefe.HERE / name, self.root / name)
        for ext in ('mm0', 'mm1'):
            (self.root / f'p3.{ext}').write_text(f'import "fg/top.{ext}";\n')
        for mod in (stage, stagefe):
            p = patch.object(mod, 'HERE', self.root)
            p.start()
            self.addCleanup(p.stop)
        self.replay()

    def replay(self):
        stagefe.main()

    def test_no_repair(self):
        for name in ('R0.2b/basis/set.mm0', 'R3.1.2/fg/ty.mm1'):
            with self.subTest(name=name):
                file = self.root / 'stage' / name
                good = file.read_bytes()
                file.write_bytes(b'stale')
                with self.assertRaisesRegex(ValueError, 'stale'):
                    self.replay()
                self.assertEqual(file.read_bytes(), b'stale')
                file.write_bytes(good)

    def test_retired_output(self):
        (self.root / 'stage/retired.mm1').touch()
        with self.assertRaisesRegex(ValueError, 'unexpected staged'):
            self.replay()

    def test_import_comments(self):
        for ext in ('mm1', 'mm0'):
            (self.root / f'p3.{ext}').write_text(f'import "fg/top.{ext}"; -- keep this import\n')
        self.replay()

    def test_transitive_import(self):
        for ext in ('mm1', 'mm0'):
            with self.subTest(ext=ext):
                file = self.root / f'fg/top.{ext}'
                good = file.read_bytes()
                (self.root / f'escaped.{ext}').touch()
                file.write_text(f'  import "../escaped.{ext}";\n')
                with self.assertRaisesRegex(ValueError, 'unapproved import'):
                    self.replay()
                file.write_bytes(good)


if __name__ == '__main__':
    unittest.main()
