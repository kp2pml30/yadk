"""Exercise the backend proof and interface closure on isolated outputs."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import stagebe


class BackendStageTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=stagebe.HERE, prefix='c-stage-')
        self.addCleanup(tmp.cleanup)
        self.here = Path(tmp.name)
        self.work = self.here / 'producers'
        self.producer = self.work / 'R3.4a'
        self.producer.mkdir(parents=True)
        shared_dir = self.here / 'stage/R0.2b'
        shared_dir.mkdir(parents=True)
        self.shared = set()
        (self.here / 'backend').mkdir()
        for ext in ('mm0', 'mm1'):
            name = f'shared.{ext}'
            self.shared.add(shared_dir / name)
            (shared_dir / name).touch()
            (self.producer / f'frame.{ext}').write_text(f'import "../R2.3.2b/lib/{name}";\n')
            (self.here / f'backend/override.{ext}').write_text(f'import "../stagebe/R3.4a/frame.{ext}";\n')
            (self.here / f'p4frame.{ext}').write_text(f'import "backend/override.{ext}"; -- legal comment\n')
        p = patch.object(stagebe, 'ROOTS', ('R3.4a/frame',))
        p.start()
        self.addCleanup(p.stop)
        self.snapshot(repin=True)

    def snapshot(self, repin=False):
        return stagebe.snapshot(self.here, self.work, self.shared, repin)

    def audit(self, ext):
        stagebe.audit(self.here, self.shared, self.snapshot(), [f'p4frame.{ext}'])

    def test_shared_core(self):
        for ext in ('mm0', 'mm1'):
            self.assertEqual((self.here / f'stagebe/R3.4a/frame.{ext}').read_text(),
                             f'import "../../stage/R0.2b/shared.{ext}";\n')
            self.audit(ext)

    def test_transitive_escape(self):
        for ext in ('mm0', 'mm1'):
            (self.here / f'backend/override.{ext}').write_text(f'  import "../rogue.{ext}";\n')
            (self.here / f'rogue.{ext}').touch()
            with self.assertRaisesRegex(ValueError, 'unapproved import'):
                self.audit(ext)

    def test_no_repair(self):
        file = self.here / 'stagebe/R3.4a/frame.mm0'
        file.write_text('stale')
        with self.assertRaisesRegex(ValueError, 'stale'):
            self.snapshot()
        self.assertEqual(file.read_text(), 'stale')

    def test_unsupported_producer_import(self):
        (self.producer / 'frame.mm1').write_text('  import (dynamic);\n')
        with self.assertRaisesRegex(ValueError, 'unsupported import syntax'):
            self.snapshot(repin=True)

    def test_retired(self):
        (self.here / 'stagebe/unused.mm1').touch()
        with self.assertRaisesRegex(ValueError, 'unexpected backend staged'):
            self.snapshot()

    def test_changed_producer(self):
        (self.producer / 'frame.mm1').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'SHA-256 changed'):
            self.snapshot()

    def test_symlink(self):
        file = self.here / 'stagebe/R3.4a/frame.mm1'
        target = self.here / 'alias.mm1'
        target.write_bytes(file.read_bytes())
        file.unlink()
        file.symlink_to(target)
        with self.assertRaisesRegex(ValueError, 'symlink'):
            self.snapshot()


if __name__ == '__main__':
    unittest.main()
