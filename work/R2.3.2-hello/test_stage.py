from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

import stage


class StageTests(TestCase):
    def test_rejects_unpinned_proof_file(self):
        with TemporaryDirectory(dir=stage.HERE) as tmp, patch.object(stage, 'OUT', Path(tmp)):
            (stage.OUT / 'stray.mm1').touch()
            with self.assertRaisesRegex(ValueError, 'Unpinned'):
                stage.stage()

    def test_rejects_input_drift_before_publish(self):
        files, inputs = stage.closure()
        inputs[next(iter(inputs))] = '0' * 64
        with TemporaryDirectory(dir=stage.HERE) as tmp, patch.object(stage, 'OUT', Path(tmp)):
            with patch.object(stage, 'closure', return_value=(files, inputs)):
                with self.assertRaisesRegex(ValueError, 'Producer input'):
                    stage.stage()
            self.assertEqual(list(stage.OUT.iterdir()), [])

    def test_verify_uses_snapshot_and_rejects_byte_drift(self):
        with TemporaryDirectory(dir=stage.HERE) as tmp, patch.object(stage, 'OUT', Path(tmp)), redirect_stdout(StringIO()):
            stage.stage()
            with patch.object(stage, 'closure', side_effect=AssertionError('Must not consult producers')):
                stage.verify()
                (stage.OUT / 'R2.4.1/sys/event.mm1').write_bytes(b'changed')
                with self.assertRaisesRegex(ValueError, 'Snapshot'):
                    stage.verify()

    def test_exact_replay_repairs_stale_bytes(self):
        with TemporaryDirectory(dir=stage.HERE) as tmp, patch.object(stage, 'OUT', Path(tmp)), redirect_stdout(StringIO()):
            stage.stage()
            path = stage.OUT / 'R2.4.1/sys/write.mm0'
            path.write_bytes(b'changed')
            stage.stage()
            self.assertEqual(path.read_bytes(), (stage.WORK / 'R2.4.1/sys/write.mm0').read_bytes())


if __name__ == '__main__':
    main()
