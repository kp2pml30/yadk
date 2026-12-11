import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CORPUS = Path(__file__).resolve().parent
WORK = CORPUS.parents[1] / 'work'


class FrontendControls(unittest.TestCase):
	def test_stage_manifest_detects_drift(self):
		with tempfile.TemporaryDirectory() as tmp:
			root = Path(tmp)
			stage = root / 'stage'
			stage.mkdir()
			f = stage / 'unit.mm1'
			f.touch()
			(root / 'stage-mm1.sha256').write_text(
				'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  stage/unit.mm1\n'
			)
			cmd = [
				sys.executable,
				'-IB',
				CORPUS / 'controls.py',
				'legacy',
				CORPUS / 'R3.1.1.controls',
				root,
			]
			subprocess.run(cmd, capture_output=True, check=True)
			for change in ('edit', 'missing', 'additional'):
				with self.subTest(change=change):
					if change == 'edit':
						f.write_bytes(b'-- changed')
					elif change == 'missing':
						f.unlink()
					else:
						f.touch()
						(stage / 'extra.mm1').touch()
					r = subprocess.run(cmd, capture_output=True, text=True, check=False)
					self.assertNotEqual(r.returncode, 0)
					self.assertIn('stage/', r.stderr)

	def test_joined_template_audit(self):
		with tempfile.TemporaryDirectory() as tmp:
			joined = Path(tmp) / 'joined.mm0'
			for task in ('R3.1.1', 'R3.1.2', 'R3.1.2-instance'):
				owner = task.split('-')[0]
				controls = CORPUS / f'{task}.controls'
				self.assertIn('joined', json.loads(controls.read_text())['audit'])
				cmd = [
					sys.executable,
					'-IB',
					CORPUS / 'controls.py',
					'audit-joined',
					controls,
					WORK,
					joined,
					owner,
				]
				spec = (WORK / owner / 'fe/defs.mm0').read_text()
				joined.write_text(spec)
				subprocess.run(cmd, check=True, capture_output=True)
				# Keep the definition well-formed but index the wrong SSA variable
				start = spec.index('def fe_tCall ')
				idx = spec.index('ir_n1', start, spec.index('$;', start))
				joined.write_text(spec[:idx] + 'ir_n2' + spec[idx + 5 :])
				r = subprocess.run(cmd, check=False, capture_output=True, text=True)
				self.assertNotEqual(r.returncode, 0)
				self.assertIn('fe_tCall', r.stderr)


if __name__ == '__main__':
	unittest.main()
