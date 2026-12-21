import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CORPUS = Path(__file__).resolve().parent
WORK = CORPUS.parents[1] / 'work'


class FrontendControls(unittest.TestCase):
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
					WORK.parent,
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
