"""Run with python3 -B check.py; YA_LISP can select a built interpreter."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ELAB = Path(os.environ.get('YA_ELAB_SRC', ROOT / 'ya-elab'))
BASE = """(sort prop provable)
(term p () (prop ()))
(term q () (prop ()))
(axiom id () ((p)) (p))
"""


class ProofTests(unittest.TestCase):
	@classmethod
	def setUpClass(cls):
		cls.tmp = tempfile.TemporaryDirectory()
		cls.addClassCleanup(cls.tmp.cleanup)
		cls.dir = Path(cls.tmp.name)
		cls.lisp = os.environ.get('YA_LISP') or (
			subprocess.check_output(
				['nix', 'build', '--no-link', '--print-out-paths', '.#ya-lisp'],
				cwd=ROOT,
				text=True,
			).strip()
			+ '/bin/ya-lisp'
		)

	def convert(self, text, error=None):
		src, dst = self.dir / 'in.mmu', self.dir / 'out.mmb'
		src.write_text(text)
		proc = subprocess.run(
			[self.lisp, ELAB / 'mmu-mmb.scm', src, dst],
			check=False,
			capture_output=True,
			text=True,
			env={
				**os.environ,
				'YA_LISP_CACHE': os.environ.get('YA_LISP_CACHE', str(self.dir / 'proof')),
			},
		)
		self.assertEqual(proc.returncode, int(error is not None), proc.stderr)
		if error is not None:
			self.assertIn(error, proc.stderr)
		else:
			return dst.read_bytes()

	def test_hypothesis_count(self):
		def theorem(body):
			return BASE + f'(theorem t () ((h (p))) (p) () {body})'

		self.convert(theorem('(id () (id () h))'))
		for bad in ['(id ())', '(id () h (id ()))']:
			with self.subTest(bad=bad):
				self.convert(theorem(bad), 't: wrong number of hypotheses: id')


if __name__ == '__main__':
	unittest.main()
