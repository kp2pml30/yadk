"""Regress MMU chunk boundaries independently of the CLI's normal 8 MiB read size."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ELAB = Path(os.environ.get('YA_ELAB_SRC', HERE.parents[1]))
HEADER = b'(theorem t ()\n  ((hypothesis (p)))\n  (p)\n'


class ChunkTests(unittest.TestCase):
	@classmethod
	def setUpClass(cls):
		cls.tmp = tempfile.TemporaryDirectory()
		cls.addClassCleanup(cls.tmp.cleanup)
		cls.dir = Path(cls.tmp.name)
		for lib in ['mm0', 'out']:
			(cls.dir / lib).symlink_to(ELAB / lib)
		shutil.copyfile(HERE / 'read.scm', cls.dir / 'read.scm')
		cls.lisp = os.environ.get('YA_LISP') or (
			subprocess.check_output(
				['nix', 'build', '--no-link', '--print-out-paths', '.#ya-lisp'],
				cwd=HERE,
				text=True,
			).strip()
			+ '/bin/ya-lisp'
		)

	def check_chunks(self, chunks, expected, error=None):
		files = []
		for i, chunk in enumerate(chunks):
			path = self.dir / f'{i}.mmu'
			path.write_bytes(chunk)
			files.append(path)
		out = self.dir / 'out.mmu'
		r = subprocess.run(
			[self.lisp, self.dir / 'read.scm', out, *files],
			capture_output=True,
			check=False,
			text=True,
			env={
				**os.environ,
				'YA_LISP_CACHE': os.environ.get('YA_LISP_CACHE', str(self.dir / 'proof')),
			},
		)
		self.assertEqual(r.returncode, int(error is not None), r.stderr)
		if error:
			self.assertIn(error, r.stderr)
		else:
			self.assertEqual(out.read_bytes(), expected)

	def test_blank_inside_declaration(self):
		self.check_chunks(
			[HEADER.replace(b'  ((hypothesis', b'\n((hypothesis') + b'() hypothesis)'],
			HEADER + b'() hypothesis)\n\n',
		)

	def test_split_tokens_and_comments(self):
		proof = b'() -- )) ignored\nhypothesis -- (\n'
		whole = HEADER + proof + b')\n\n'
		self.check_chunks([bytes([c]) for c in whole], whole)
		self.check_chunks([whole[:7], b'', whole[7:-9], whole[-9:]], whole)

	def test_empty_and_unclosed(self):
		self.check_chunks([], b'')
		self.check_chunks([b''], b'')
		self.check_chunks(
			[HEADER, b'() (open', b' -- not a close )'], None, 'a declaration is not closed'
		)

	def test_oversize_identifier(self):
		self.check_chunks(
			[b'(sort ', b'x' * (16 * 1024**2), b')'], None, 'identifier too long'
		)

	def test_large_frozen_proof(self):
		proof = b'() --' + b'.' * (16 * 1024**2) + b'\nhypothesis)\n\n'
		self.check_chunks([HEADER + proof], HEADER + proof)


if __name__ == '__main__':
	unittest.main()
