import contextlib
import importlib.util
import io
import subprocess
import tempfile
import unittest
from pathlib import Path

ELAB = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('prove_tree', ELAB / 'prove-input.py')
prove_tree = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(prove_tree)


class StagingTest(unittest.TestCase):
	def setUp(self):
		self.temp = tempfile.TemporaryDirectory()
		self.addCleanup(self.temp.cleanup)
		self.base = Path(self.temp.name)
		self.source = self.base / 'ya-elab'
		self.work = self.base / 'work'
		self.source.mkdir()
		self.work.mkdir()
		self.proof = self.source / 'main.scm'
		self.model = self.work / 'model.mm0'
		self.model.touch()
		self.tmp = self.base / 'tmp'
		self.root = self.tmp / 'tree' / self.source.relative_to('/')

	def stage(self):
		with contextlib.redirect_stdout(io.StringIO()):
			return prove_tree.resolve(self.proof, self.model, self.tmp, ELAB)

	def test_import_sets(self):
		self.proof.write_text(
			'(import (prefix (rename (except (only (app a) f) g) (f h)) a:))\n'
		)
		(self.work / 'app').mkdir()
		(self.work / 'app/a.scm').write_text(
			'(define-library (app a) (import (app\n b)) (export f))\n'
		)
		(self.work / 'app/b.scm').write_text('(define-library (app b) (export g))\n')
		entry, base, roots = self.stage()
		self.assertEqual(
			(entry, base, roots), (self.proof, self.source, [self.source, self.work])
		)
		self.assertFalse(self.tmp.exists())
		(self.source / 'app').mkdir()
		with self.assertRaisesRegex(ValueError, 'collision'):
			self.stage()

	def test_namespace_collision(self):
		for base in (self.work, self.source):
			(base / 'app').mkdir()
			(base / 'app/a.scm').write_text('(define-library (app a) (export f))\n')
		self.proof.write_text('(import (app a))\n')
		with self.assertRaisesRegex(ValueError, 'collision'):
			self.stage()

	def test_untracked_import(self):
		# Read the real index for the fixture's tracking policy; never modify it
		gitdir = subprocess.check_output(
			['git', '-C', ELAB, 'rev-parse', '--absolute-git-dir'], text=True
		).strip()
		(self.base / '.git').write_text(f'gitdir: {gitdir}\n')
		self.proof = self.source / 'r111-model.scm'
		self.proof.write_text('(import (prefix (R1.1.1 model) model:))\n')
		(self.work / 'R1.1.1').mkdir()
		(self.work / 'R1.1.1/model.scm').write_text(
			'(define-library (R1.1.1 model) (import (R1.1.1 local)) (export))\n'
		)
		(self.work / 'R1.1.1/local.scm').write_text(
			'(define-library (R1.1.1 local) (export))\n'
		)
		with self.assertRaisesRegex(ValueError, 'local.scm.*not tracked'):
			self.stage()
		self.tmp.mkdir()
		check = subprocess.run(
			['bash', ELAB / 'libraries.sh', self.work, self.tmp, '--root', 'R1.1.1/model'],
			capture_output=True,
			text=True,
			check=False,
		)
		self.assertNotEqual(check.returncode, 0)
		self.assertIn('not tracked', check.stderr)

	def test_runtime_only(self):
		(self.source / 'core').mkdir()
		(self.source / 'core/local.scm').write_text(
			'(define-library (core local) (export f))\n'
		)
		self.proof.write_text('(import (core local))\n')
		with self.assertRaisesRegex(ValueError, 'not a runtime library'):
			self.stage()


if __name__ == '__main__':
	unittest.main()
