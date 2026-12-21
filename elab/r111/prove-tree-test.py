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
		self.source = self.base / 'elab'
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
			(entry, base, roots),
			(self.proof, self.source, [self.source, self.work, self.base]),
		)
		self.assertFalse(self.tmp.exists())
		(self.source / 'app').mkdir()
		with self.assertRaisesRegex(ValueError, 'collision'):
			self.stage()

	def test_roots(self):
		self.tmp.mkdir()
		for root, name, other in (
			(self.work, 'app/a', 'logic nat b'),
			(self.base, 'logic/nat/b', 'app a'),
		):
			self.proof = root / f'{name}.scm'
			self.proof.parent.mkdir(parents=True)
			words = name.replace('/', ' ')
			self.proof.write_text(
				f'(define-library ({words}) (import ({other})) (export F))\n'
			)
		entry, base, roots = self.stage()
		self.assertEqual((base, roots), (self.base, [self.base, self.work]))
		self.assertIn('(only (logic nat b) F)', entry.read_text())
		self.assertIn('(proof-file "work/model.mm0")', entry.read_text())
		self.proof = self.work / 'app/a.scm'
		entry, base, roots = self.stage()
		self.assertEqual((base, roots), (self.work, [self.work, self.base]))
		self.assertIn('(only (app a) F)', entry.read_text())
		(self.work / 'logic').mkdir()
		with self.assertRaisesRegex(ValueError, 'collision'):
			self.stage()

	def test_invalid_utf8_import(self):
		self.proof.write_text('(import (α))\n')
		(self.work / 'α.scm').write_bytes(b'(import (app forbidden)) ; \xff\n')
		with self.assertRaises(subprocess.CalledProcessError):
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
		self.proof.write_text('(import (prefix (example sum model) model:))\n')
		(self.base / 'example/sum').mkdir(parents=True)
		(self.base / 'example/sum/model.scm').write_text(
			'(define-library (example sum model) (import (example sum local)) (export))\n'
		)
		(self.base / 'example/sum/local.scm').write_text(
			'(define-library (example sum local) (export))\n'
		)
		with self.assertRaisesRegex(ValueError, 'local.scm.*not tracked'):
			self.stage()
		self.tmp.mkdir()
		seed = self.tmp / 'seed.scm'
		seed.write_text(
			'(import (owl toplevel) (ya sys) (ya cache))\n'
			'(define (main sys) (lets ((fs (sys-fs sys)) (args (cdr (command-line sys)))) '
			'((make-cached (make-cache fs (car args)) "elab/imports" 1 (λ (text) (quote ()))) '
			'(read-file-string fs (cadr args))) 0))\n'
		)
		cache = self.tmp / 'cache'
		subprocess.run(
			['ya-elab', seed, cache, self.base / 'example/sum/model.scm'], check=True
		)
		with self.assertRaisesRegex(ValueError, 'local.scm.*not tracked'):
			prove_tree.resolve(self.proof, self.model, self.tmp, ELAB, str(cache))
		check = subprocess.run(
			[
				'bash',
				ELAB / 'libraries.sh',
				self.base,
				self.tmp,
				'--root',
				'example/sum/model',
			],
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
