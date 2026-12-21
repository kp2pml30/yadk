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
		self.library = self.base / 'model'
		self.source.mkdir()
		self.library.mkdir()
		self.proof = self.source / 'main.scm'
		self.model = self.library / 'model.mm0'
		self.model.touch()
		self.tmp = self.base / 'tmp'
		self.root = self.tmp / 'tree' / self.source.relative_to('/')

	def stage(self):
		with contextlib.redirect_stdout(io.StringIO()):
			return prove_tree.resolve(self.proof, self.model, self.tmp, ELAB)

	def test_import_sets(self):
		self.proof.write_text(
			'(import (prefix (rename (except (only (model a) f) g) (f h)) a:))\n'
		)
		(self.library / 'a.scm').write_text(
			'(define-library (model a) (import (model\n b)) (export f))\n'
		)
		(self.library / 'b.scm').write_text('(define-library (model b) (export g))\n')
		entry, base, roots = self.stage()
		self.assertEqual(
			(entry, base, roots),
			(self.proof, self.source, [self.source, self.base]),
		)
		self.assertFalse(self.tmp.exists())
		(self.source / 'model').mkdir()
		with self.assertRaisesRegex(ValueError, 'collision'):
			self.stage()

	def test_roots(self):
		self.tmp.mkdir()
		for name, other in ('model/a', 'logic nat b'), ('logic/nat/b', 'model a'):
			self.proof = self.base / f'{name}.scm'
			self.proof.parent.mkdir(parents=True, exist_ok=True)
			words = name.replace('/', ' ')
			self.proof.write_text(
				f'(define-library ({words}) (import ({other})) (export F))\n'
			)
			entry, base, roots = self.stage()
			self.assertEqual((base, roots), (self.base, [self.base]))
			self.assertIn(f'(only ({words}) F)', entry.read_text())
			self.assertIn('(proof-file "model/model.mm0")', entry.read_text())

	def test_invalid_utf8_import(self):
		self.proof.write_text('(import (α))\n')
		(self.base / 'α.scm').write_bytes(b'(import (model forbidden)) ; \xff\n')
		with self.assertRaises(subprocess.CalledProcessError):
			self.stage()

	def test_namespace_collision(self):
		(self.source / 'model').mkdir()
		for base in (self.base, self.source):
			(base / 'model/a.scm').write_text('(define-library (model a) (export f))\n')
		self.proof.write_text('(import (model a))\n')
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
