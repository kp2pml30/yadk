"""Run with python3 -B check.py; YA_LISP can select a built interpreter."""

import os
import struct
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

	def test_conversion_endpoints(self):
		base = BASE + '(def d () (prop ()) () (p))\n(def e () (prop ()) () (p))\n'
		base += '(term wrap ((x prop ())) (prop ()))\n'

		def conv(target, source, witness):
			return (
				base + f'(theorem t () ((h {source})) {target} () (:conv {target} {witness} h))'
			)

		unfold = '(:unfold d () () (p))'
		self.convert(conv('(p)', '(p)', '(p)'))
		self.convert(conv('(wrap (d))', '(wrap (p))', f'(wrap {unfold})'))
		self.convert(conv('(p)', '(d)', f'(:sym {unfold})'))
		for target, source, witness in [
			('(p)', '(p)', '(q)'),
			('(p)', '(q)', '(p)'),
			('(e)', '(p)', unfold),
			('(p)', '(e)', f'(:sym {unfold})'),
			('(wrap (e))', '(wrap (p))', f'(wrap {unfold})'),
		]:
			with self.subTest(target=target, source=source, witness=witness):
				self.convert(conv(target, source, witness), 't: conversion endpoint mismatch')

	def test_hash_collision(self):
		args = ' '.join(f'(x{i} prop ())' for i in range(32))
		base = BASE + '(term pair ((a prop ()) (b prop ())) (prop ()))'
		left, right = '(pair x0 x31)', '(pair x1 x0)'
		# Both keys have the same polynomial hash: 31 * 0 + 31 == 31 * 1 + 0
		for source, error in [(left, None), (right, 'conversion endpoint mismatch')]:
			self.convert(
				base + f'(theorem t ({args}) ((h {source})) {left} () (:conv {left} {left} h))',
				error,
			)

	def test_declaration_names(self):
		self.assertEqual(self.convert(BASE), self.convert(BASE + '(sort prop provable)'))
		self.convert(BASE + '(sort prop)', 'prop: sort redeclared')
		for tail in [
			'(local theorem id () ((h (p))) (p) () h)',
			'(term id () (prop ()))',
			'(axiom p () () (p))',
			'(local def q () (prop ()) () (p))',
		]:
			with self.subTest(tail=tail):
				self.convert(BASE + tail, 'declaration name already used')
		self.convert(BASE + '(term prop () (prop ()))')  # separate sort namespace

	def test_dummy_namespace(self):
		self.convert(BASE + '(term f ((_ prop) (_ prop)) (prop ()))')
		self.convert(BASE + '(term f ((_ prop)) (prop (_)))', 'not a bound variable: _')
		for decl in [
			'(def d ((x prop)) (prop (x)) ((x prop)) x)',
			'(theorem t ((x prop)) ((h (p))) (p) ((x prop)) h)',
			'(theorem t () ((h (p))) (p) ((x prop) (x prop)) h)',
		]:
			with self.subTest(decl=decl):
				self.convert(BASE + decl, 'duplicate dummy variable: x')

	def test_active_bound_limit(self):
		base = BASE + '(sort s) (term hide ((v s)) (s ())) (axiom a ((v s)) () (p))'
		for n in [54, 55]:
			args = ' '.join(f'(x{i} s)' for i in range(n))
			for decl in [
				f'(def d ({args}) (s ()) ((z s)) (hide z))',
				f'(theorem t ({args}) () (p) ((z s)) (a (z)))',
			]:
				with self.subTest(n=n, decl=decl):
					self.convert(
						base + decl, 'more than 55 active bound variables' if n == 55 else None
					)
			self.convert(base + f'(theorem t ({args}) ((h (p))) (p) ((z s)) h)')

	def test_theorem_var_names(self):
		blob = self.convert(
			BASE + '(sort s) (axiom a ((v s) (w s)) () (p))'
			'(theorem t ((x s)) () (p) ((z s) (y s) (unused s)) (a (y z)))'
		)

		def u64(pos):
			return struct.unpack_from('<Q', blob, pos)[0]

		index = u64(32)
		entries = dict(
			struct.iter_unpack('<4s4xQ', blob[index + 8 : index + 8 + 16 * u64(index)])
		)
		nterms, nthms = struct.unpack_from('<II', blob, 8)
		names = u64(entries[b'VarN'] + 8 * (nterms + nthms - 1))
		strings = [
			blob[u64(names + i * 8) :].split(b'\0', 1)[0] for i in range(1, u64(names) + 1)
		]
		self.assertEqual(strings, [b'x', b'y', b'z'])

	def test_unfold(self):
		base = BASE + '(def d () (prop ()) () (p))\n'
		for witness, error in [
			('(:unfold p () () (p))', 'not a definition: p'),
			('(:unfold d ((p)) () (p))', 'wrong number of unfold arguments: d'),
			('(:unfold d () x (p))', 'invalid unfold dummy list'),
			('(:unfold d () ((p)) (p))', 'invalid unfold dummy list'),
			('(:unfold d () (extra) (p))', 'wrong number of unfold dummies: d'),
			('(:unfold d () () (q))', 'wrong unfolding of d'),
		]:
			with self.subTest(witness=witness):
				self.convert(
					base + f'(theorem t () ((h (p))) (d) () (:conv (d) {witness} h))', error
				)

		base += '(sort s) (term f ((x s) (y s) (z prop ())) (prop ())) '
		base += '(def e ((z prop ())) (prop ()) ((a s) (b s)) (f a b z)) '
		for dums, error in [
			('(x y)', None),
			('(y x)', 'wrong unfolding of e'),
			('(x x)', 'duplicate unfold dummy'),
			('(x v)', 'not a bound variable of sort s'),
		]:
			with self.subTest(dums=dums):
				t = '(theorem t ((x s) (y s) (v prop ())) ((h (f x y v))) (e v) () '
				self.convert(
					base + t + f'(:conv (e v) (:unfold e (v) {dums} (f x y v)) h))', error
				)

	def test_reference_rejections(self):
		rs = os.environ.get('MM0_RS') or (
			subprocess.check_output(
				['nix', 'build', '--no-link', '--print-out-paths', '.#mm0-rs'],
				cwd=ROOT,
				text=True,
			).strip()
			+ '/bin/mm0-rs'
		)
		src, dst = self.dir / 'reference.mmu', self.dir / 'reference.mmb'
		base = BASE + '(def d () (prop ()) () (p))\n'
		for tail, ours, ref_error in [
			('(theorem t () ((h (p))) (p) () (id () h))', None, None),
			(
				'(local theorem id () ((h (p))) (p) () h)',
				'declaration name already used',
				'redeclared',
			),
			(
				'(theorem t ((x prop)) ((h (p))) (p) ((x prop)) h)',
				'duplicate dummy variable',
				'duplicate variable',
			),
			(
				'(theorem t () ((h (p))) (p) () (:conv (p) (q) h))',
				'conversion endpoint mismatch',
				'Conv proved the wrong thing',
			),
			(
				'(theorem t () ((h (q))) (d) () (:conv (d) (:unfold d () () (q)) h))',
				'wrong unfolding',
				'failed to prove',
			),
			# The reference importer ignores the unfold dummy list, and accepts this surplus hypothesis
			(
				'(theorem t () ((h (p))) (d) () (:conv (d) (:unfold d () (extra) (p)) h))',
				'wrong number of unfold dummies',
				None,
			),
			(
				'(theorem t () ((h (p))) (p) () (id () h (id ())))',
				'wrong number of hypotheses',
				None,
			),
		]:
			with self.subTest(tail=tail):
				self.convert(base + tail, ours)
				src.write_text(base + tail)
				proc = subprocess.run(
					[rs, 'compile', '-q', src, dst], capture_output=True, check=False, text=True
				)
				self.assertEqual(proc.returncode, int(ref_error is not None), proc.stderr)
				if ref_error:
					self.assertIn(ref_error, proc.stdout + proc.stderr)


if __name__ == '__main__':
	unittest.main()
