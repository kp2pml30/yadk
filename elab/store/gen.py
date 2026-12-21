#!/usr/bin/env python3
"""
Write the OF4.1 workload of owl/prototype as env.sexp: axioms, definitions and goals.

usage: gen.py N_GOALS OUT_FILE. The generator, seed and order of random draws are the prototype's,
so the first N goals are those of its N-goal runs.
"""

import random
import sys

# name, vars, hyps, conclusion
AXIOMS = [
	('ax_mp', 'a b', ['a', '(im a b)'], 'b'),
	('pZeroNat', '', [], '(pNat mz)'),
	('gd0', 'a', [], '(im (pNat a) (pNat (Tb0 a)))'),
	('gd1', 'a', [], '(im (pNat a) (pNat (Tb1 a)))'),
	('Teqid', 'a', [], '(eq a a)'),
	('Teqtr', 'a b c', ['(eq a b)', '(eq b c)'], '(eq a c)'),
	('Teqcom', 'a b', ['(eq a b)'], '(eq b a)'),
	('Tb0eq', 'a b', ['(eq a b)'], '(eq (Tb0 a) (Tb0 b))'),
	('Tb1eq', 'a b', ['(eq a b)'], '(eq (Tb1 a) (Tb1 b))'),
	('Tsuceq', 'a b', ['(eq a b)'], '(eq (ms a) (ms b))'),
	('pAddEq', 'a b c d', ['(eq a b)', '(eq c d)'], '(eq (pAdd a c) (pAdd b d))'),
	('pMulEq', 'a b c d', ['(eq a b)', '(eq c d)'], '(eq (pMul a c) (pMul b d))'),
	('Taddeq1', 'a b c', ['(eq a b)'], '(eq (pAdd a c) (pAdd b c))'),
	('Tadd01', 'a', ['(pNat a)'], '(eq (pAdd mz a) a)'),
	('Tadd0', 'a', ['(pNat a)'], '(eq (pAdd a mz) a)'),
	(
		'Taddb00',
		'a b',
		['(pNat a)', '(pNat b)'],
		'(eq (pAdd (Tb0 a) (Tb0 b)) (Tb0 (pAdd a b)))',
	),
	(
		'Taddb01',
		'a b',
		['(pNat a)', '(pNat b)'],
		'(eq (pAdd (Tb0 a) (Tb1 b)) (Tb1 (pAdd a b)))',
	),
	(
		'Taddb10',
		'a b',
		['(pNat a)', '(pNat b)'],
		'(eq (pAdd (Tb1 a) (Tb0 b)) (Tb1 (pAdd a b)))',
	),
	(
		'Taddb11',
		'a b',
		['(pNat a)', '(pNat b)'],
		'(eq (pAdd (Tb1 a) (Tb1 b)) (Tb0 (ms (pAdd a b))))',
	),
	('Tb10', '', [], '(eq (Tb1 mz) (ms mz))'),
	('Tsucb0', 'a', ['(pNat a)'], '(eq (ms (Tb0 a)) (Tb1 a))'),
	('Tsucb1', 'a', ['(pNat a)'], '(eq (ms (Tb1 a)) (Tb0 (ms a)))'),
	('Tmul0', 'a', ['(pNat a)'], '(eq (pMul a mz) mz)'),
	('Tmul01', 'a', ['(pNat a)'], '(eq (pMul mz a) mz)'),
	('Tmul1', 'a', ['(pNat a)'], '(eq (pMul a (Tb1 mz)) a)'),
	('TmulB0', 'a b', ['(pNat a)', '(pNat b)'], '(eq (pMul a (Tb0 b)) (Tb0 (pMul a b)))'),
	(
		'TmulB1',
		'a b',
		['(pNat a)', '(pNat b)'],
		'(eq (pMul a (Tb1 b)) (pAdd (Tb0 (pMul a b)) a))',
	),
]

U_DEFS = [
	('u1', 1),
	('u2', 2),
	('u4', 4),
	('u8', 8),
	('u10', 10),
	('u100', 100),
	('u256', 256),
]
N_K = 24
LIMIT = 1 << 64


def num(v):
	return 'mz' if v == 0 else f'({"Tb1" if v & 1 else "Tb0"} {num(v >> 1)})'


class Gen:
	def __init__(self, seed):
		self.r = random.Random(seed)
		self.vals = dict(U_DEFS)

	def leaf(self, ks):
		c = self.r.random()
		if c < 0.35 or not ks:
			v = self.r.randrange(1, 1 << self.r.choice((4, 8, 16, 24)))
			return num(v), v
		if c < 0.6:
			n = self.r.choice(U_DEFS)[0]
		else:
			n = self.r.choice(ks)
		return n, self.vals[n]

	def expr(self, d, ks):
		while True:
			e, v = self.expr1(d, ks)
			if v < LIMIT:
				return e, v

	def expr1(self, d, ks):
		if d == 0:
			return self.leaf(ks)
		op = self.r.choice(('pAdd', 'pAdd', 'pMul', 'pMul', 'ms', 'dbl', 'poly'))
		a, va = self.expr(d - 1, ks)
		if op in ('ms', 'dbl'):
			return f'({op} {a})', (va + 1 if op == 'ms' else 2 * va)
		b, vb = self.expr(d - 1, ks)
		v = {'pAdd': va + vb, 'pMul': va * vb, 'poly': va * vb + va + 1}[op]
		return f'({op} {a} {b})', v


def main():
	n_goals, out = int(sys.argv[1]), sys.argv[2]
	g = Gen(20261207)
	kdefs = []
	for i in range(N_K):
		e, v = g.expr(2, [])
		kdefs.append((f'k{i}', e))
		g.vals[f'k{i}'] = v
	ks = [k for k, _ in kdefs]
	goals = []
	for i in range(n_goals):
		e, v = g.expr(4, ks)
		goals.append((f't{i}', e, num(v)))
	defs = (
		[(n, '', num(v)) for n, v in U_DEFS]
		+ [('dbl', 'a', '(pAdd a a)'), ('poly', 'a b', '(pAdd (pMul a b) (ms a))')]
		+ [(n, '', e) for n, e in kdefs]
	)

	# 1 datum: (axioms defs goals)
	with open(out, 'w') as f:
		f.write('((\n')
		f.writelines(f' ({n} ({vs}) ({" ".join(hs)}) {c})\n' for n, vs, hs, c in AXIOMS)
		f.write(')\n(\n')
		f.writelines(f' ({n} ({ps}) {b})\n' for n, ps, b in defs)
		f.write(')\n(\n')
		for n, e, v in goals:
			f.write(f' ({n} {e} {v})\n')
		f.write('))\n')


if __name__ == '__main__':
	main()
