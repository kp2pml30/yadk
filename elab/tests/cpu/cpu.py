"""
The backend for the bottom subset (backend/amd64-baseline) against the CPU: programs are run here
by an interpreter that follows model/yair/bottom, and as ELFs, which must write the same octets and end the same way.

- every op at boundary values and at widths 1, 8, 13 and 64, with name 0 in every place; products, quotients and rests at every
  width; those of words of 32 and 64 bits at both, also on random operands
- random programs: names bound again, name 0 in every role, branches, jumps whose arguments permute, few names and more
  than there are registers
- accesses outside the memory, which raise SIGSEGV; divisions by 0, which raise SIGFPE; system calls that fail
- negative controls: a wrong expectation has to be noticed

Usage: python3 -I cpu.py YA-ELAB SCRATCH, from the root of the tree
"""

import itertools
import random
import signal
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WORD = 2**64
BASE = 2**46
SIZE = 65536
SEGV = -signal.SIGSEGV
FPE = -signal.SIGFPE
SEEDS = 150
# random operands for each op of 32 and 64 bits
RANDOM = 500


class Stuck(Exception):
	"""
	A step whose obligation is false
	"""


def sx(x):
	if isinstance(x, tuple):
		return f'({" ".join(map(sx, x))})'
	if isinstance(x, list):
		return ' '.join(f'(Cons {sx(y)}' for y in x) + ' Nil' + ')' * len(x)
	return str(x)


# --- the interpreter. A value is (type, content), a type the width of a word or the tuple of a block's parameter types


def typed(blocks):
	return [tuple(types) for types, _ in blocks]


# the ops of 32 and 64 bits on 2 names, without the width in front and with it
BITS = ('bAnd', 'bOr', 'bXor')
SIGNED = ('bShlBy', 'bLshrBy', 'bAshrBy', 'bLts', 'bDivs', 'bRems')


def signed(w, x):
	return x - 2**w if x >= 2 ** (w - 1) else x


def wide_op(k, w, x, y):
	a, b, count = signed(w, x), signed(w, y), y % w
	if k == 'bLts':
		return 1, int(a < b)
	if k in ('bDivs', 'bRems'):
		if b == 0 or (a, b) == (-(2 ** (w - 1)), -1):
			raise Stuck
		q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
		return w, (q if k == 'bDivs' else a - q * b) % 2**w
	return w, {
		'bAnd': x & y,
		'bOr': x | y,
		'bXor': x ^ y,
		'bShlBy': x << count,
		'bLshrBy': x >> count,
		'bAshrBy': a >> count,
	}[k] % 2**w


def on_two(k, n, y, z):
	return (k, y, z) if k in BITS else (k, n, y, z)


def int_op(op, env):
	k, *a = op
	if k in ('bAdd', 'bSub', 'bEq', 'bLtu', 'bMul', 'bDivu', 'bRemu'):
		if k in ('bAdd', 'bSub', 'bMul'):
			n, *a = a
		(w, x), (v, y) = env[a[0]], env[a[1]]
		assert w == v
		if k == 'bEq':
			return 1, int(x == y)
		if k == 'bLtu':
			return 1, int(x < y)
		if k in ('bDivu', 'bRemu'):
			if y == 0:
				raise Stuck
			return w, x // y if k == 'bDivu' else x % y
		assert n == w
		return w, {'bAdd': x + y, 'bSub': x - y, 'bMul': x * y}[k] % 2**w
	if k in BITS or k in SIGNED:
		(w, x), (v, y) = env[a[-2]], env[a[-1]]
		assert w == v and w in (32, 64) and a[0] == (a[-2] if k in BITS else w)
		return wide_op(k, w, x, y)
	w, x = env[a[-1]]
	if k == 'bAshr':
		assert w in (32, 64) and a[0] == w
		return w, (signed(w, x) >> a[1]) % 2**w
	if k == 'bSext':
		assert w == 32 and a[0] == 64
		return 64, signed(32, x) % WORD
	if k == 'bZext':
		assert a[0] >= w
		return a[0], x
	if k == 'bTrunc':
		assert a[0] <= w
		return a[0], x % 2 ** a[0]
	if k == 'bShl':
		assert a[0] == w
		return w, (x << a[1]) % 2**w
	assert k == 'bLshr'
	return w, x >> a[0]


def execute(blocks, stdin=b'', faults=()):
	"""
	The octets written and the exit status; FAULTS are the errors of the mmaps, 0 for one that succeeds
	"""
	types, out, memory, faults = typed(blocks), b'', bytearray(), [*faults]
	env, body = {}, blocks[0][1]

	def word(name):
		w, x = env[name]
		assert w == 64
		return x

	def span(a, n):
		if not (BASE <= a and a + n <= BASE + len(memory)):
			raise Stuck
		return slice(a - BASE, a - BASE + n)

	while True:
		k = body[0]
		if k in ('bLet', 'bDo'):
			x, op, body = body[1:] if k == 'bLet' else (None, *body[1:])
			value = None
			match op:
				case ('bConst', n, c):
					value = n, c
				case ('bAddr', b):
					value = types[b], b
				case ('bWord', a):
					assert isinstance(env[a][0], tuple)
					value = 64, WORD // 2 + env[a][1]
				case ('bCode', s, a):
					value = tuple(n for _, n in s), word(a) - WORD // 2
					assert types[value[1]] == value[0]
				case ('bLoad', a, n):
					value = 8 * n, int.from_bytes(memory[span(word(a), n)], 'little')
				case ('bStore', a, n, b):
					w, v = env[b]
					assert w == 8 * n
					memory[span(word(a), n)] = v.to_bytes(n, 'little')
				case ('bForget', a, n):
					span(word(a), word(n))
				case ('bMmap', n):
					fault = faults.pop(0) if faults else 0
					if not fault:
						memory = bytearray(word(n))
					value = 64, WORD - fault if fault else BASE
				case ('bRead', f, a, n):
					at = span(word(a), word(n))
					if word(f) == 0:
						got, stdin = stdin[: word(n)], stdin[word(n) :]
						memory[at.start : at.start + len(got)] = got
						value = 64, len(got)
					else:
						value = 64, WORD - 9
				case ('bWrite', f, a, n):
					at = span(word(a), word(n))
					if word(f) == 1:
						out += memory[at]
					value = 64, word(n) if word(f) == 1 else WORD - 9
				case _:
					value = int_op(op, env)
			assert (x is None) == (value is None)
			if x is not None:
				env[x] = value
		elif k == 'bBranch':
			w, c = env[body[1]]
			assert w == 1
			body = body[2] if c else body[3]
		elif k == 'bExit':
			return out, word(body[1]) % 256
		else:
			target = body[1] if k == 'bJump' else env[body[1]][1]
			env = {i: env[x] for i, x in enumerate(body[2], 1)}
			assert types[target] == tuple(w for w, _ in env.values())
			body = blocks[target][1]


# --- programs


def let(steps, end):
	"""
	The body of the ops STEPS, (name, op) or (op,), and then END
	"""
	for s in reversed(steps):
		end = ('bLet', *s, end) if len(s) == 2 else ('bDo', *s, end)
	return end


def shown(base, names, end):
	"""
	Steps that write the words NAMES, using the names 60 to 63
	"""
	steps = []
	for i, x in enumerate(names):
		steps += [
			(60, ('bConst', 64, 8 * i)),
			(60, ('bAdd', 64, base, 60)),
			(('bStore', 60, 8, x),),
		]
	steps += [
		(61, ('bConst', 64, 1)),
		(62, ('bConst', 64, 8 * len(names))),
		(63, ('bWrite', 61, base, 62)),
	]
	return let(steps, end)


EXIT = let([(60, ('bConst', 64, 7))], ('bExit', 60))


def mapped(x):
	return [(x, ('bConst', 64, SIZE)), (x, ('bMmap', x))]


def values(n):
	return sorted(
		{
			v
			for v in (
				0,
				1,
				2**n // 2 - 1,
				2**n // 2,
				2**n - 2,
				2**n - 1,
				127,
				128,
				255,
				2**31 - 1,
				2**31,
			)
			if v < 2**n
		}
	)


# result, operands: distinct, all the same, and name 0 in every place
PLACES = (
	(3, 4, 5),
	(40, 33, 31),
	(3, 3, 4),
	(3, 4, 3),
	(0, 4, 5),
	(0, 4, 0),
	(4, 4, 0),
	(3, 4, 0),
	(3, 0, 4),
	(32, 0, 40),
	(0, 0, 4),
)


def boundary():
	"""
	A program per op, width and place, of all pairs of boundary values
	"""

	def program(cases):
		steps, count = mapped(50), 0
		for case in cases:
			steps += [
				*case,
				(60, ('bConst', 64, 8 * count)),
				(60, ('bAdd', 64, 50, 60)),
				(('bStore', 60, 8, 59),),
			]
			count += 1
		steps += [
			(61, ('bConst', 64, 1)),
			(62, ('bConst', 64, 8 * count)),
			(63, ('bWrite', 61, 50, 62)),
		]
		return [([], let(steps, EXIT))]

	def pairs(f, n):
		half = 2 ** (n - 1)
		edge = {0, 1, half - 1, half, 2 * half - 1}
		seconds = edge | {n - 1, n, n + 1, 2 * n - 1, half + 5} if f[0] in SIGNED else edge
		firsts = edge | {7, 2 * half - 7} if f[0] in BITS + SIGNED else edge
		for a, b in itertools.product(sorted(firsts), sorted(seconds)):
			if f[0] in ('bDivs', 'bRems') and (a, b) == (half, 2 * half - 1):
				continue
			if b or f[0] not in ('bDivu', 'bRemu', 'bDivs', 'bRems'):
				yield a, b

	def read(n, a, b, f):
		"""
		F on names 2 and 3, A and B of N bits from memory, as the backend knows the constants
		"""
		return [
			(1, ('bConst', 64, SIZE - 8)),
			(1, ('bAdd', 64, 50, 1)),
			*(
				step
				for x, v in ((2, a), (3, b))
				for step in (
					(x, ('bConst', 64, v)),
					(('bStore', 1, 8, x),),
					(x, ('bLoad', 1, 8)),
					(x, ('bTrunc', n, x)),
				)
			),
			(4, f),
			(59, ('bZext', 64, 4)),
		]

	for n, (x, y, z) in itertools.product((1, 8, 13, 64), PLACES):
		for f in (
			('bAdd', n, y, z),
			('bSub', n, y, z),
			('bEq', y, z),
			('bLtu', y, z),
			('bMul', n, y, z),
			('bDivu', y, z),
			('bRemu', y, z),
		):
			# the operand bound last may be name 0
			yield program(
				[(y, ('bConst', n, a)), (z, ('bConst', n, b)), (x, f), (59, ('bZext', 64, x))]
				for a, b in pairs(f, n)
			)
	for n in range(1, 65):
		yield program(
			read(n, a, b, f)
			for f in (('bMul', n, 2, 3), ('bDivu', 2, 3), ('bRemu', 2, 3))
			for a, b in pairs(f, n)
		)
	for n, k in itertools.product((32, 64), BITS + SIGNED):
		for x, y, z in PLACES:
			f = on_two(k, n, y, z)
			yield program(
				[(y, ('bConst', n, a)), (z, ('bConst', n, b)), (x, f), (59, ('bZext', 64, x))]
				for a, b in pairs(f, n)
				# with the operands the same name, only 1 value is there
				if y != z
			)
		f = on_two(k, n, 2, 3)
		yield program(read(n, a, b, f) for a, b in pairs(f, n))
		r = random.Random(f'{n} {k}')
		chosen = []
		while len(chosen) < RANDOM:
			a, b = (r.getrandbits(n) >> r.choice((0, 0, r.randrange(n))) for _ in range(2))
			try:
				wide_op(k, n, a, b)
			except Stuck:
				continue
			chosen.append((a, b))
		for i in range(0, RANDOM, 100):
			yield program(read(n, a, b, f) for a, b in chosen[i : i + 100])
	for n, (x, y) in itertools.product((32, 64), ((3, 4), (3, 3), (0, 4), (3, 0), (0, 0))):
		ops = [('bAshr', n, k, y) for k in (0, 1, 3, n - 1, n, n + 1, 63, 64, 65, 200)]
		ops += [('bSext', 64, y)] if n == 32 else []
		yield program(
			[(y, ('bConst', n, a)), (x, f), (59, ('bZext', 64, x))]
			for a in values(n)
			for f in ops
		)
		yield program(read(n, a, 0, (*f[:-1], 2)) for a in values(n) for f in ops)
	for n, (x, y) in itertools.product(
		(1, 8, 13, 64), ((3, 4), (40, 33), (3, 3), (0, 4), (3, 0), (0, 0))
	):
		ops = [('bZext', 64, y), ('bZext', n, y), ('bTrunc', 1, y), ('bTrunc', n, y)]
		ops += [('bTrunc', m, y) for m in (8, 13) if m <= n]
		ops += [
			f
			for k in (0, 1, 3, 63, 64, 65, 200)
			for f in (('bShl', n, k, y), ('bLshr', k, y))
		]
		yield program(
			[(y, ('bConst', n, a)), (x, f), (59, ('bZext', 64, x))]
			for a in values(n)
			for f in ops
		)
	for v, (x, y, p) in itertools.product(
		(0, 1, 128, 2**31 - 1, 2**31, 2**63, WORD - 1), PLACES
	):
		if len({x, y, p}) == 3 or y == x != p:
			steps = [
				*mapped(50),
				(p, ('bConst', 64, 8 * 33)),
				(p, ('bAdd', 64, 50, p)),
				(y, ('bConst', 64, v)),
				(('bStore', p, 8, y),),
			]
			steps += [
				(x, ('bLoad', p, 8)),
				(7, ('bLoad', p, 1)),
				(59, ('bZext', 64, x)),
				(8, ('bZext', 64, 7)),
			]
			steps += [(('bStore', 50, 1, 7),), (9, ('bLoad', 50, 8))]
			yield [([], let(steps, shown(50, [59, 8, 9], EXIT)))]


def permutations():
	for p in [
		*itertools.permutations((1, 2, 3, 4)),
		(1, 1, 1, 1),
		(4, 3, 3, 1),
		(2, 1, 0, 0),
	]:
		# the base is name 5, then parameter 5
		steps = [*mapped(5), *((i, ('bConst', 64, 100 + i)) for i in (1, 2, 3, 4, 0))]
		yield [
			([], let(steps, ('bJump', 1, [*p, 5]))),
			([64] * 5, shown(5, [1, 2, 3, 4], EXIT)),
		]
	# 40 arguments, all moved by 1
	steps = [*mapped(50), *((i, ('bConst', 64, i)) for i in range(1, 41))]
	yield [
		([], let(steps, ('bJump', 1, [*range(2, 41), 1, 50]))),
		([64] * 41, shown(41, [*range(1, 41)], EXIT)),
	]
	# parameters, not constants, so that they are in registers and cells: all moves of 3 at both ends and across, rotations
	for n in (5, 12, 13, 16):
		names = [*range(1, n + 1)]
		orders = [names[k:] + names[:k] for k in (1, 2, n - 1)] + [
			names[::-1],
			[2, 2, *names[2:]],
			# cycles of 4, and a cycle of 2 whose registers others read too
			[names[i ^ 1 if i % 4 % 2 else i ^ 3] for i in range(n - n % 4)] + names[n - n % 4 :],
			[2, 1, 1, 2, 1, *names[5:]],
		]
		for at in ((0, 1, 2), (n - 3, n - 2, n - 1), (0, n // 2, n - 1)):
			for q in itertools.permutations(at):
				order = [*names]
				for i, j in zip(at, q, strict=True):
					order[i] = names[j]
				orders.append(order)
		steps = [*mapped(50), *((i, ('bConst', 64, 100 + i)) for i in names)]
		for order in orders:
			yield [
				([], let(steps, ('bJump', 1, [*names, 50]))),
				([64] * (n + 1), ('bJump', 2, [*order, n + 1])),
				([64] * (n + 1), shown(n + 1, names, EXIT)),
			]


def code_words():
	"""
	A code value as a word in memory and back; the target of the jump lies in a cell that an argument goes to
	"""
	for v, w in itertools.product((0, 1, 9, 40), repeat=2):
		steps = [
			*mapped(2),
			(v, ('bAddr', 2)),
			(w, ('bWord', v)),
			(('bStore', 2, 8, w),),
			(1, ('bLoad', 2, 8)),
		]
		steps += [(1, ('bCode', [('bBv', 64), ('bBv', 64)], 1)), (3, ('bConst', 64, 77))]
		yield [
			([], let(steps, ('bJumpInd', 1, [3, 2]))),
			([64, 64], shown(2, [1], let([(60, ('bConst', 64, 1))], ('bExit', 60)))),
			([64, 64], shown(2, [1], EXIT)),
		]
	# the address of a block compared by a branch, by the 2 orders of the operands
	for y, z in ((3, 4), (4, 3)):
		steps = [*mapped(2), (1, ('bAddr', 1)), (3, ('bWord', 1)), (('bStore', 2, 8, 3),)]
		steps += [(4, ('bLoad', 2, 8)), (5, ('bEq', y, z)), (6, ('bConst', 64, 9))]
		test = [*steps[:-1]]
		yield [
			([], let(test, ('bBranch', 5, let([steps[-1]], shown(2, [6], EXIT)), EXIT))),
			([], EXIT),
		]


def calls():
	def result(steps, base=3):
		return [([], let([*mapped(base), *steps], shown(base, [4], EXIT)))]

	name = {0: ('bConst', 64, 0), 1: ('bConst', 64, 1), 5: ('bConst', 64, 5)}
	yield result([(4, name[0]), (5, name[5]), (4, ('bRead', 4, 3, 5))]), b'abc'
	yield result([(4, name[0]), (5, name[5]), (4, ('bRead', 4, 3, 5))]), b''
	yield (
		[
			(
				[],
				let(
					[
						*mapped(3),
						(4, name[0]),
						(0, name[5]),
						(4, ('bRead', 4, 3, 0)),
						(4, ('bLoad', 3, 8)),
					],
					shown(3, [4], EXIT),
				),
			)
		],
		b'abcdefgh',
	)
	yield result([(4, ('bConst', 64, 77)), (0, name[5]), (4, ('bRead', 4, 3, 0))]), b''
	yield result([(4, ('bConst', 64, 77)), (0, name[5]), (4, ('bWrite', 4, 3, 0))]), b''
	yield result([(4, name[1]), (0, name[0]), (4, ('bWrite', 4, 3, 0))]), b''
	yield result([(4, name[5]), (('bForget', 3, 4),)]), b''
	# with 13 parameters, so in every register and a cell: the call keeps them all, whichever are its operands
	for f, m, c in (
		(12, 13, 1),
		(1, 12, 13),
		(11, 12, 2),
		(12, 11, 10),
		(6, 7, 8),
		(8, 7, 6),
		(7, 8, 6),
		(13, 12, 11),
		(2, 1, 12),
	):
		words = [x for x in range(1, 14) if x != m]
		for call, handle, count, base in (
			(('bRead', f, m, c), 0, 5, m),
			(('bWrite', f, m, c), 1, 3, m),
			(('bWrite', f, m, c), 77, 3, m),
			(('bMmap', c), 0, SIZE, 20),
		):
			steps = [*mapped(m), *((x, ('bConst', 64, 100 + x)) for x in words)]
			steps += [(f, ('bConst', 64, handle)), (c, ('bConst', 64, count))]
			seen = words if base == 20 else [*words, 20]
			yield (
				[
					([], let(steps, ('bJump', 1, [*range(1, 14)]))),
					([64] * 13, let([(20, call)], shown(base, seen, EXIT))),
				],
				b'abc',
			)


def crowded():
	"""
	13 times the same op of 2 operands next to 13 parameters, which are in every register and a cell: the results go to each
	register in turn, and all parameters stay as they are
	"""
	params = range(1, 14)
	for k, n, (y, z) in itertools.product(
		('bMul', 'bDivu', 'bRemu', *BITS, *SIGNED),
		(32, 64),
		((1, 8), (8, 1), (8, 8), (8, 13), (13, 8), (12, 13), (3, 9)),
	):
		f = on_two(k, n, y, z) if k in BITS + SIGNED else (k, n, y, z) if k == 'bMul' else (k, y, z)
		steps = [*mapped(14), *((x, ('bConst', n, (-1) ** x * (2**n // (x * x + 1)) % 2**n)) for x in params)]
		results = [(20 + i, f) for i in range(13)]
		seen = [(34 + i, ('bZext', 64, x)) for i, x in enumerate([*params, *range(20, 33)])]
		yield [
			([], let(steps, ('bJump', 1, [*range(1, 15)]))),
			([n] * 13 + [64], let([*results, *seen], shown(14, range(34, 60), EXIT))),
		]


def random_program(r, many):
	"""
	Blocks that jump to later ones; TYPES is the widths of the names in scope, 'p' for the memory, whose words differ. With
	MANY there are more names, longer bodies and more parameters than registers
	"""
	pool = [*range(34)] if many else [0, 0, 0, 1, 2, 3, 4, 5, 6, 30, 31, 32, 33]
	blocks = []

	def body(types, fuel, steps):
		types = dict(types)
		for _ in range(r.randrange(1, 40 if many else 14)):
			memory = [x for x, w in types.items() if w == 'p']
			words = {}
			for x, w in types.items():
				if w != 'p':
					words.setdefault(w, []).append(x)
			x = r.choice(pool)
			if types.get(x) == 'p' and len(memory) == 1:
				continue
			kind = r.randrange(12)
			if kind < 3 or not words:
				n = r.choice((1, 8, 13, 32, 32, 64, 64, 64, 64))
				steps.append((x, ('bConst', n, r.choice(values(n)))))
				types[x] = n
			elif kind < 6:
				n = r.choice([*words])
				y, z = r.choice(words[n]), r.choice(words[n])
				f, w = r.choice(
					(
						(('bAdd', n, y, z), n),
						(('bSub', n, y, z), n),
						(('bMul', n, y, z), n),
						(('bEq', y, z), 1),
						(('bLtu', y, z), 1),
						(('bDivu', y, 81), n),
						(('bRemu', y, 81), n),
						*(
							(on_two(k, n, y, 81 if k in ('bDivs', 'bRems') else z), 1 if k == 'bLts' else n)
							for k in BITS + SIGNED
							if n in (32, 64)
						),
					)
				)
				if f[-1] == 81:
					# 4 z + 1 is not 0, and not -1 at more than 1 bit
					steps += [
						(80, ('bConst', n, 1)),
						(81, ('bAdd', n, z, z)),
						(81, ('bAdd', n, 81, 81)),
						(81, ('bAdd', n, 81, 80)),
					]
				steps.append((x, f))
				types[x] = w
			elif kind < 7:
				n = r.choice([*words])
				y, k = r.choice(words[n]), r.randrange(70)
				f, w = r.choice(
					(
						(('bZext', 64, y), 64),
						(('bTrunc', 1, y), 1),
						(('bShl', n, k, y), n),
						(('bLshr', k, y), n),
						*([(('bAshr', n, k, y), n)] if n in (32, 64) else []),
						*([(('bSext', 64, y), 64)] if n == 32 else []),
					)
				)
				steps.append((x, f))
				types[x] = w
			elif kind < 11:
				# an address by way of a name, often 0
				t, p, d = r.choice((0, 0, 0, 7)), r.choice(memory), 8 * r.randrange(40)
				if types.get(t) == 'p' and len(memory) == 1 or t == p:
					continue
				steps += [(t, ('bConst', 64, d)), (t, ('bAdd', 64, p, t))]
				types[t] = 'a'
				wide = [y for y in words.get(64, []) if y != t]
				if r.random() < 0.3 and x != t and types.get(x) != 'p':
					steps.append((x, ('bConst', 64, 5)))
					types[x] = 64
					wide = [y for y in wide if y != x]
				if wide and r.random() < 0.5:
					steps.append((('bStore', t, 8, r.choice(wide)),))
				elif not (types.get(x) == 'p' and sum(w == 'p' for w in types.values()) == 1):
					steps.append((x, ('bLoad', t, 8)))
					types[x] = 64
				if types.get(t) == 'a':
					del types[t]
			else:
				bits = words.get(1)
				if bits and fuel:
					c = r.choice(bits)
					return let(
						steps, ('bBranch', c, body(types, fuel - 1, []), body(types, fuel - 1, []))
					)
		if len(blocks) < 5 and r.random() < 0.7:
			memory = r.choice([x for x, w in types.items() if w == 'p'])
			args = [r.choice([*types]) for _ in range(r.randrange(1, 20 if many else 7))]
			args.insert(r.randrange(len(args) + 1), memory)
			k = len(blocks)
			blocks.append(None)
			kinds = [types[x] for x in args]
			blocks[k] = (
				[64 if w == 'p' else w for w in kinds],
				body({i: w for i, w in enumerate(kinds, 1)}, 1, []),
			)
			if r.random() < 0.3:
				c = r.choice([8, 0, *([args[0]] if args[0] != memory else [])])
				if c not in args[1:] and c != memory and c != args[0]:
					return let([*steps, (c, ('bAddr', k))], ('bJumpInd', c, args))
			return let(steps, ('bJump', k, args))
		base = next(x for x, w in types.items() if w == 'p')
		seen = [x for x, w in types.items() if w != 'p']
		seen = seen[:20] if many else seen[:9]
		steps += [(70 + i, ('bZext', 64, x)) for i, x in enumerate(seen)]
		return let(steps, shown(base, [70 + i for i in range(len(seen))], EXIT))

	blocks.append(None)
	first = r.choice((1, 2, 33))
	blocks[0] = ([], body({first: 'p'}, 2, mapped(first)))
	return blocks


def edges():
	"""
	Programs at the edge of the layout: the names 1 .. 4095 permuted by a jump, which puts 4095 words on the stack, and by an
	indirect one, 4096; then those 1 past it, which bl-image refuses
	"""
	n = 4095
	consts = [(x, ('bConst', 64, x)) for x in range(1, n + 1)]
	target = ([64] * n, ('bExit', 1))
	back = [*range(n, 0, -1)]
	fit = [
		[([], let(consts, ('bJump', 1, back))), target],
		[([], let([(0, ('bAddr', 1)), *consts], ('bJumpInd', 0, back))), target],
		[([], let([(n, ('bConst', 64, 2**64 - 1))], ('bExit', n)))],
	]
	one = [([], let([(1, ('bConst', 64, 7))], ('bExit', 1)))]
	unfit = [
		[([], let([(n + 1, ('bConst', 64, 7))], ('bExit', n + 1)))],
		[
			([], let([(1, ('bConst', 64, 7))], ('bJump', 1, [1] * (n + 1)))),
			([64] * (n + 1), ('bExit', 1)),
		],
		[
			(
				[],
				let(
					[(0, ('bAddr', 1)), (1, ('bConst', 64, 7))], ('bJumpInd', 0, [1] * (n + 1))
				),
			),
			([64] * (n + 1), ('bExit', 1)),
		],
		[([], let([(1, ('bConst', 64, 7)), (2, ('bAddr', 1))], ('bExit', 1)))],
		[([], let([(1, ('bConst', 64, 7))], ('bJump', 1, [])))],
		[([], let([(1, ('bConst', 64, 2**64))], ('bExit', 1)))],
		# widths not 1 to 64 or not those of the operands, and loads and stores of neither 1 nor 8 octets
		*(
			[([], let([(1, ('bConst', 8, 3)), (2, f)], ('bExit', 1)))]
			for f in (
				('bAdd', 64, 1, 1),
				('bSub', 1, 1, 1),
				('bMul', 64, 1, 1),
				('bShl', 64, 1, 1),
				('bAshr', 64, 1, 1),
				('bShlBy', 64, 1, 1),
				('bLts', 32, 1, 1),
				('bRems', 64, 1, 1),
				('bAnd', 1, 4096),
				('bSext', 65, 1),
				('bTrunc', 0, 1),
				('bZext', 65, 1),
				('bLoad', 1, 2),
				('bLoad', 1, 0),
			)
		),
		[([], let([(1, ('bConst', 0, 0))], ('bExit', 1)))],
		[([], let([(1, ('bConst', 64, 0)), (('bStore', 1, 4, 1),)], ('bExit', 1)))],
		[([], ('bExit', 1)), ([8], let([(2, ('bAdd', 64, 1, 1))], ('bExit', 1)))],
		# no block 0, or one with parameters
		[],
		[([64], ('bExit', 1))],
	]
	return fit, one, unfit


def main():
	lisp, scratch = sys.argv[1], Path(sys.argv[2])
	sys.setrecursionlimit(100000)
	# (blocks, input, output, status)
	tests = []
	for blocks in itertools.chain(boundary(), permutations(), code_words(), crowded()):
		tests.append((blocks, b'', *execute(blocks)))
	for blocks, stdin in calls():
		tests.append((blocks, stdin, *execute(blocks, stdin)))
	for seed in range(2 * SEEDS):
		blocks = random_program(random.Random(seed), seed >= SEEDS)
		tests.append((blocks, b'', *execute(blocks)))
	# an mmap that the system refuses gives an errno: 1 - 12 as an octet
	refused = [
		(
			[],
			let(
				[
					(0, ('bConst', 64, 2**62)),
					(3, ('bMmap', 0)),
					(4, ('bConst', 64, 1)),
					(3, ('bAdd', 64, 3, 4)),
				],
				('bExit', 3),
			),
		)
	]
	tests.append((refused, b'', *execute(refused, faults=(12,))))
	fit, one, unfit = edges()
	for blocks in fit:
		tests.append((blocks, b'', *execute(blocks)))
	for a in (0, 2**47, WORD - 8):
		tests.append(
			(
				[([], let([(1, ('bConst', 64, a)), (0, ('bLoad', 1, 8))], ('bExit', 1)))],
				b'',
				b'',
				SEGV,
			)
		)
		tests.append(
			(
				[([], let([(1, ('bConst', 64, a)), (('bStore', 1, 8, 1),)], ('bExit', 1)))],
				b'',
				b'',
				SEGV,
			)
		)
	for n, k in itertools.product((8, 64), ('bDivu', 'bRemu')):
		steps = [(1, ('bConst', n, 3)), (2, ('bConst', n, 0)), (1, (k, 1, 2))]
		tests.append(([([], let(steps, EXIT))], b'', b'', FPE))
	for k, (n, a, b) in itertools.product(('bDivs', 'bRems'), ((32, 3, 0), (64, 3, 0), (64, 2**63, WORD - 1))):
		steps = [(1, ('bConst', n, a)), (2, ('bConst', n, b)), (1, (k, n, 1, 2))]
		tests.append(([([], let(steps, EXIT))], b'', b'', FPE))
	good = len(tests)
	blocks, stdin, out, status = tests[0]
	tests += [
		(blocks, stdin, out[:-8] + b'\1' + out[-7:], status),
		(blocks, stdin, out, 1),
		(tests[good - 1][0], b'', b'', 0),
	]

	def program(blocks):
		return sx([('bBlock', [('bBv', n) for n in types], body) for types, body in blocks])

	elfs = [scratch / f'cpu-{i}.elf' for i in range(len(tests))]
	jobs = scratch / 'cpu.jobs'
	with jobs.open('w') as f:
		for (blocks, *_), elf in zip(tests, elfs, strict=True):
			print(f'("{elf}" {program(blocks)})', file=f)
		for blocks in unfit:
			print(f'(refused {program(blocks)})', file=f)
	subprocess.run(
		[lisp, '-I', '.', 'elab/tests/cpu/elf.scm', jobs], check=True
	)
	# a control: claimed unfit, a program that fits is noticed
	control = scratch / 'cpu-control.jobs'
	control.write_text(f'(refused {program(one)})\n')
	if (
		subprocess.run(
			[lisp, '-I', '.', 'elab/tests/cpu/elf.scm', control],
			stderr=subprocess.DEVNULL,
			check=False,
		).returncode
		!= 1
	):
		sys.exit('cpu: a program that fits passed as refused')

	def agrees(i):
		_, stdin, out, status = tests[i]
		elfs[i].chmod(0o700)
		r = subprocess.run(
			[elfs[i]], input=stdin, stdout=subprocess.PIPE, timeout=10, check=False
		)
		return (r.stdout, r.returncode) == (out, status)

	with ThreadPoolExecutor(4) as pool:
		right = [*pool.map(agrees, range(len(tests)))]
	for i in range(good):
		if not right[i]:
			print(f'FAIL: {elfs[i]}: {sx(tests[i][0])[:1500]}', file=sys.stderr)
	if not all(right[:good]) or any(right[good:]):
		sys.exit(
			f'cpu: {right[:good].count(False)} of {good} wrong, {right[good:].count(True)} wrong expectations hold'
		)
	print(
		f'ok: cpu, {good} ELFs, {len(tests) - good} wrong expectations refused'
	)


if __name__ == '__main__':
	main()
