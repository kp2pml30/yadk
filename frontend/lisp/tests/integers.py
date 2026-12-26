# Random pairs of integers for programs/integers.scm, and what it gives by the integers of Python; and a program with such integers as
# constants, whose output is the same
# Usage: integers.py SEED COUNT BITS IN OUT PROGRAM
import random
import sys
from pathlib import Path

EDGES = [0, 1, 2, 3, 10, 255, 256, 10**8 - 1, 10**8, 10**9] + [
	2**k + d for k in (29, 30, 31, 32, 33, 59, 60, 61, 63, 64, 65, 95, 96, 97, 128) for d in (-2, -1, 0, 1, 2)
]


def integer(r, bits):
	kind = r.randrange(6)
	if kind < 2:
		n = r.choice(EDGES)
	elif kind == 2:
		# digits that are often the least or the greatest one
		n = sum(r.choice([0, 0, 1, 2**31, 2**32 - 1, 2**32 - 1, r.getrandbits(32)]) << (32 * i) for i in range(r.randint(1, bits // 32)))
	else:
		n = r.getrandbits(r.randint(1, bits))
	return r.choice([n, -n, -n - 1])


def pair(r, bits):
	a = integer(r, bits)
	kind = r.randrange(6)
	if kind == 0:
		return a, a + r.randint(-2, 2)
	if kind == 1:
		return a, -a + r.randint(-2, 2)
	b = integer(r, r.choice([64, bits]))
	if kind == 2 and b != 0:
		return b * a + r.randint(-1, 1), b
	return a, b


def answers(a, b):
	q, m = '-', '-'
	if b != 0:
		q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
		m = a - b * q
	return [a + b, a - b, a * b, q, m, '=' if a == b else '<' if a < b else '>']


def main():
	sys.set_int_max_str_digits(0)
	r, count, bits = random.Random(int(sys.argv[1])), int(sys.argv[2]), int(sys.argv[3])
	pairs = [pair(r, bits) for _ in range(count)]
	some = pairs[:100]
	for path, lines in zip(
		sys.argv[4:],
		(
			[f'{a} {b}' for a, b in pairs],
			[' '.join(map(str, answers(a, b))) for a, b in pairs],
			['(define main (do', *[f'(print {a} " " {b})' for a, b in some], '))'],
		),
	):
		Path(path).write_text(''.join(line + '\n' for line in lines))


main()
