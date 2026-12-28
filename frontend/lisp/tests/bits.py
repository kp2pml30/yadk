# Lines for programs/bits.scm, and what Python says of them. Only results from -2^BITS to 2^BITS - 1 are asked for
# Usage: bits.py SEED COUNT BITS IN WANT
import random
import sys
from pathlib import Path


def integer(r, bits):
	kind = r.randrange(4)
	if kind == 0:
		n = r.choice([0, 1, 2, 3, 2**bits - 1, 2**bits - 2, 2 ** (bits - 1), 2 ** (bits - 1) - 1])
	elif kind == 1:
		n = max(0, min(2**bits - 1, 2 ** r.randint(0, bits) + r.randint(-1, 1)))
	else:
		n = r.getrandbits(r.randint(1, bits))
	return r.choice([n, -1 - n])


def line(r, bits):
	op = r.choice('<<<>>>&|^~pp')
	a = integer(r, bits)
	# beyond all bits, small integers and others
	far = [2**29 - 1, 2**29, 2**32 - 1, 2**32, 2**33 + 1, 2**100]
	if op == '<':
		# often with a result just inside of the range
		b = r.randint(0, bits + 3)
		a = r.choice([a >> b, a >> max(0, b - 1), a, 0])
		if a == 0:
			return op, 0, r.choice([b, *far]), 0
		return op, a, b, a << b
	if op == '>':
		b = r.choice([r.randint(0, bits + 3), 63, 64, 65, *far])
		return op, a, b, a >> min(b, bits + 1)
	if op == 'p':
		a, b = r.choice([a, r.randint(-40, 40), r.randint(-3, 3)]), r.randint(0, bits + 1)
		return op, a, b, a**b
	b = integer(r, bits)
	return op, a, b, {'&': a & b, '|': a | b, '^': a ^ b, '~': ~a}[op]


def main():
	r, count, bits = random.Random(int(sys.argv[1])), int(sys.argv[2]), int(sys.argv[3])
	lines = []
	while len(lines) < count:
		op, a, b, result = line(r, bits)
		if -(2**bits) <= result < 2**bits:
			lines.append((op, a, b, result))
	Path(sys.argv[4]).write_text(''.join(f'{op} {a} {b}\n' for op, a, b, _ in lines))
	Path(sys.argv[5]).write_text(''.join(f'{result}\n' for *_, result in lines))


main()
