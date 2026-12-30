# The ops on floats against a module with WASM's own ops
#   floats.py make DIR COUNT SEED: DIR/pairs.in, all pairs of hard values and COUNT random ones, for floats.myair and for DIR/floats.wat, the reference. DIR/placed.0
#     and DIR/placed.1 are records of the ranks 0 and 1 that have COUNT / 4 of these ops, with operands in registers, cells and constants; DIR/placed.in has their
#     pairs for the reference, and DIR/placed.at which of its words, or which number, each word of the output has to be
#   floats.py compare IN WANT GOT [AT]: says how many words are right. A NaN is one that WASM allows: canonical if no operand is another NaN, else any quiet one
import random
import struct
import sys
from pathlib import Path

# the results for a width
ORDER = [
	*('add sub mul div min max eq ne lt gt le ge ceil floor trunc nearest sqrt resize'.split()),
	*('signed-32 signed-64 unsigned-32 unsigned-64 to-signed-32 to-signed-64 to-unsigned-32 to-unsigned-64'.split()),
]
RESULTS = 2 * len(ORDER)


def words(l):
	return struct.pack(f'<{len(l)}Q', *l)


def read(path):
	data = Path(path).read_bytes()
	return struct.unpack(f'<{len(data) // 8}Q', data)


# -- Values

def bits(x, n):
	return int.from_bytes(struct.pack('<d' if n == 64 else '<f', x), 'little')


def hard(n):
	fraction = 52 if n == 64 else 23
	sign, infinity, quiet = 1 << (n - 1), (1 << (n - 1)) - (1 << fraction), 1 << (fraction - 1)
	l = [0, 1, 2, quiet, (1 << fraction) - 1, 1 << fraction, (1 << fraction) + 1, infinity - 1, infinity]
	# canonical, quiet and signalling
	l += [infinity + quiet, infinity + quiet + 1, infinity + 2 * quiet - 1, infinity + 1, infinity + quiet - 1]
	for x in [0.5, 1.0, 1.5, 2.5, 3.5, 4.5, *(2.0**k for k in (23, 24, 31, 32, 52, 53, 62, 63, 64))]:
		l += [bits(x, n) + i for i in (-1, 0, 1)]
	l += [bits(x, n) for x in (0.1, 3.0, 4194304.5, 4194305.5, 8388607.5, 1e30)]
	if n == 64:
		l += [bits(2.0**k + x, n) for k in (31, 32) for x in (-1, -0.5, 0.5, 1)]
		# to 32 bits: ties, the least and the largest one, and what is just beyond
		l += [bits(x, n) + i for x in (1 + 2.0**-24, 1 + 3 * 2.0**-24, 2.0**-149, 2.0**-150, 2.0**-126, 2.0**128 - 2.0**103, 2.0**128 - 2.0**104) for i in (-1, 0, 1)]
	return [x + s for x in l for s in (0, sign)]


# next to the places where an integer is rounded, up or down or to even, also if its lowest bits were cut off first
def integers():
	l = [0, 1, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 1, 2**32 - 1, 2**31 - 1, 2**31, 2**31 + 1]
	for top in range(24, 64):
		for low in (top - 24, top - 53):
			if low >= 0:
				l += [2**top + k * 2**low + i for k in (1, 2, 3) for i in (-1, 0, 1)]
				l += [2 ** (top + 1) - 2**low + i for i in (-1, 0, 1)]
	return [x % 2**64 for y in l for x in (y, -y)]


def some_float(r, n):
	fraction, bias = (52, 1023) if n == 64 else (23, 127)
	if r.randrange(3) == 0:
		return r.getrandbits(n)
	return r.getrandbits(1) << (n - 1) | (bias + r.randint(-4, 66)) << fraction | r.getrandbits(fraction) & -(1 << r.randrange(fraction))


def all_pairs(r, count):
	doubles, singles = hard(64), hard(32)
	pairs = [(a, b) for a in doubles for b in doubles]
	pairs += [(a | r.getrandbits(32) << 32, b | r.getrandbits(32) << 32) for a in singles for b in singles]
	pairs += [(a, r.getrandbits(64)) for a in integers()]
	for _ in range(count):
		n = r.choice([32, 64])
		pairs.append((some_float(r, n), some_float(r, n)))
	return pairs


# -- The reference

def reference():
	out = []

	def put(k, value):
		out.append(f'(i64.store (i32.const {1024 + 8 * k}) {value})')

	at = 0
	for n, m in ((64, 32), (32, 64)):
		f, i = f'f{n}', f'i{n}'
		x, y = ((f'(f64.reinterpret_i64 (local.get ${v}))' if n == 64 else f'(f32.reinterpret_i32 (i32.wrap_i64 (local.get ${v})))') for v in 'ab')

		def word(value, width):
			return f'(i64.reinterpret_f64 {value})' if width == 64 else f'(i64.extend_i32_u (i32.reinterpret_f32 {value}))'

		for k, op in enumerate(ORDER):
			if k < 6:
				value = word(f'({f}.{op} {x} {y})', n)
			elif k < 12:
				value = f'(i64.extend_i32_u ({f}.{op} {x} {y}))'
			elif k < 17:
				value = word(f'({f}.{op} {x})', n)
			elif op == 'resize':
				value = word(f'(f32.demote_f64 {x})' if n == 64 else f'(f64.promote_f32 {x})', m)
			else:
				kind, width = op.rsplit('-', 1)
				sign = 'u' if 'unsigned' in kind else 's'
				if not kind.startswith('to'):
					value = '(local.get $a)' if width == '64' else '(i32.wrap_i64 (local.get $a))'
					value = word(f'({f}.convert_i{width}_{sign} {value})', n)
				else:
					# the least float that is taken is -2^(width - 1), or all above -1
					low = f'({f}.ge {x} ({f}.const -{2 ** (int(width) - 1)}))' if sign == 's' else f'({f}.gt {x} ({f}.const -1))'
					if sign == 's' and width == '32' and n == 64:
						low = f'(f64.gt {x} (f64.const -2147483649))'
					high = f'({f}.lt {x} ({f}.const {2 ** (int(width) - (sign == "s"))}))'
					value = f'(i{width}.trunc_{f}_{sign} {x})'
					if width == '32':
						value = f'(i64.extend_i32_u {value})'
					value = f'(if (result i64) (i32.and {low} {high}) (then {value}) (else (i64.const 0)))'
			put(at + k, value)
		at += len(ORDER)
	body = '\n'.join(out)
	return f'''(module
(import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
(memory (export "memory") 1)
(func $whole (param $write i32) (param $at i32) (param $n i32) (result i32) (local $done i32)
	(block $end (loop $more
		(br_if $end (i32.eq (local.get $done) (local.get $n)))
		(i32.store (i32.const 0) (i32.add (local.get $at) (local.get $done)))
		(i32.store (i32.const 4) (i32.sub (local.get $n) (local.get $done)))
		(if (if (result i32) (local.get $write)
				(then (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
				(else (call $read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8))))
			(then unreachable))
		(br_if $end (i32.eqz (i32.load (i32.const 8))))
		(local.set $done (i32.add (local.get $done) (i32.load (i32.const 8))))
		(br $more)))
	(local.get $done))
(func (export "_start") (local $a i64) (local $b i64)
	(loop $pairs
		(if (i32.eq (call $whole (i32.const 0) (i32.const 16) (i32.const 16)) (i32.const 16)) (then
			(local.set $a (i64.load (i32.const 16)))
			(local.set $b (i64.load (i32.const 24)))
{body}
			(drop (call $whole (i32.const 1) (i32.const 1024) (i32.const {8 * RESULTS})))
			(br $pairs))))))
'''


# -- Records

# a word is what the 2nd ones say behind the op, its number and the width of the result: the operands' width, 0 for that of the result's
def record_of(op, n):
	k = ORDER.index(op)
	if k < 6:
		return 118, k, n, n
	if k < 12:
		return 119, k - 6, n, n
	if k < 17:
		return 117, [0, 1, 2, 3, 4][k - 12], n, n
	if op == 'resize':
		return 120, 4, 96 - n, n
	kind, width = op.rsplit('-', 1)
	if kind.startswith('to'):
		return 120, 3 if 'unsigned' in kind else 2, int(width), n
	return 120, 1 if kind == 'unsigned' else 0, n, int(width)


def placed(r, count):
	page, some, result, compared, scratch, wide = 4000, 30, 200, 210, 4001, 4002
	pairs, at, values = [], [], {}
	records = [(0, 0, 0, 0, 0, 0, 0), (1, 64, scratch, 0, 0, 0, 1 << 20), (18, 0, page, scratch, 0, 0, 0)]
	pools = {64: hard(64) + integers(), 32: hard(32) + [x % 2**32 for x in integers()]}

	def make(name, n):
		value = r.choice([r.choice(pools[n]), some_float(r, n)])
		records.append((1, n, scratch, 0, 0, 0, value))
		records.append((27, 0, name, scratch, scratch, 0, 0))
		values[name] = value

	def store(name):
		records.append((1, 64, scratch, 0, 0, 0, 8 * len(at)))
		records.append((3, 64, scratch, page, scratch, 0, 0))
		records.append((7, 64, wide, name, 0, 0, 0))
		records.append((14, 8, 0, scratch, wide, 0, 0))

	def operand(n):
		if r.randrange(4) == 0:
			name = 300 + r.randrange(4)
			values[name] = r.choice(pools[n])
			records.append((1, n, name, 0, 0, 0, values[name]))
			return name
		return r.randrange(some) + (1 if n == 64 else 101)

	for i in range(some):
		make(1 + i, 64)
		make(101 + i, 32)
	for _ in range(count):
		n, op = r.choice([32, 64]), r.choice(ORDER)
		code, number, to, of = record_of(op, n)
		a = operand(of)
		b = operand(of) if code in (118, 119) else 0
		if code == 120 and number in (2, 3):
			x = struct.unpack('<d' if of == 64 else '<f', values[a].to_bytes(of // 8, 'little'))[0]
			least, end = (-(2 ** (to - 1)), 2 ** (to - 1)) if number == 2 else (0, 2**to)
			if not (abs(x) < 2.0**70 and least <= int(x) < end):
				continue
		pair = (values[a], values[b] if b else 0)
		# a comparison that waits for the next op
		waits = r.randrange(3) == 0
		if waits:
			c = r.randrange(some) + 1
			d = r.choice([c, r.randrange(some) + 1])
			records.append((5, 0, compared, c, d, 0, 0))
			equal = int(values[c] == values[d])
		name = a if r.randrange(4) == 0 else b if b and r.randrange(4) == 0 else result + r.randrange(3)
		records.append((code, to, name, a, b, 0, number))
		store(name)
		at.append(len(pairs) * RESULTS + (0 if n == 64 else len(ORDER)) + ORDER.index(op))
		pairs.append(pair)
		if waits:
			store(compared)
			at.append(2**63 + equal)
		if name in (a, b):
			make(name, of)
	records += [
		(1, 64, scratch, 0, 0, 0, 1),
		(1, 64, wide, 0, 0, 0, 8 * len(at)),
		(17, 0, result, scratch, page, wide, 0),
		(4, 64, result, result, wide, 0, 0),
		(8, 6, result, result, 0, 0, 0),
		(22, 0, 0, result, 0, 0, 0),
	]
	return records, pairs, at


def make(out, count, seed):
	r = random.Random(seed)
	out = Path(out)
	(out / 'pairs.in').write_bytes(words([x for p in all_pairs(r, count) for x in p]))
	(out / 'floats.wat').write_text(reference())
	records, pairs, at = placed(r, count // 4)
	for rank in (0, 1):
		made = [1, 1, rank, 0, 0, 0, 0, 0]
		for op, n, a, b, c, d, v in records:
			made += [op + rank * (37 if op < 37 else 4), n, 0, a, b, c, d, v]
		(out / f'placed.{rank}').write_bytes(words(made))
	(out / 'placed.in').write_bytes(words([x for p in pairs for x in p]))
	(out / 'placed.at').write_bytes(words(at))


# -- What is right

def nan(x, n):
	infinity = 0x7FF << 52 if n == 64 else 0xFF << 23
	return x < 2**n and x & (2 ** (n - 1) - 1) > infinity


def canonical(x, n):
	return x & (2 ** (n - 1) - 1) == (0xFFF << 51 if n == 64 else 0x1FF << 22)


def allowed(k, a, b, want, got):
	n, op = (64, 32)[k // len(ORDER)], ORDER[k % len(ORDER)]
	to = 96 - n if op == 'resize' else n
	number = k % len(ORDER)
	if 6 <= number < 12 or number >= 18 or not nan(want, to) or not nan(got, to):
		return False
	operands = [x % 2**n for x in ((a, b) if number < 6 else (a,))]
	if all(canonical(x, n) for x in operands if nan(x, n)):
		return canonical(got, to)
	return bool(got >> (51 if to == 64 else 22) & 1)


def compare(source, want, got, at=None):
	pairs, want, got = read(source), read(want), read(got)
	if len(want) != len(pairs) // 2 * RESULTS:
		sys.exit(f'floats: {len(want)} words of the reference for {len(pairs) // 2} pairs')
	at = read(at) if at else range(len(want))
	if len(got) != len(at):
		sys.exit(f'floats: {len(got)} words, not {len(at)}')
	others = wrong = 0
	for i, x in zip(at, got):
		y = i - 2**63 if i >= 2**63 else want[i]
		if x == y:
			continue
		if i < 2**63:
			p, k = divmod(i, RESULTS)
			a, b = pairs[2 * p], pairs[2 * p + 1]
			if allowed(k, a, b, y, x):
				others += 1
				continue
			if wrong < 10:
				print(f'{ORDER[k % len(ORDER)]} of {(64, 32)[k // len(ORDER)]} bits, {a:016x} {b:016x}: {x:016x}, not {y:016x}', file=sys.stderr)
		wrong += 1
	if wrong:
		sys.exit(f'floats: {wrong} of {len(got)} results are wrong')
	print(f'{len(got)} results, {others} of them another NaN than that of the reference')


if __name__ == '__main__':
	if sys.argv[1] == 'make':
		make(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
	else:
		compare(*sys.argv[2:])
