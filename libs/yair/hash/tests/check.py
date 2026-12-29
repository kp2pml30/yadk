"""
Scripts for run.myair, and what has to come out: `check.py SUITES COMMAND ...`, with SUITES as `vectors,random`, or `speed`

B3SUM and OPENSSL are the tools that BLAKE3 and Keccak are compared with, SEED is that of the random data
"""

import hashlib
import os
import random
import struct
import subprocess
import sys
import tempfile
import time

import reference

HERE = os.path.dirname(os.path.abspath(__file__))
HASHES = [
	'sha2-256',
	'sha2-512',
	'sha3-256',
	'sha3-512',
	'keccak-256',
	'keccak-512',
	'blake3-256',
	'blake3-512',
]
SIZE = [64, 128, 136, 72, 136, 72, 64, 64]
FIXED = [40, 72, 208, 208, 208, 208, 40, 40]
ALL = 2**64 - 1
WORDS = 2**64
REFUSED = b'\xff' * 8
rng = random.Random(int(os.environ.get('SEED', '1')))


def digest_size(h):
	return 64 if h % 2 else 32


def parts(total):
	return max(total - 1, 0) >> 10


def fixed(h, total):
	return FIXED[h] + (32 * parts(total).bit_count() if h >= 6 else 0)


def waiting(h, total):
	return (total - 1) % SIZE[h] + 1 if total else 0


def state_size(h, total):
	return fixed(h, total) + waiting(h, total)


def random_state(h, total):
	"""Of the right length for TOTAL, all else is random"""
	return struct.pack('<Q', total) + rng.randbytes(state_size(h, total) - 8)


class Script:
	def __init__(self):
		self.out, self.want = [], []

	def command(
		self,
		op,
		h=0,
		to=0,
		state=0,
		state_at=0,
		state_n=ALL,
		chunk=0,
		chunk_at=0,
		chunk_n=ALL,
	):
		self.out.append(
			struct.pack('<9Q', op, h, to, state, state_at, state_n, chunk, chunk_at, chunk_n)
		)

	def new(self, h, to):
		self.command(1, h, to)

	def load(self, data, to):
		self.command(2, to=to, chunk_n=len(data))
		self.out.append(data + bytes(-len(data) % 8))

	def update(self, h, state, chunk, to, **spans):
		self.command(3, h, to, state, chunk=chunk, **spans)

	def final(self, h, state, to, **spans):
		self.command(4, h, to, state, **spans)

	def show(self, place, want, what):
		"""WANT is the octets, or a key: all shown with 1 key are the same"""
		self.command(5, state=place)
		self.want.append((want, what))

	def refused(self, what):
		self.want.append((None, what))

	def feed(self, h, data, sizes, to=0):
		"""the state behind DATA in chunks of SIZES, by way of place 1"""
		self.new(h, to)
		at = 0
		for n in sizes:
			self.load(data[at : at + n], 1)
			self.update(h, to, 1, to)
			at += n
		assert at == len(data)

	def check(self, command, name):
		start = time.monotonic()
		r = subprocess.run(
			command, check=False, input=b''.join(self.out), stdout=subprocess.PIPE
		)
		if r.returncode != 0:
			sys.exit(f'hash: {name}: exit {r.returncode}')
		out, at, same = r.stdout, 0, {}
		for want, what in self.want:
			n = struct.unpack_from('<Q', out, at)[0] if at + 8 <= len(out) else None
			at += 8
			got = None
			if n is None:
				sys.exit(f'hash: {name}: the output ends before {what}')
			if n != ALL:
				got = out[at : at + n]
				at += n
			if isinstance(want, str):
				want = same.setdefault(want, got)
				if got is None:
					sys.exit(f'hash: {name}: {what}: refused')
			if isinstance(want, int):
				if got is None or len(got) != want:
					sys.exit(f'hash: {name}: {what}: not {want} octets')
				continue
			if got != want:
				sys.exit(
					f'hash: {name}: {what}: {got and got.hex()}, not {want and want.hex()}'
				)
		if at != len(out):
			sys.exit(f'hash: {name}: {len(out) - at} octets more than asked for')
		print(
			f'hash: {name}: {len(self.want)} results, {time.monotonic() - start:.1f} s: OK'
		)


def references(messages):
	"""{(hash, message): digest} for all hashes"""
	made = {}
	with tempfile.TemporaryDirectory() as d:
		files = []
		for i, m in enumerate(messages):
			files.append(f'{d}/{i}')
			with open(files[-1], 'wb') as f:
				f.write(m)

		def tool(*command):
			lines = subprocess.run(
				[*command, *files], check=True, stdout=subprocess.PIPE, text=True
			).stdout.split('\n')
			return [bytes.fromhex(line.split()[0]) for line in lines if line]

		blake3 = tool(os.environ.get('B3SUM', 'b3sum'), '--length', '64')
		openssl = os.environ.get('OPENSSL', 'openssl')
		keccak = [tool(openssl, 'dgst', '-r', f'-keccak-{n}') for n in (256, 512)]
	for i, m in enumerate(messages):
		for h, f in enumerate(
			[hashlib.sha256, hashlib.sha512, hashlib.sha3_256, hashlib.sha3_512]
		):
			made[h, m] = f(m).digest()
		made[4, m], made[5, m] = keccak[0][i], keccak[1][i]
		made[6, m], made[7, m] = blake3[i][:32], blake3[i]
	return made


# -- Suites


def vectors(s):
	with open(os.environ.get('VECTORS', f'{HERE}/vectors.txt')) as f:
		for line in f:
			if line.startswith('#') or not line.strip():
				continue
			name, message, digest = line.split()
			h = HASHES.index(name)
			# `N*` are N octets as BLAKE3 has them: 0 to 250 again and again
			m = (
				bytes(i % 251 for i in range(int(message[:-1])))
				if message.endswith('*')
				else bytes.fromhex(message.strip('-'))
			)
			s.feed(h, m, [len(m)])
			s.final(h, 0, 2)
			s.show(2, bytes.fromhex(digest), f'{name} of {len(m)} octets')


def monte_carlo(s):
	"""The Monte Carlo tests of NIST: 100 times 1000 hashes, each of the last ones"""
	with open(os.environ.get('MONTE_CARLO', f'{HERE}/monte-carlo.txt')) as f:
		for line in f:
			if line.startswith('#') or not line.strip():
				continue
			name, seed, *digests = line.split()
			h = HASHES.index(name)
			wanted = {int(d.split(':')[0]): bytes.fromhex(d.split(':')[1]) for d in digests}
			s.load(bytes.fromhex(seed), 2)
			last = 2
			for count in range(max(wanted) + 1):
				md = [last, last, last]
				for i in range(1000):
					s.new(h, 0)
					for x in md if h < 2 else md[2:]:
						s.update(h, 0, x, 0)
					to = 2 + (last - 2 + 1) % 4
					s.final(h, 0, to)
					md, last = [md[1], md[2], to], to
				if count in wanted:
					s.show(last, wanted[count], f'{name}, Monte Carlo {count}')


LIMITS = """
0 1 2 7 8 9 31 32 33 55 56 57 63 64 65 71 72 73 111 112 113 119 120 127 128 129 135 136 137 143 144 145
191 192 193 239 240 255 256 257 271 272 273 1023 1024 1025 2047 2048 2049 3071 3072 3073 4096 4097 5120
7168 7169 8192 8193 15360 16384 16385 31744 65536 65537
"""
LIMITS = [int(n) for n in LIMITS.split()]


def split(n, kind):
	if kind == 0:
		return [n]
	sizes = []
	while n:
		k = min(
			n,
			kind
			if kind > 0
			else rng.choice([0, 1, 5, 63, 64, 65, 128, 136, 1024, 1025, rng.randrange(3000)]),
		)
		sizes.append(k)
		n -= k
	return [*sizes, 0]


def lengths(s, sizes=LIMITS, extra=60, kinds=(0, -1, -1), always=False):
	"""Random data, whole and cut in ways of which each gives the same state and digest"""
	messages = [
		rng.randbytes(n) for n in [*sizes, *(rng.randrange(20000) for _ in range(extra))]
	]
	wanted = references(messages)
	for i, m in enumerate(messages):
		for h in range(8):
			for kind in (
				kinds
				if always
				else [*kinds, *([1] if len(m) < 300 else []), *([64] if len(m) < 9000 else [])]
			):
				sizes = split(len(m), kind)
				s.feed(h, m, sizes)
				s.show(
					0,
					f'state {h} {len(m)} {i}',
					f'the state of {HASHES[h]} behind {len(m)} octets in {len(sizes)} chunks',
				)
				s.final(h, 0, 2)
				s.show(
					2, wanted[h, m], f'{HASHES[h]} of {len(m)} octets in {len(sizes)} chunks'
				)


def again(s, sizes=(0, 5, 100, 200, 1024, 2048, 3000)):
	"""1 state for 2 ways on, which itself doesn't change; states and chunks in the middle of larger objects"""
	for n in sizes:
		a, b, c = (
			rng.randbytes(n),
			rng.randbytes(rng.randrange(300)),
			rng.randbytes(rng.randrange(2000)),
		)
		wanted = references([a, a + b, a + c, a + b + c])
		for h in range(8):
			what = f'{HASHES[h]} of {n} octets, then'
			s.feed(h, a, [n], 5)
			s.show(5, f'{h} {n}', f'{what} its state')
			s.load(b, 6)
			s.load(c, 7)
			s.update(h, 5, 6, 8)
			s.update(h, 5, 7, 9)
			s.update(h, 8, 7, 10)
			for place, m in ((8, a + b), (5, a), (9, a + c), (10, a + b + c), (8, a + b)):
				s.final(h, place, 2)
				s.show(2, wanted[h, m], f'{what} {len(m) - n}')
			s.show(5, f'{h} {n}', f'{what} its state again')
			front, behind = (
				rng.randbytes(rng.randrange(1, 20)),
				rng.randbytes(rng.randrange(20)),
			)
			s.load(front + b + behind, 6)
			s.update(h, 5, 6, 8, chunk_at=len(front), chunk_n=len(b))
			s.final(h, 8, 2)
			s.show(2, wanted[h, a + b], f'{what} a part of a chunk')
			# any octets make a state, so it can be loaded in the middle of others
			state = random_state(h, n)
			s.load(state, 5)
			s.load(front + state + behind, 6)
			span = {'state_at': len(front), 'state_n': len(state)}
			for place, more, key in ((5, {}, 'own'), (6, span, 'part')):
				s.update(h, place, 7, 8, **more)
				s.show(8, f'{h} {n} update', f'{what} {len(c)}, {key}')
				s.final(h, place, 2, **more)
				s.show(2, f'{h} {n} final', f'{what} the digest, {key}')
			# the chunk is the state itself
			s.update(h, 5, 5, 8)
			s.show(8, state_size(h, n + len(state)), f'{what} itself')


HUGE = [2**40, 2**40 + 1, 2**63, WORDS - 1025, WORDS - 1024, WORDS - 5, WORDS - 4]


def bad(s, count=12, huge=HUGE):
	"""Made-up states: refused for a wrong length, count or span, else there is some digest"""

	def both(h, what, place=0, **more):
		s.update(h, place, 1, 2, **more)
		s.refused(f'{HASHES[h]}, update: {what}')
		s.final(h, place, 2, **more)
		s.refused(f'{HASHES[h]}, final: {what}')

	s.load(b'abc', 1)
	for h in range(8):
		for n in {0, 1, 7, 8, 9, FIXED[h] - 1, FIXED[h] + 1, FIXED[h] + SIZE[h] + 1, 4000}:
			s.load(bytes(n), 0)
			both(h, f'{n} zeros')
		totals = (
			[0, 1, SIZE[h] - 1, SIZE[h], SIZE[h] + 1, 1024, 1025, 2048, 2049, 7169]
			if count
			else [0, SIZE[h], 3073]
		)
		for total in [
			*totals,
			*huge,
			*(rng.randrange(2 ** rng.randrange(1, 65)) for _ in range(count)),
		]:
			total = min(total, WORDS - 4)
			state = random_state(h, total)
			s.load(state, 0)
			s.update(h, 0, 1, 2)
			s.show(2, state_size(h, total + 3), f'{HASHES[h]}, a state behind {total} octets')
			s.final(h, 2, 3)
			s.show(3, digest_size(h), f'{HASHES[h]}, the digest behind {total} octets')
			s.load(rng.randbytes(1500), 4)
			s.update(h, 0, 4, 2)
			if total + 1500 < WORDS:
				s.show(
					2,
					state_size(h, total + 1500),
					f'{HASHES[h]}, a state behind {total} octets and 1500 more',
				)
			else:
				s.refused(f'{HASHES[h]}: {total} octets and 1500 more')
			n = len(state)
			spans = [
				(1, n),
				(0, n + 1),
				(n, n),
				(n + 1, 0),
				(ALL, n),
				(WORDS - n, n),
				(2**63, n),
				(0, 2**63),
				(1, ALL - 1),
				(0, n - 1),
				(1, n - 1),
			]
			for at, size in spans:
				# 1 octet further there may be a state too
				if (at, size) == (1, n - 1) and state_size(
					h, struct.unpack_from('<Q', state, 1)[0]
				) == size:
					continue
				both(h, f'the span {at} {size} of {n} octets', state_at=at, state_n=size)
			for at, size in (
				(0, 4),
				(3, 1),
				(4, 0),
				(1, 3),
				(ALL, 1),
				(ALL, 2),
				(0, 2**63),
				(WORDS - 2, 3),
			):
				s.update(h, 0, 1, 2, chunk_at=at, chunk_n=size)
				s.refused(f'{HASHES[h]}: the span {at} {size} of a chunk of 3 octets')
			s.load(state[:-1], 0)
			both(h, f'behind {total} octets, 1 too few')
			s.load(state + b'x', 0)
			both(h, f'behind {total} octets, 1 too many')
			for other in {
				total + 1,
				total - 1,
				total + 1024,
				total ^ (1 << 63),
				total ^ (1 << 11),
				total ^ 64,
				0,
				ALL,
			}:
				if 0 <= other < WORDS and state_size(h, other) != n:
					s.load(struct.pack('<Q', other) + state[8:], 0)
					both(h, f'{other} octets instead of {total}')


def far(s):
	"""The states and digests behind made-up counts at the limits of the counters: 2^32 bits, 2^32 parts, 2^64 bits, 2^64 octets"""
	messages = [rng.randbytes(n) for n in (0, 1, 64, 111, 112, 1024, 1025, 7169)]
	wanted = references(messages)
	for name, of in reference.OF.items():
		h = HASHES.index(name)
		for m in messages:
			got = of.final(of.update(of.update(of.new(), m[:100]), m[100:]))
			if got != wanted[h, m]:
				sys.exit(f'hash: reference.py: {name} of {len(m)} octets: {got.hex()}')
		for limit in (2**29, 2**32, 2**42, 2**61, 2**63, WORDS):
			for d in (-1500, -SIZE[h] - 1, -SIZE[h], -9, -1, 0, 1, SIZE[h], 1024):
				total = limit + d
				if total >= WORDS:
					continue
				state = random_state(h, total)
				chunk = rng.randbytes(min(rng.randrange(3000), ALL - total))
				what = f'{name} behind {total} octets'
				s.load(state, 0)
				s.load(chunk, 1)
				s.final(h, 0, 2)
				s.show(2, of.final(state), f'the digest of {what}')
				s.update(h, 0, 1, 2)
				state = of.update(state, chunk)
				s.show(2, state, f'the state of {what} and {len(chunk)} more')
				s.final(h, 2, 3)
				s.show(3, of.final(state), f'the digest of {what} and {len(chunk)} more')


def tiny(s):
	"""For the machine of the model, which does 25,000 steps in a second, 5000 for a block"""
	lengths(s, [150], 0, (-1,), True)
	s.load(b'abc', 1)
	for h in range(8):
		state = random_state(h, 7168 + SIZE[h])
		s.load(state, 0)
		s.update(h, 0, 1, 2)
		s.show(2, state_size(h, 7171 + SIZE[h]), f'{HASHES[h]}, a made-up state')
		s.update(h, 0, 1, 2, state_at=1)
		s.refused(f'{HASHES[h]}, a span that is too long')
		s.load(state[:-1], 0)
		s.final(h, 0, 2)
		s.refused(f'{HASHES[h]}, 1 octet too few')
	s.load(random_state(6, 7169), 0)
	s.final(6, 0, 2)
	s.show(2, 32, 'a made-up state of blake3-256 with 3 values on the stack')


def memory(s):
	"""All ways to a new object, with few steps"""
	s.load(b'abc', 1)
	for h in (0, 1, 2, 7):
		s.new(h, 0)
		s.update(h, 0, 1, 0)
		s.final(h, 0, 2)


def small(s):
	"""As tiny, but it takes the model 5 minutes"""
	lengths(s, [0, 1, 64, 65, 136, 137, 300], 0, (0, -1), True)
	lengths(s, [3073], 0, (1500,), True)
	again(s, (70,))
	bad(s, 0, [WORDS - 1025, WORDS - 5])


def speed(command, octets=64 << 20):
	data = rng.randbytes(octets)

	def seconds(h, hashed):
		s = Script()
		s.load(data, 1)
		if hashed:
			s.new(h, 0)
			s.update(h, 0, 1, 0)
			s.final(h, 0, 2)
		text = b''.join(s.out)
		best = None
		for _ in range(3):
			start = time.monotonic()
			subprocess.run(command, input=text, check=True)
			best = min(best or 1e9, time.monotonic() - start)
		return best

	base = seconds(0, False)
	for h in (0, 1, 2, 3, 4, 5, 6, 7):
		print(f'{HASHES[h]}: {octets / 1e6 / (seconds(h, True) - base):.0f} MB/s')


SUITES = {
	'vectors': vectors,
	'monte-carlo': monte_carlo,
	'lengths': lengths,
	'again': again,
	'bad': bad,
	'far': far,
	'tiny': tiny,
	'small': small,
}


def main():
	names, command = sys.argv[1], sys.argv[2:]
	if names == 'speed':
		return speed(command)
	if names == 'memory':
		s = Script()
		memory(s)
		return subprocess.run(command, input=b''.join(s.out), check=True)
	for name in names.split(','):
		s = Script()
		SUITES[name](s)
		s.check(command, name)


main()
