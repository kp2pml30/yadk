"""SHA-2 and BLAKE3 from any state of libs/yair/hash on, by the texts of FIPS 180-4 and BLAKE3, for counts that no message of a test reaches"""

import math
import struct

IV = (
	0x6A09E667,
	0xBB67AE85,
	0x3C6EF372,
	0xA54FF53A,
	0x510E527F,
	0x9B05688C,
	0x1F83D9AB,
	0x5BE0CD19,
)
PRIMES = [n for n in range(2, 410) if all(n % k for k in range(2, math.isqrt(n) + 1))]
START, END, PARENT, ROOT = 1, 2, 4, 8


def cube_root(n):
	low, high = 0, n
	while low < high:
		middle = (low + high + 1) // 2
		low, high = (middle, high) if middle**3 <= n else (low, middle - 1)
	return low


class Sha2:
	def __init__(self, bits):
		self.bits, self.mask, self.size = bits, 2**bits - 1, 2 * bits
		self.words = '8I' if bits == 32 else '8Q'
		self.fixed = 8 + bits
		self.rounds = 64 if bits == 32 else 80
		self.k = [cube_root(p << 3 * bits) & self.mask for p in PRIMES[: self.rounds]]
		self.turns = (
			((7, 18), 3, (17, 19), 10, (6, 11, 25), (2, 13, 22))
			if bits == 32
			else ((1, 8), 7, (19, 61), 6, (14, 18, 41), (28, 34, 39))
		)

	def right(self, x, by):
		r = 0
		for n in by:
			r ^= x >> n | x << self.bits - n
		return r & self.mask

	def compress(self, value, block):
		w = list(struct.unpack('>16' + self.words[1], block))
		s0, by0, s1, by1, e1, e0 = self.turns
		for i in range(16, self.rounds):
			w.append(
				(
					w[i - 16]
					+ (self.right(w[i - 15], s0) ^ w[i - 15] >> by0)
					+ w[i - 7]
					+ (self.right(w[i - 2], s1) ^ w[i - 2] >> by1)
				)
				& self.mask
			)
		a, b, c, d, e, f, g, h = value
		for k, x in zip(self.k, w):
			one = h + self.right(e, e1) + (e & f ^ ~e & g) + k + x
			two = self.right(a, e0) + (a & b ^ a & c ^ b & c)
			a, b, c, d, e, f, g, h = one + two & self.mask, a, b, c, d + one & self.mask, e, f, g
		return [x + y & self.mask for x, y in zip(value, (a, b, c, d, e, f, g, h))]

	def new(self):
		return struct.pack(
			'<Q' + self.words,
			0,
			*(math.isqrt(p << 2 * self.bits) & self.mask for p in PRIMES[:8]),
		)

	def read(self, state):
		total, *value = struct.unpack_from('<Q' + self.words, state)
		return total, value, state[self.fixed :]

	def update(self, state, chunk):
		total, value, waits = self.read(state)
		waits += chunk
		while len(waits) > self.size:
			value, waits = self.compress(value, waits[: self.size]), waits[self.size :]
		return struct.pack('<Q' + self.words, total + len(chunk), *value) + waits

	def final(self, state):
		total, value, waits = self.read(state)
		count = self.bits // 4
		waits += b'\x80' + bytes(-(len(waits) + 1 + count) % self.size)
		waits += (total * 8 % 2 ** (2 * self.bits)).to_bytes(count, 'big')
		for i in range(0, len(waits), self.size):
			value = self.compress(value, waits[i : i + self.size])
		return struct.pack('>' + self.words, *value)


class Blake3:
	def __init__(self, out):
		self.out = out

	@staticmethod
	def compress(value, block, number, size, flags):
		m = struct.unpack('<16I', block)
		v = [*value, *IV[:4], number % 2**32, number >> 32, size, flags]

		def quarter(a, b, c, d, x, y):
			for more, by_d, by_b in ((x, 16, 12), (y, 8, 7)):
				v[a] = (v[a] + v[b] + more) % 2**32
				v[d] ^= v[a]
				v[d] = (v[d] >> by_d | v[d] << 32 - by_d) % 2**32
				v[c] = (v[c] + v[d]) % 2**32
				v[b] ^= v[c]
				v[b] = (v[b] >> by_b | v[b] << 32 - by_b) % 2**32

		for _ in range(7):
			for i in range(4):
				quarter(i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1])
			for i in range(4):
				quarter(
					i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i]
				)
			m = [m[i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
		return [v[i] ^ v[i + 8] for i in range(8)] + [v[i + 8] ^ value[i] for i in range(8)]

	def new(self):
		return struct.pack('<Q8I', 0, *IV)

	def read(self, state):
		total, *value = struct.unpack_from('<Q8I', state)
		fixed = 40 + 32 * (max(total - 1, 0) >> 10).bit_count()
		return total, value, [state[i : i + 32] for i in range(40, fixed, 32)], state[fixed:]

	def update(self, state, chunk):
		total, value, stack, waits = self.read(state)
		at = total - len(waits)
		waits += chunk
		while len(waits) > 64:
			flags = START * (at % 1024 == 0) + END * (at % 1024 == 960)
			value = self.compress(value, waits[:64], at >> 10, 64, flags)[:8]
			at, waits = at + 64, waits[64:]
			if at % 1024 == 0:
				number = at >> 10
				while number % 2 == 0:
					both = stack.pop() + struct.pack('<8I', *value)
					value = self.compress(IV, both, 0, 64, PARENT)[:8]
					number >>= 1
				stack.append(struct.pack('<8I', *value))
				value = IV
		return struct.pack('<Q8I', total + len(chunk), *value) + b''.join(stack) + waits

	def final(self, state):
		total, value, stack, waits = self.read(state)
		at = total - len(waits)
		flags = START * (at % 1024 == 0) + END + ROOT * (not stack)
		value = self.compress(
			value, waits + bytes(64 - len(waits)), at >> 10, len(waits), flags
		)
		while stack:
			both = stack.pop() + struct.pack('<8I', *value[:8])
			value = self.compress(IV, both, 0, 64, PARENT + ROOT * (not stack))
		return struct.pack('<16I', *value)[: self.out]


OF = {'sha2-256': Sha2(32), 'sha2-512': Sha2(64), 'blake3-256': Blake3(32), 'blake3-512': Blake3(64)}
