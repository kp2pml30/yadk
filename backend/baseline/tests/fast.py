# Fast ELFs against those without the flag: exit status and stdout of small programs that are hard for the registers, and of random ones of the ranks 0 and 1
# Usage: fast.py BASELINE DIR COUNT SEED. The random programs have the seeds SEED, SEED + 1 and so on, so `fast.py BASELINE DIR 1 SEED` is 1 of them alone
import copy
import os
import random
import re
import resource
import struct
import subprocess
import sys
from enum import IntEnum
from pathlib import Path
from typing import NamedTuple

# the width of a parameter that is an object
ANY = 1 << 63


# the numbers in rank 0, or those of the ops that only rank 1 has
class Op(IntEnum):
	BLOCK, CONST, ADDRESS, ADD, SUB, EQ, LTU, ZEXT, TRUNC, SHL, LSHR, TO_WORD, TO_CODE, LOAD, STORE = range(15)
	CALL, WRITE, MMAP, BRANCH, JUMP, JUMP_INDIRECT, EXIT, MUL, DIVU, REMU, AND, OR, XOR = range(16, 29)
	SHL_BY, LSHR_BY, ASHR_BY, ASHR, LTS, SEXT, DIVS, REMS = range(29, 37)
	EMPTY, GET, SET, GET_OCTETS, PUT_OCTETS, NEW = range(74, 80)
	SEAL, UNSEAL, WRAP, IS_SMALL, UNWRAP = range(112, 117)
	FLOAT_2, FLOAT_COMPARE = range(118, 120)
	CAS, UPDATE, FENCE = range(125, 128)


class Type(NamedTuple):
	kind: str
	# the width of a word, the place that an address is away from the start of its area, or the block of a code address
	n: int = 0


class Value(NamedTuple):
	name: int
	type: Type


# the fields are numbers or, where the op reads a name, a Value. `to` is the Value that the op sets
class Record(NamedTuple):
	op: Op
	n: int = 0
	a: int | Value = 0
	b: int | Value = 0
	c: int | Value = 0
	d: int | Value = 0
	v: int = 0
	rest: tuple = ()
	to: Value | None = None


# what follows a branch
class Arms(NamedTuple):
	first: list
	between: list
	second: list


class Block(NamedTuple):
	number: int
	parameters: list
	body: list


class Program(NamedTuple):
	rank: int
	small: int
	blocks: list


# -- Records

def number_in(op, rank):
	if op < 37:
		return op + 37 * rank
	if op >= 125:
		return op + 3 * rank
	return op + 4 * rank if op >= 117 else int(op)


def octets(rank, small, records):
	words = [1, sum(r.op == Op.BLOCK for r in records), rank, 0, 0, small, 0, 0]
	for r in records:
		a, b, c, d, *rest = (x.name if isinstance(x, Value) else x for x in (r.to or r.a, r.b, r.c, r.d, *r.rest))
		words += [number_in(r.op, rank), r.n, len(rest), a, b, c, d, r.v, *rest]
	return struct.pack(f'<{len(words)}Q', *words)


def with_header(data, at, value):
	return data[: 8 * at] + struct.pack('<Q', value) + data[8 * at + 8 :]


def flat(blocks):
	for block in blocks:
		yield Record(Op.BLOCK, b=block.number, rest=tuple(width_of(t) for t in block.parameters))
		yield from flat_body(block.body)


def flat_body(body):
	for x in body:
		if isinstance(x, Arms):
			yield from flat_body(x.first)
			yield from flat(x.between)
			yield from flat_body(x.second)
		else:
			yield x


def octets_of(program):
	return octets(program.rank, program.small, list(flat(program.blocks)))


def show(data):
	words = struct.unpack(f'<{len(data) // 8}Q', data)
	rank, at = words[2], 8
	names = {number_in(op, rank): op.name.lower().replace('_', '-') for op in Op}
	print(f'rank {rank}, small {words[5]}, {words[1]} blocks')
	while at < len(words):
		op, n, e, *fields = words[at : at + 8]
		rest = words[at + 8 : at + 8 + e]
		at += 8 + e
		line = [names[op], *(f'{k}={x}' for k, x in zip('nabcdv', (n, *fields)) if x)]
		if rest:
			line.append('[' + ' '.join('any' if x == ANY else str(x) for x in rest) + ']')
		print(('' if names[op] == 'block' else '\t') + ' '.join(line))


# -- Small programs

class Case(NamedTuple):
	name: str
	records: list
	rank: int = 0
	small: int = 0
	end: str = 'ran'


def block(b, *widths):
	return Record(Op.BLOCK, b=b, rest=widths)


def const(a, v, n=64):
	return Record(Op.CONST, n, a, v=v)


def trunc(a, b, n):
	return Record(Op.TRUNC, n, a, b)


def leave(b):
	return Record(Op.EXIT, b=b)


def leaving(b, status, *widths):
	return [block(b, *widths), const(20, status), leave(20)]


# block 1 gets an object with 2 slots, seals the empty object into it for block 6 and unseals it for the block `b`: block 2 is for success, 5 for failure
def unsealing(b, *before):
	return [
		block(0), const(1, 2), const(2, 0), Record(Op.NEW, a=1, b=2, c=1, d=5),
		block(1, ANY), Record(Op.EMPTY, a=2), Record(Op.SEAL, b=6, c=1, d=2), const(3, 0), *before, Record(Op.UNSEAL, a=1, b=b, c=2, d=5),
		*leaving(2, 20, ANY), *leaving(3, 21), *leaving(4, 22), *leaving(5, 23),
	]


def result_is_2nd_operand(op, n):
	width = n or 32
	made = [const(1, 9, 32), trunc(2, 1, width), const(3, 7, 32), trunc(4, 3, width)]
	return [block(0), *made, Record(op, n, 4, 2, 4), trunc(5, 1, width), leave(4)]


def cases():
	return [
		# the 2nd arm alone reads the condition again
		Case('condition-again', [
			block(0), const(1, 0), trunc(2, 1, 1), Record(Op.BRANCH, b=2),
			leave(1),
			const(4, 5), trunc(5, 4, 8), Record(Op.BRANCH, b=2),
			leave(4),
			leave(1),
		]),
		# the result has the name of the 2nd operand
		Case('2nd-operand-sub', result_is_2nd_operand(Op.SUB, 8)),
		# the same for an op whose operands may be swapped
		Case('2nd-operand-add', result_is_2nd_operand(Op.ADD, 8)),
		# for a product
		Case('2nd-operand-mul', result_is_2nd_operand(Op.MUL, 32)),
		# for an op that has no width of its own
		Case('2nd-operand-xor', result_is_2nd_operand(Op.XOR, 0)),
		# for a shift, whose 2nd operand has to be in cl
		Case('2nd-operand-shl-by', result_is_2nd_operand(Op.SHL_BY, 32)),
		# for a quotient, which comes in rax
		Case('2nd-operand-divu', result_is_2nd_operand(Op.DIVU, 0)),
		# for a rest with a sign, which comes in rdx
		Case('2nd-operand-rems', result_is_2nd_operand(Op.REMS, 32)),
		# the address of the new memory has the name of its size
		Case('mmap-size', [
			block(0), const(1, 4096), Record(Op.MMAP, a=1, b=1), const(2, 7), trunc(3, 2, 8), Record(Op.STORE, 1, b=1, c=3),
			trunc(5, 2, 8), Record(Op.LOAD, 1, 4, 1), leave(4),
		]),
		# a block stands between a 1st arm that only jumps and the 2nd one
		Case('block-between', [
			block(0), const(1, 0), trunc(2, 1, 1), Record(Op.BRANCH, b=2),
			Record(Op.JUMP, b=1),
			*leaving(2, 40),
			const(3, 50), leave(3),
			*leaving(1, 30),
		]),
		# a block that only jumps to the one behind it has an address of its own
		Case('addresses', [
			block(0), Record(Op.ADDRESS, a=1, b=1), Record(Op.ADDRESS, a=2, b=2), Record(Op.EQ, a=3, b=1, c=2), Record(Op.ZEXT, 64, 4, 3), leave(4),
			block(1), Record(Op.JUMP, b=2),
			*leaving(2, 9),
		]),
		# so has one that stands for a list of unsealers
		Case('unseal-jump', [*unsealing(7), block(6), Record(Op.JUMP, b=7), *leaving(7, 25)], rank=1),
		# an object is unsealed for another block than it is sealed for
		Case('unseal-other', [*unsealing(7), *leaving(6, 24), *leaving(7, 25)], rank=1),
		# an object is unsealed for its block
		Case('unseal-same', [*unsealing(6), *leaving(6, 24), *leaving(7, 25)], rank=1),
		# a register is free after its last use right in front of the op that unseals
		Case('unseal-free', [*unsealing(6, trunc(4, 3, 8)), *leaving(6, 24), *leaving(7, 25)], rank=1),
		# the same where the object may be a small integer
		Case('unseal-small', [*unsealing(6, trunc(4, 3, 8)), *leaving(6, 24), *leaving(7, 25)], rank=1, small=1),
		# an object that holds another one but isn't sealed is unsealed
		Case('unseal-plain', [
			block(0), const(1, 2), const(2, 0), Record(Op.NEW, a=1, b=2, c=1, d=4),
			block(1, ANY), const(2, 0), Record(Op.EMPTY, a=3), Record(Op.SET, b=1, c=2, d=3),
			const(5, 6), trunc(6, 5, 8), trunc(7, 5, 8), Record(Op.UNSEAL, a=1, b=3, c=2, d=4),
			*leaving(2, 20, ANY), *leaving(3, 21), *leaving(4, 22),
		], rank=1),
		# the numbers of slots and octets of a new object are no constants
		Case('new-unknown', [
			block(0), const(3, 4096), Record(Op.MMAP, a=3, b=3), Record(Op.LOAD, 8, 4, 3),
			const(5, 3), Record(Op.ADD, 64, 1, 4, 5), const(6, 16), Record(Op.ADD, 64, 2, 4, 6), Record(Op.NEW, a=1, b=2, c=1, d=2),
			block(1, ANY), const(2, 0), const(3, 77), Record(Op.PUT_OCTETS, 8, b=1, c=2, d=3), Record(Op.GET_OCTETS, 8, 4, 1, 2), leave(4),
			*leaving(2, 21),
		], rank=1),
		# a name far above the largest one is refused
		Case('name-too-high', [
			block(0), const(1, 0), Record(Op.EQ, a=2, b=1, c=1), Record(Op.EQ, a=3, b=2, c=1 << 59), leave(3),
		], end='refused'),
	]


# -- Random programs

def word(n):
	return Type('word', n)


# an address in the area that all blocks share
def data(at):
	return Type('data', at)


# an address in a page of its own
def page(at):
	return Type('page', at)


# a word that is neither 0 nor -1
def divisor(n):
	return Type('divisor', n)


# how many loops may still be taken
FUEL = Type('fuel')
SIZE = Type('size')
FILE = Type('file')
# a multiple of 8 below 128
INDEX = Type('index')
OBJECT = Type('object')
# an object with 2 slots and 32 octets
LARGE = Type('large')

WIDTHS = [64, 64, 64, 32, 32, 32, 8, 1, 17, 30]
NUMBERS = [
	*(0, 0, 1, 2, 7, 8, 127, 128, 255, 2**31 - 1, 2**31, 2**31 + 1, 2**32 - 1, 2**32, 2**63 - 1, 2**63),
	*(2**64 - 1, 2**64 - 128, 2**64 - 1 - 2**31),
]
OFFSETS = [
	*(0, 8, 16, 120, 124, 127, 128, 129, 136, -1, -8, -127, -128, -129, -136),
	*(2**31 - 8, 2**31 - 1, 2**31, 2**31 + 8, -(2**31) - 8, -(2**31), -(2**31) + 1),
]
SHIFTS = [0, 1, 3, 31, 32, 63, 64, 70]
LINUX_WRITE = 1


def width_of(t):
	if t in (OBJECT, LARGE):
		return ANY
	return t.n if t.kind == 'word' else 64


# a name that an op was to read is set again meanwhile
class Lost(Exception):
	pass


# there is no way on for this program
class Stuck(Exception):
	pass


# what is random once for a program
class Style:
	def __init__(self, r):
		self.rank = r.choice([0, 0, 1])
		self.small = int(self.rank == 1 and r.random() < 0.3)
		self.high_names = r.random() < 0.3
		# how often an op takes a name that is set already
		self.reuse = r.choice([0, 0.1, 0.5])
		self.steps = r.choice([3, 8, 20])
		self.last_block = r.randint(3, 9)
		self.lowest_name = self.rank
		self.names_end = 4092 if self.rank else 4095


# the records of a block, or of an arm in it, up to now
class Body:
	def __init__(self, r, style, parameters):
		self.r = r
		self.style = style
		self.records = []
		self.types = {i + 1: t for i, t in enumerate(parameters)}
		self.last = None
		# shared by the arms
		self.used = set(self.types)
		self.base = self.first(data(0))
		self.fuel = self.first(FUEL)

	def arm(self):
		arm = copy.copy(self)
		arm.records = []
		arm.types = dict(self.types)
		return arm

	# -- names

	def values(self, t):
		return [Value(name, t) for name, other in self.types.items() if other == t]

	def first(self, t):
		return next(iter(self.values(t)), None)

	def words(self):
		return [Value(name, t) for name, t in self.types.items() if t.kind == 'word']

	def fresh_name(self):
		r, style = self.r, self.style
		kept = {x.name for x in (self.base, self.fuel) if x}
		if r.random() < style.reuse:
			names = [name for name in self.types if name not in kept]
			if names:
				return r.choice(names)
		for _ in range(100):
			if style.high_names and r.random() < 0.5:
				name = style.names_end - 1 - r.randrange(12)
			else:
				name = style.lowest_name + r.randrange(60 if style.reuse else 4000)
			if name not in kept and (style.reuse or name not in self.used):
				return name
		raise Stuck

	def emit(self, op, to=None, b=0, c=0, d=0, *, a=0, n=0, v=0, rest=(), name=None):
		for x in (a, b, c, d, *rest):
			if isinstance(x, Value) and self.types.get(x.name) != x.type:
				raise Lost
		if to is None:
			self.records.append(Record(op, n, a, b, c, d, v, tuple(rest)))
			return None
		value = Value(self.fresh_name() if name is None else name, to)
		self.records.append(Record(op, n, a, b, c, d, v, tuple(rest), value))
		self.used.add(value.name)
		self.types[value.name] = to
		self.last = value
		return value

	# what `make` gives, once no name that it needs is lost
	def surely(self, make):
		for _ in range(50):
			try:
				return make()
			except Lost:
				pass
		raise Stuck

	# -- values

	def random_word(self):
		return word(self.r.choice(WIDTHS))

	def random_number(self, n):
		r = self.r
		return r.choice([*NUMBERS, r.getrandbits(64), r.getrandbits(8)]) % 2**n

	# the type of a word that is there, mostly
	def some_word(self):
		words = self.words()
		return self.r.choice(words).type if words and self.r.random() < 0.8 else self.random_word()

	def const(self, n, v, to=None, name=None):
		return self.emit(Op.CONST, to or word(n), n=n, v=v, name=name)

	def pick(self, t):
		values = self.values(t)
		if self.last in values and self.r.random() < 0.4:
			return self.last
		if values and self.r.random() < 0.85:
			return self.r.choice(values)
		return self.make(t)

	def pick_two(self, t):
		x = self.pick(t)
		y = self.pick(t) if self.r.random() < 0.9 else x
		return (x, y) if self.r.random() < 0.7 else (y, x)

	def pick_argument(self, t):
		values = self.values(t)
		return self.r.choice(values) if values else self.make(t)

	def make(self, t):
		if t.kind == 'word':
			return self.make_word(t)
		if t.kind == 'data':
			return self.address(t.n)
		assert t == OBJECT
		return self.emit(Op.EMPTY, OBJECT)

	def make_word(self, t):
		words = self.words()
		if not words or self.r.random() < 0.4:
			return self.const(t.n, self.random_number(t.n))
		x = self.r.choice(words)
		return self.emit(Op.ZEXT if t.n >= x.type.n else Op.TRUNC, t, x, n=t.n)

	def address(self, at):
		r = self.r
		if at == 0 and r.random() < 0.3:
			return self.base
		others = [Value(name, t) for name, t in self.types.items() if t.kind == 'data']
		start = self.base if r.random() < 0.5 else r.choice(others)
		distance = at - start.type.n
		offset = self.const(64, abs(distance))
		return self.emit(Op.SUB if distance < 0 else Op.ADD, data(at), start, offset, n=64)

	def random_address(self):
		return self.address(self.r.choice([*OFFSETS, self.r.randrange(-256, 256)]))

	# -- steps

	def step(self):
		if self.style.rank and self.r.random() < 0.15:
			step = Body.object_step
		else:
			step = self.r.choices(list(STEPS), STEPS.values())[0]
		try:
			step(self)
		except Lost:
			pass

	def arithmetic(self):
		r = self.r
		t = self.random_word() if r.random() < 0.3 else word(r.choice([32, 64]))
		x, y = self.pick_two(t)
		self.emit(r.choice([Op.ADD, Op.ADD, Op.SUB, Op.SUB, Op.MUL]), t, x, y, n=t.n)

	def add_constant(self):
		n = self.r.choice([32, 64])
		x = self.pick(word(n))
		y = self.const(n, self.random_number(n))
		self.emit(self.r.choice([Op.ADD, Op.SUB]), word(n), x, y, n=n)

	def logic(self):
		t = self.some_word()
		x, y = self.pick_two(t)
		self.emit(self.r.choice([Op.AND, Op.OR, Op.XOR]), t, x, y)

	def comparison(self):
		r = self.r
		t = self.some_word()
		x, y = self.pick_two(t)
		if t.n in (32, 64) and r.random() < 0.5:
			result = self.emit(Op.LTS, word(1), x, y, n=t.n)
		else:
			result = self.emit(r.choice([Op.EQ, Op.LTU]), word(1), x, y)
		# its opposite, and that of this
		while r.random() < 0.4:
			x = result if r.random() < 0.9 else self.pick(word(1))
			y = self.const(1, 0 if r.random() < 0.9 else 1)
			result = self.emit(Op.EQ, word(1), x, y)

	def shift(self):
		n = self.r.choice([32, 64])
		x, y = self.pick_two(word(n))
		self.emit(self.r.choice([Op.SHL_BY, Op.LSHR_BY, Op.ASHR_BY]), word(n), x, y, n=n)

	def shift_by_number(self):
		r = self.r
		x = self.pick(self.some_word())
		v = r.choice([*SHIFTS, r.randrange(64)])
		if r.random() < 0.5:
			self.emit(Op.SHL, x.type, x, n=x.type.n, v=v)
		else:
			self.emit(Op.LSHR, x.type, x, v=v)

	def sign(self):
		n = self.r.choice([32, 64])
		x = self.pick(word(n))
		if n == 32 and self.r.random() < 0.5:
			self.emit(Op.SEXT, word(64), x, n=64)
		else:
			self.emit(Op.ASHR, word(n), x, n=n, v=self.r.randrange(70))

	def division(self):
		r = self.r
		n = r.choice([32, 64])
		y = self.pick(word(n))
		x = self.pick(word(n))
		one = self.const(n, 1)
		if r.random() < 0.5:
			y = self.emit(Op.OR, divisor(n), y, one)
			self.emit(r.choice([Op.DIVU, Op.REMU]), word(n), x, y)
			return
		y = self.emit(Op.OR, word(n), y, one)
		most = self.const(n, 2 ** (n - 1) - 1)
		y = self.emit(Op.AND, divisor(n), y, most)
		self.emit(r.choice([Op.DIVS, Op.REMS]), word(n), x, y, n=n)

	def convert(self):
		self.make_word(self.random_word())

	def load(self):
		address = self.random_address() if self.r.random() < 0.9 else self.pick(data(0))
		for _ in range(self.r.choice([1, 1, 1, 2])):
			n = self.r.choice([1, 2, 4, 8])
			self.emit(Op.LOAD, word(8 * n), address, n=n)

	def store(self):
		n = self.r.choice([1, 2, 4, 8])
		x = self.pick(word(8 * n))
		self.emit(Op.STORE, None, self.random_address(), x, n=n)

	# with an order the address has to be a multiple of the size. 1 to 4 are `rlx`, `acq`, `rel` and `acq_rel`, and 5 is `sc`
	def atomic(self):
		r = self.r
		n = r.choice([1, 2, 4, 8])
		t = word(8 * n)
		at = r.choice([*OFFSETS, r.randrange(-256, 256)])
		address = self.address(at - at % n)
		order = r.randint(1, 4)
		kind = r.choice(['load', 'store', 'cas', 'cas', 'update', 'update', 'update', 'fence'])
		if kind == 'load':
			self.emit(Op.LOAD, t, address, n=n, v=r.choice([1, 2]))
		elif kind == 'store':
			self.emit(Op.STORE, None, address, self.pick(t), n=n, v=r.choice([1, 3]))
		elif kind == 'cas':
			# one that stores, mostly
			old = self.emit(Op.LOAD, t, address, n=n) if r.random() < 0.7 else self.pick(t)
			self.emit(Op.CAS, t, address, old, self.pick(t), n=n, v=order + 8 * r.choice([1, 2]))
		elif kind == 'update':
			self.emit(Op.UPDATE, t, address, self.pick(t), n=n, v=order + 8 * r.randrange(4))
		else:
			self.emit(Op.FENCE, v=r.randint(2, 5))

	def load_at_index(self):
		x = self.pick(word(64))
		mask = self.const(64, 0x78)
		index = self.emit(Op.AND, INDEX, x, mask)
		address = self.emit(Op.ADD, data(8), self.base, index, n=64)
		self.emit(Op.LOAD, word(64), address, n=8)

	def new_page(self):
		size = self.const(64, 4096, SIZE)
		start = self.emit(Op.MMAP, page(0), size)
		x = self.pick(word(64))
		offset = self.const(64, 8)
		address = self.emit(Op.ADD, page(8), start, offset, n=64)
		self.emit(Op.STORE, None, address, x, n=8)
		self.emit(Op.LOAD, word(64), address, n=8)

	def write(self):
		r = self.r
		address = self.address(r.choice([0, 8, 64]))
		file = self.const(64, r.choice([1, 1, 77]), FILE)
		size = self.const(64, r.choice([0, 1, 8, 16]), SIZE)
		kind = r.choice(['write', 'write', 'write', 'call', 'call', 'call with 4'])
		if kind == 'write':
			self.emit(Op.WRITE, word(64), file, address, size)
		else:
			rest = [self.pick(word(64))] if kind == 'call with 4' else []
			self.emit(Op.CALL, word(64), file, address, size, v=LINUX_WRITE, rest=rest)

	def floats(self):
		n = self.r.choice([32, 64])
		x, y = self.pick_two(word(n))
		if self.r.random() < 0.5:
			self.emit(Op.FLOAT_2, word(n), x, y, n=n, v=self.r.randrange(4))
		else:
			self.emit(Op.FLOAT_COMPARE, word(1), x, y, n=n, v=self.r.randrange(6))

	def object_step(self):
		large = self.values(LARGE)
		if self.style.small and (not large or self.r.random() < 0.5):
			self.small_integer()
		elif large:
			self.r.choice([Body.slot, Body.octets])(self, self.r.choice(large))

	def small_integer(self):
		kind = self.r.random()
		if kind < 0.4:
			self.emit(Op.WRAP, OBJECT, self.pick(word(30)))
		elif kind < 0.7:
			self.emit(Op.IS_SMALL, word(1), self.pick(OBJECT))
		else:
			self.emit(Op.UNWRAP, word(30), self.pick(OBJECT))

	def slot(self, large):
		at = self.const(64, self.r.randrange(2))
		if self.r.random() < 0.5:
			self.emit(Op.GET, OBJECT, large, at)
		else:
			self.emit(Op.SET, None, large, at, self.pick(OBJECT))

	def octets(self, large):
		n = self.r.choice([1, 2, 4, 8])
		at = self.const(64, self.r.choice([0, 0, 8, 16, 24]))
		if self.r.random() < 0.5:
			self.emit(Op.GET_OCTETS, word(8 * n), large, at, n=n)
		else:
			self.emit(Op.PUT_OCTETS, None, large, at, self.pick(word(8 * n)), n=n)


# how often each step is taken
STEPS = {
	Body.arithmetic: 16,
	Body.add_constant: 6,
	Body.logic: 8,
	Body.comparison: 12,
	Body.shift: 8,
	Body.shift_by_number: 6,
	Body.sign: 4,
	Body.division: 6,
	Body.convert: 6,
	Body.load: 10,
	Body.store: 10,
	Body.atomic: 8,
	Body.load_at_index: 2,
	Body.new_page: 1,
	Body.write: 2,
	Body.floats: 1,
}


# the blocks 1 to `last` in a random order behind block 0. Jumps go to higher numbers, but for those of a loop, which take fuel
class Maker:
	def __init__(self, r):
		self.r = r
		self.style = Style(r)
		self.last = self.style.last_block
		# the blocks that get a new object, which only NEW goes to
		self.takers = {b for b in range(2, self.last) if self.style.rank and r.random() < 0.4}
		self.parameters = {b: self.random_parameters(b) for b in range(1, self.last + 1)}
		self.waiting = list(self.parameters)
		r.shuffle(self.waiting)
		# how many blocks are open around this one
		self.nested = 0

	def random_parameters(self, b):
		r = self.r
		l = [LARGE] if b in self.takers else []
		l += [data(0), FUEL]
		l += [word(r.choice(WIDTHS)) for _ in range(r.choice([0, 2, 5, 9, 12, 14, 20]))]
		if r.random() < 0.3:
			l.append(data(r.choice([8, 120, -128, -200])))
		if self.style.rank and b != self.last:
			l += [OBJECT] * r.choice([0, 0, 1, 3])
		return l

	def program(self):
		blocks = [self.start()]
		while self.waiting:
			blocks.append(self.block(self.waiting.pop()))
		return Program(self.style.rank, self.style.small, blocks)

	def start(self):
		body = Body(self.r, self.style, [])
		size = body.const(64, 1 << 33, SIZE, name=1)
		start = body.emit(Op.MMAP, Type('start'), size, name=2)
		half = body.const(64, 1 << 32, SIZE, name=3)
		body.base = body.emit(Op.ADD, data(0), start, half, n=64, name=4)
		body.fuel = body.const(64, self.r.choice([0, 3, 20]), FUEL, name=5)
		self.jump(body, self.later_block(0))
		return Block(0, [], body.records)

	def block(self, b):
		body = Body(self.r, self.style, self.parameters[b])
		if b == self.last:
			self.print_words(body)
		else:
			self.fill(body, b, 0, self.r.randint(0, self.style.steps))
		return Block(b, self.parameters[b], body.records)

	# the last block writes its words and what is around the base
	def print_words(self, body):
		high = self.style.names_end
		for x in body.words():
			at = 512 + 8 * x.name
			wide = x if x.type.n == 64 else body.emit(Op.ZEXT, word(64), x, n=64, name=high - 1)
			offset = body.const(64, at, name=high - 2)
			address = body.emit(Op.ADD, data(at), body.base, offset, n=64, name=high - 3)
			body.emit(Op.STORE, None, address, wide, n=8)
		file = body.const(64, 1, FILE, name=200)
		before = body.const(64, 256, name=201)
		size = body.const(64, 1024, SIZE, name=202)
		address = body.emit(Op.SUB, data(-256), body.base, before, n=64, name=203)
		body.emit(Op.WRITE, word(64), file, address, size, name=204)
		body.emit(Op.EXIT, None, body.const(64, 7, name=205))

	def fill(self, body, b, depth, steps):
		for _ in range(steps):
			body.step()
		self.end(body, b, depth)

	# -- ends

	def end(self, body, b, depth):
		kind = self.r.random()
		takers = [c for c in self.takers if c > b]
		if kind < 0.55 and depth < 4:
			self.branch(body, b, depth)
		elif kind < 0.7 and takers:
			body.surely(lambda: self.new(body, self.r.choice(takers)))
		elif kind < 0.92:
			self.jump(body, self.later_block(b))
		else:
			self.loop(body)

	def later_block(self, b):
		return self.r.choice([c for c in self.parameters if c > b and c not in self.takers] or [self.last])

	def arguments(self, body, parameters):
		return [body.pick_argument(t) for t in parameters]

	def jump(self, body, b):
		body.surely(lambda: self.try_jump(body, b))

	def try_jump(self, body, b):
		arguments = self.arguments(body, self.parameters[b])
		if self.r.random() >= 0.12:
			body.emit(Op.JUMP, None, b, rest=arguments)
			return
		code = body.emit(Op.ADDRESS, Type('code', b), b)
		if self.style.rank == 0 and self.r.random() < 0.3:
			as_word = body.emit(Op.TO_WORD, Type('code as a word', b), code)
			code = body.emit(Op.TO_CODE, Type('code', b), as_word)
		body.emit(Op.JUMP_INDIRECT, None, code, rest=arguments)

	def new(self, body, b):
		slots = body.const(64, 2)
		size = body.const(64, 32)
		# the 1st parameter is the object
		success = self.arguments(body, self.parameters[b][1:])
		failure = self.arguments(body, self.parameters[self.last])
		body.emit(Op.NEW, None, size, b, self.last, a=slots, v=len(success), rest=success + failure)

	def branch(self, body, b, depth):
		conditions = body.values(word(1))
		condition = body.last if body.last in conditions and self.r.random() < 0.7 else body.pick(word(1))

		def fill(arm):
			self.fill(arm, b, depth + 1, self.r.choice([0, 0, 2, 5]))

		self.arms(body, condition, fill, fill)

	def loop(self, body):
		zero = body.const(64, 0)
		is_empty = body.emit(Op.EQ, word(1), body.fuel, zero)
		self.arms(body, is_empty, lambda arm: self.jump(arm, self.last), self.jump_with_less_fuel)

	def jump_with_less_fuel(self, body):
		one = body.const(64, 1)
		less = body.emit(Op.SUB, FUEL, body.fuel, one, n=64)
		del body.types[body.fuel.name]
		body.fuel = less
		self.jump(body, self.later_block(0))

	def arms(self, body, condition, fill_first, fill_second):
		body.emit(Op.BRANCH, None, condition)
		first, second = body.arm(), body.arm()
		fill_first(first)
		between = self.blocks_between()
		fill_second(second)
		body.records.append(Arms(first.records, between, second.records))

	def blocks_between(self):
		if not self.waiting or self.nested == 3 or self.r.random() >= 0.2:
			return []
		self.nested += 1
		block = self.block(self.waiting.pop())
		self.nested -= 1
		return [block]


def random_program(seed):
	for attempt in range(50):
		try:
			return Maker(random.Random(f'{seed} {attempt}')).program()
		except Stuck:
			pass
	sys.exit(f'fast: no program for the seed {seed}')


# -- Comparison

class Outcome(NamedTuple):
	# `ran` or `endless` for the ELF, else what the compiler did: refused, crashed or timeout
	end: str
	status: int = 0
	output: bytes = b''


class Difference(NamedTuple):
	way: str
	want: Outcome
	got: Outcome

	def kind(self):
		return self.way, self.want.end, self.got.end


class Comparison:
	def __init__(self, baseline, directory):
		self.baseline = baseline
		self.elf = directory / 'elf'

	# None as the outcome if there is an output
	def compiled(self, data):
		try:
			x = subprocess.run([self.baseline], input=data, capture_output=True, check=False, timeout=20)
		except subprocess.TimeoutExpired:
			return None, Outcome('timeout')
		if x.returncode == 0:
			return x.stdout, None
		refused = x.returncode == 1 and re.fullmatch(rb'[0-9a-f]{16}\n', x.stderr)
		return None, Outcome('refused' if refused else 'crashed', x.returncode, x.stderr)

	def outcome(self, data, fast):
		elf, refusal = self.compiled(with_header(data, 6, fast))
		if refusal:
			return refusal
		self.elf.write_bytes(elf)
		self.elf.chmod(0o755)
		try:
			x = subprocess.run([self.elf], stdin=subprocess.DEVNULL, capture_output=True, check=False, timeout=10)
		except subprocess.TimeoutExpired:
			return Outcome('endless')
		return Outcome('ran', x.returncode, x.stdout)

	def outcome_by_rank_0(self, data):
		records, refusal = self.compiled(with_header(data, 3, 1))
		return refusal or self.outcome(records, 1)

	# the 1st difference, or None. `end` is that of the ELF without the flag
	def difference(self, data, end='ran'):
		want = self.outcome(data, 0)
		if want.end != end:
			return Difference(f'not {end}', want, want)
		got = self.outcome(data, 1)
		if got != want:
			return Difference('fast', want, got)
		if end == 'ran' and struct.unpack_from('<Q', data, 16)[0] == 1:
			got = self.outcome_by_rank_0(data)
			if got != want:
				return Difference('fast by records of rank 0', want, got)
		return None


# -- Reduction

# whether each name that is read has the type that the op was made for
def is_valid(program):
	return all(is_valid_block(b) for b in program.blocks)


def is_valid_block(block):
	return is_valid_body(block.body, {i + 1: t for i, t in enumerate(block.parameters)})


def is_valid_body(body, types):
	for x in body:
		if isinstance(x, Arms):
			return is_valid_body(x.first, dict(types)) and all(map(is_valid_block, x.between)) and is_valid_body(x.second, dict(types))
		if any(isinstance(y, Value) and types.get(y.name) != y.type for y in (x.a, x.b, x.c, x.d, *x.rest)):
			return False
		if x.to:
			types[x.to.name] = x.to.type
	return True


def all_bodies(blocks):
	for block in blocks:
		yield from bodies_in(block.body)


def bodies_in(body):
	yield body
	if isinstance(body[-1], Arms):
		yield from bodies_in(body[-1].first)
		yield from all_bodies(body[-1].between)
		yield from bodies_in(body[-1].second)


# Each of these makes its cut `at` and returns whether there is one

# only an exit is left of a block
def cut_block(program, at):
	blocks = [b for b in program.blocks if len(b.body) > 2]
	if at >= len(blocks):
		return False
	status = Value(1, word(64))
	blocks[at].body[:] = [Record(Op.CONST, 64, v=9, to=status), Record(Op.EXIT, b=status)]
	return True


# 1 arm is left of a branch, and the blocks between them go to the end
def cut_arm(program, at):
	bodies = [body for body in all_bodies(program.blocks) if isinstance(body[-1], Arms)]
	if at >= 2 * len(bodies):
		return False
	body = bodies[at // 2]
	arms = body[-1]
	body[-2:] = arms.second if at % 2 else arms.first
	program.blocks.extend(arms.between)
	return True


# 1 record that isn't the end of a body or the branch in front of arms
def cut_record(program, at):
	for body in all_bodies(program.blocks):
		count = len(body) - (2 if isinstance(body[-1], Arms) else 1)
		if at < count:
			del body[at]
			return True
		at -= count
	return False


# a smaller program for which `is_wrong` holds too
def reduced(program, is_wrong):
	again = True
	while again:
		again = False
		for cut in (cut_block, cut_arm, cut_record):
			at = 0
			while True:
				smaller = copy.deepcopy(program)
				if not cut(smaller, at):
					break
				if is_valid(smaller) and is_wrong(smaller):
					program = smaller
					again = True
				else:
					at += 1
	return program


def reduced_like(difference, program, comparison):
	def is_wrong(smaller):
		other = comparison.difference(octets_of(smaller))
		return other is not None and other.kind() == difference.kind()

	return reduced(program, is_wrong)


# -- The test

def described(outcome, at):
	if outcome.end == 'refused':
		return f'refused, {outcome.output.decode().strip()}'
	return f'{outcome.end}, status {outcome.status}, {len(outcome.output)} octets of output, from {at} on {outcome.output[at : at + 16].hex(" ") or "none"}'


def report(what, difference, data, directory):
	way, want, got = difference
	at = len(os.path.commonprefix([want.output, got.output]))
	file = directory / 'fast.in'
	file.write_bytes(with_header(data, 6, 1))
	print(f'fast: {what}: {way}\n\twithout the flag: {described(want, at)}\n\twith it: {described(got, at)}')
	show(data)
	sys.exit(f'fast: {what} differs, the input is {file}')


def main(baseline, directory, count, seed):
	# 1 is no core at all, also for a core_pattern that is a pipe
	resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
	directory = Path(directory)
	comparison = Comparison(baseline, directory)
	small_programs = cases()
	for case in small_programs:
		data = octets(case.rank, case.small, case.records)
		difference = comparison.difference(data, case.end)
		if difference:
			report(case.name, difference, data, directory)
	by_records = 0
	for s in range(seed, seed + count):
		program = random_program(s)
		difference = comparison.difference(octets_of(program))
		if difference:
			print(f'fast: seed {s} differs, reducing it', flush=True)
			data = octets_of(reduced_like(difference, program, comparison))
			report(f'seed {s}', comparison.difference(data), data, directory)
		by_records += program.rank
	print(f'fast: {len(small_programs)} small programs and {count} random ones, {by_records} of them by records of rank 0 too: OK')


if __name__ == '__main__':
	main(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
