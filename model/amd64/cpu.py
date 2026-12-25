"""
The trusted model of the instructions of the 2 backends (model/amd64/ins.mm0 and regs.mm0) and of their ELF
(model/linux/elf.mm0) against the CPU. Each case is an ELF of the layout of backend/amd64-bootstrap/image.scm: its code
sets memory, RFLAGS and all registers, runs the instructions under test, then writes the registers, RFLAGS and memory to
stdout. A transcription of the model here predicts them; what the model leaves open is not compared, and no octets may be
a form of both files. The octets and registers that the .mm0 name, and `elf_file` and `elf_mmapAsk` themselves, are
evaluated from the .mm0 text. Then the negative controls: wrong models, each of which must disagree with the CPU.

Where the tree, or the one named, has the backends, also checks that every octet written in hex in their select.scm,
ins.scm and image.scm is in INVENTORY.

Usage: python3 -I model/amd64/cpu.py [BACKEND-TREE], from the root of the tree
"""

import os
import re
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WORD = 2**64
HALF = 2**63
BOUNDARY = (0, 1, 2, 127, 128, 255, 2**31 - 1, 2**31, 2**32 - 1, 2**32, HALF - 1, HALF, HALF + 1, WORD - 2, WORD - 1)
PATTERN = 0x8877665544332211
RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11
SEG1, SEG2, SEG2_SIZE = 0x400000, 0x200000, 0x10000
ENTRY = 0x4000B0
# the last 0x1000 octets of the 2nd segment take the dump; the cases use the rest
DUMP = SEG2 + 0xF000
TAG = DUMP + 0x88
SCRATCH = DUMP + 0x800
AREA = DUMP - SEG2
CELLS = SEG2 + 0x80
STACK = SEG2 + 0xE000
SEGV = -signal.SIGSEGV

# The forms, their octets and registers: `m` a ModRM with MOD 01 + disp8 or MOD 10 + disp32, `ib`, `id`, `io` immediates
INVENTORY = (
	('PUSH qword [rbx/rax + d]', 'FF 73|70 d8; FF B3|B0 d32'),
	('POP qword [rbx/rax + d]', '8F 43|40 d8; 8F 83|80 d32'),
	('MOV cl, [rbx + d]', '8A 4B d8; 8A 8B d32'),
	('MOV rax, [rbx + d]', '48 8B 43 d8; 48 8B 83 d32'),
	('MOV [rbx + d], rax', '48 89 43 d8; 48 89 83 d32'),
	('ADD rax, [rbx + d]', '48 03 43 d8; 48 03 83 d32'),
	('SUB rax, [rbx + d]', '48 2B 43 d8; 48 2B 83 d32'),
	('CMP rax, [rbx + d]', '48 3B 43 d8; 48 3B 83 d32'),
	('ADD qword [rbx + d], imm', '48 83 43 d8 ib; 48 81 83 d32 id'),
	('CMP qword [rbx + d], imm', '48 83 7B d8 ib; 48 81 BB d32 id'),
	('PUSH imm', '6A ib; 68 id'),
	('MOV rax, imm64', '48 B8 io'),
	('JAE/JE/JNE rel32', '0F 83|84|85 id'),
	('SHL/SHR rax, imm8 < 64', '48 C1 E0|E8 ib'),
	('SETE/SETB al', '0F 94|92 C0'),
	('MOVZX eax, al / byte [rax]', '0F B6 C0|00'),
	('MOV [rax], cl', '88 08'),
	('POP rax/rdx/rsi/rdi/r8', '58|5A|5E|5F; 41 58'),
	('XOR edi, edi / r9d, r9d', '31 FF; 45 31 C9'),
	('MOV ebx/esp/r10d, imm32', 'BB id; BC id; 41 BA id'),
	('RET', 'C3'),
	('SYSCALL read 0, write 1', '5F 5E 5A 6A ib 58 0F 05'),
	('SYSCALL mmap', '5E 31 FF 6A 03 5A 41 BA 22 40 00 00 6A FF 41 58 45 31 C9 6A 09 58 0F 05'),
	('SYSCALL exit', '5F 6A 3C 58 0F 05'),
	# regs.mm0: `40` a REX with W, R and B, `m` a ModRM of 2 registers of any number
	('MOV/ADD/SUB/AND/OR/CMP r, r', '48|49|4C|4D 8B|03|2B|23|0B|3B C0+m'),
	('MOV/ADD/SUB/AND/OR/CMP r, [d32]; MOV [d32], r', '48|4C 8B|03|2B|23|0B|3B|89 04+m 25 d32'),
	('ADD/OR/AND/SUB/CMP r, imm32', '48|49 81 C0+m id'),
	('MOV r, [r + 0]; MOV [r + 0], r', '48|49|4C|4D 8B|89 40+m 00'),
	('MOVZX r, byte [r + 0]; MOVZX r, r8; MOV byte [r + 0], r8', '48|49|4C|4D 0F B6 40+m 00; 0F B6 C0+m; 88 40+m 00'),
	('SHL/SHR r, imm8 < 64', '48|49 C1 C0+m ib'),
	('MOV r32, imm32', 'B8+r id; 41 B8+r id'),
	('MOV r, imm64', '48|49 B8+r io'),
	('JMP rel32; JMP rcx', 'E9 id; FF E1'),
	('IMUL r, r', '48|49|4C|4D 0F AF C0+m'),
	('MUL/DIV r', '48|49 F7 C0+m'),
	('of these: MOV rcx, rax; MOV rax, rdx; MOV edx, imm32; IMUL rax, rcx; DIV rcx', '48 8B C8; 48 8B C2; BA id; 48 0F AF C1; 48 F7 F1'),
	('SETL al; JGE rel32', '0F 9C C0; 0F 8D id'),
	('XOR r, r', '48|49|4C|4D 33 C0+m'),
	('SAR r, imm8 < 64', '48|49 C1 C0+m ib'),
	('SHL/SHR/SAR r, cl', '48|49 D3 C0+m'),
	('of these: SHL/SHR/SAR rax, cl', '48 D3 E0|E8|F8'),
	('MOVSXD r, r32', '48|49|4C|4D 63 C0+m'),
	('CQO; IDIV r', '48 99; 48|49 F7 C0+m'),
	('of these: IDIV rcx', '48 F7 F9'),
)

# -- The .mm0 definitions that name numbers, octets and the ELF, evaluated

DEFS_FILES = (
	'logic/word/widths.mm0',
	'model/amd64/address.mm0',
	'model/amd64/loader/loader.mm0',
	'model/amd64/cpu/decode.mm0',
	'model/amd64/cpu/host.mm0',
	'model/amd64/ins.mm0',
	'model/amd64/regs.mm0',
	'model/linux/elf.mm0',
)


def tokens(text):
	return re.findall(r'\(|\)|/\\|\\/|~|=|[A-Za-z_][\w.]*', text)


def parse(ts):
	pos = [0]

	def peek():
		return ts[pos[0]] if pos[0] < len(ts) else None

	def take():
		pos[0] += 1
		return ts[pos[0] - 1]

	def disj():
		a = conj()
		while peek() == '\\/':
			take()
			a = ('or', a, conj())
		return a

	def conj():
		a = neg()
		while peek() == '/\\':
			take()
			a = ('and', a, neg())
		return a

	def neg():
		if peek() == '~':
			take()
			return ('not', neg())
		a = app()
		if peek() == '=':
			take()
			return ('eq', a, app())
		return a

	def arg():
		if peek() == '(':
			take()
			a = disj()
			assert take() == ')'
			return a
		return ('app', take(), [])

	def app():
		if peek() == '(':
			return arg()
		head = take()
		args = []
		while peek() not in (None, ')', '/\\', '\\/', '=', '~'):
			args.append(arg())
		return ('app', head, args)

	a = disj()
	assert pos[0] == len(ts), ts
	return a


def definitions(root):
	defs = {}
	for name in DEFS_FILES:
		text = (root / name).read_text()
		for m in re.finditer(r'^\s*def (\w+)\s*((?:\([^)]*\)\s*)*):\s*(?:class|wff)\s*=\s*\$(.*?)\$;', text, re.M | re.S):
			if 'set' in m[2]:
				continue
			params = [p for group in re.findall(r'\(([^):]*):', m[2]) for p in group.split()]
			defs[m[1]] = (params, parse(tokens(m[3])))
	return defs


class File:
	def __init__(self, octets):
		self.octets = octets


BUILTIN = {
	'mz': lambda: 0,
	'Tb0': lambda x: 2 * x,
	'Tb1': lambda x: 2 * x + 1,
	'ms': lambda x: x + 1,
	'pAdd': lambda a, b: a + b,
	'pMul': lambda a, b: a * b,
	'paLT': lambda a, b: a < b,
	'x_at': lambda m, i: m.octets[i] if isinstance(m, File) else m[i],
	'x_len': lambda m: len(m.octets),
	'x_seq': lambda m: True,
	'x_reg': lambda r, j: r[j],
}


def evaluate(defs, term, env=None):
	env = env or {}
	tag = term[0]
	if tag == 'or':
		return evaluate(defs, term[1], env) or evaluate(defs, term[2], env)
	if tag == 'and':
		return evaluate(defs, term[1], env) and evaluate(defs, term[2], env)
	if tag == 'not':
		return not evaluate(defs, term[1], env)
	if tag == 'eq':
		return evaluate(defs, term[1], env) == evaluate(defs, term[2], env)
	_, head, args = term
	values = [evaluate(defs, a, env) for a in args]
	if head in env and not args:
		return env[head]
	if head in BUILTIN:
		return BUILTIN[head](*values)
	params, body = defs[head]
	assert len(params) == len(values), head
	return evaluate(defs, body, dict(zip(params, values)))


def value(defs, name, *args):
	return evaluate(defs, ('app', name, [('app', f'_{i}', []) for i in range(len(args))]), {f'_{i}': a for i, a in enumerate(args)})


def check_names(defs):
	"""
	The octets and registers that the .mm0 files name are those of the CPU
	"""
	bad = [n for n, (p, _) in defs.items() if re.fullmatch(r'cpu_x[0-9A-F]{2}', n) and value(defs, n) != int(n[5:], 16)]
	names = {
		'x_rexW': 0x48, 'x_movRax': 0xB8, 'x_escape': 0x0F, 'x_syscall': 0x05, 'x_exitNr': 60, 'x_rax': RAX,
		'x_rcx': RCX, 'x_rdx': RDX, 'cpu_rbx': RBX, 'cpu_rsp': RSP, 'x_rsi': RSI, 'x_rdi': RDI, 'cpu_r8': R8,
		'cpu_r9': R9, 'cpu_r10': R10, 'x_r11': R11, 'x_flags': 16, 'elf_entry': ENTRY,
		'cpu_r12': 12,
	}
	bad += [n for n, v in names.items() if value(defs, n) != v]
	return bad


# -- The ELF of image.scm

def le(x, n):
	return list(x.to_bytes(n, 'little'))


def segment(flags, address, filesz, memsz):
	return le(1, 4) + le(flags, 4) + le(0, 8) + le(address, 8) * 2 + le(filesz, 8) + le(memsz, 8) + le(0x1000, 8)


def head(n):
	"""
	ab-head of image.scm, for a file of N octets
	"""
	return (
		[0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] + le(0, 8) + [2, 0, 62, 0] + le(1, 4) + le(ENTRY, 8) + le(64, 8) + le(0, 8)
		+ le(0, 4) + [64, 0, 56, 0, 2, 0, 0, 0, 0, 0, 0, 0] + segment(6, SEG2, 0, SEG2_SIZE) + segment(5, SEG1, n, n)
	)


def elf(code):
	n = 0xB0 + len(code)
	octets = head(n) + list(code)
	assert len(octets) == n
	return bytes(octets)


# -- The model, transcribed from ins.mm0 and elf.mm0. A step gives the next rip, registers, RFLAGS and stores, or None

ANY = object()


class Flags:
	"""
	RFLAGS: the bits in MASK are those of VALUE, the others are not known; LESS is whether SF differs from OF, or None
	"""

	def __init__(self, value, mask=WORD - 1, less=None):
		self.value, self.mask = value, mask
		self.less = self.differ(value) if mask == WORD - 1 else less

	@staticmethod
	def differ(x):
		return (x >> 7 ^ x >> 11) & 1

	def agrees(self, x):
		return not (x ^ self.value) & self.mask and self.less in (None, self.differ(x))

	def bit(self, p):
		if not self.mask & p:
			raise LookupError('the model reads a flag it left open')
		return int(bool(self.value & p))


class State:
	def __init__(self, rip, regs, flags, mem):
		self.rip, self.regs, self.flags, self.mem = rip, list(regs), flags, dict(mem)

	def reg(self, j):
		if self.regs[j] is ANY:
			raise LookupError('the model reads a register it left open')
		return self.regs[j]


def sx(b, h):
	return b if b < h else b + WORD - 2 * h


class Model:
	"""
	MUTATION names a wrong reading, for the negative controls
	"""

	def __init__(self, code_end, mutation=None):
		self.code_end, self.mutation = code_end, mutation

	def fetch(self, s, a):
		if not SEG1 <= a < self.code_end:
			raise KeyError(a)
		return s.mem[a]

	def load(self, s, a, n):
		return sum(s.mem[a + i] << (8 * i) for i in range(n))

	def store(self, s, a, n, x):
		for i in range(n):
			o = (x >> (8 * i)) & 0xFF
			# `elf_step` has no step that changes the code
			if a + i not in s.mem or SEG1 <= a + i < self.code_end and s.mem[a + i] != o:
				raise KeyError(a + i)
			s.mem[a + i] = o

	def imm(self, s, i, w):
		b = sum(self.fetch(s, s.rip + i + k) << (8 * k) for k in range(w))
		if w == 1 and self.mutation == 'disp8 unsigned':
			return b
		return sx(b, 0x80 if w == 1 else 0x80000000)

	def ea(self, s, i, g, bases):
		m = self.fetch(s, s.rip + i)
		for w, mod in ((1, 0x40), (4, 0x80)):
			for b in bases:
				if m == mod + 8 * g + b:
					return (s.reg(b) + self.imm(s, i + 1, w)) % WORD, i + 1 + w
		return None

	def push(self, s, x):
		t = (s.reg(RSP) - 8) % WORD
		self.store(s, t, 8, x)
		s.regs[RSP] = t

	def pop(self, s):
		x = self.load(s, s.reg(RSP), 8)
		s.regs[RSP] = (s.reg(RSP) + 8) % WORD
		return x

	def cmp(self, s, a, c, less=None):
		s.flags = Flags((1 if a < c else 0) | (0x40 if a == c else 0), 0x41, less)

	def step(self, s):
		"""
		Run 1 instruction on S; False where there is no step
		"""
		before = State(s.rip, s.regs, s.flags, s.mem)
		try:
			if self.run(s):
				if self.any_regs(before):
					raise AssertionError('octets that are a form of ins.mm0 and of regs.mm0')
				return True
			return self.any_regs(s)
		except KeyError:
			return False

	def two(self, s, i, mod):
		"""
		`cpu_two`: the registers of REX.W and of the ModRM at I with this MOD
		"""
		rex, m = self.fetch(s, s.rip), self.fetch(s, s.rip + i)
		if rex not in (0x48, 0x49, 0x4C, 0x4D) or m & 0xC0 != mod:
			return None
		b = 0 if self.mutation == 'REX.B ignored' else 8 * (rex & 1)
		return 8 * (rex >> 2 & 1) + (m >> 3 & 7), b + (m & 7)

	def base(self, s, i):
		e = self.two(s, i, 0x40)
		return e if e and self.fetch(s, s.rip + i + 1) == 0 and e[1] not in (4, 12) else None

	def quad_op(self, s, o, j, x):
		a = s.reg(j)
		if o == 0x8B:
			s.regs[j] = x
		elif o == 0x3B:
			signed = 0 if self.mutation == 'CMP has no sign' else HALF
			self.cmp(s, a, x, int((a + signed) % WORD < (x + signed) % WORD))
		else:
			if o == 0x23 and self.mutation == 'AND is OR':
				s.regs[j] = a | x
			elif o == 0x0B and self.mutation == 'OR is XOR':
				s.regs[j] = a ^ x
			else:
				s.regs[j] = {0x03: a + x, 0x2B: a - x, 0x23: a & x, 0x0B: a | x}[o] % WORD
			s.flags = Flags(0, 0)

	def sar(self, x, c):
		"""
		`cpu_sar`: a negative word is shifted with all bits inverted
		"""
		if x < HALF or self.mutation == 'SAR is SHR':
			return x >> c
		return WORD - 1 - (WORD - 1 - x >> c)

	def any_regs(self, s):
		"""
		The forms of regs.mm0
		"""
		f = lambda k: self.fetch(s, s.rip + k)
		o, quads = f(0), (0x8B, 0x03, 0x2B, 0x23, 0x0B, 0x3B)
		if o in (0x48, 0x49, 0x4C, 0x4D):
			p = f(1)
			if p in quads and (e := self.two(s, 2, 0xC0)):
				self.quad_op(s, p, e[0], s.reg(e[1]))
				s.rip += 3
				return True
			if p in (*quads, 0x89) and (e := self.two(s, 2, 0)) and e[1] == 4 and f(3) == 0x25:
				a = self.imm(s, 4, 4)
				if p == 0x89:
					self.store(s, a, 8, s.reg(e[0]))
				else:
					self.quad_op(s, p, e[0], self.load(s, a, 8))
				s.rip += 8
				return True
			if p == 0x81 and (e := self.two(s, 2, 0xC0)) and e[0] in (0, 1, 4, 5, 7):
				self.quad_op(s, {0: 0x03, 1: 0x0B, 4: 0x23, 5: 0x2B, 7: 0x3B}[e[0]], e[1], self.imm(s, 3, 4))
				s.rip += 7
				return True
			if p in (0x8B, 0x89) and (e := self.base(s, 2)) and not (o == 0x48 and f(2) == 0x43):
				if p == 0x8B:
					s.regs[e[0]] = self.load(s, s.reg(e[1]), 8)
				else:
					self.store(s, s.reg(e[1]), 8, s.reg(e[0]))
				s.rip += 4
				return True
			if p == 0x0F and f(2) == 0xB6:
				if e := self.two(s, 3, 0xC0):
					s.regs[e[0]] = s.reg(e[1]) & 0xFF
					s.rip += 4
					return True
				if e := self.base(s, 3):
					s.regs[e[0]] = self.load(s, s.reg(e[1]), 1)
					s.rip += 5
					return True
				return False
			if (p, f(2)) == (0x0F, 0xAF) and (e := self.two(s, 3, 0xC0)):
				s.regs[e[0]] = s.reg(e[0]) * s.reg(e[1]) % WORD
				s.flags = Flags(0, 0)
				s.rip += 4
				return True
			if p == 0xF7 and (e := self.two(s, 2, 0xC0)) and e[0] in (4, 6):
				a, b, high = s.reg(RAX), s.reg(e[1]), s.reg(RDX)
				if e[0] == 4:
					h, l = divmod(a * b, WORD)
				else:
					if b <= high:
						return False
					l, h = divmod((0 if self.mutation == 'DIV without rdx' else high * WORD) + a, b)
				if self.mutation == 'the halves swapped':
					h, l = l, h
				s.regs[RAX], s.regs[RDX] = l, h
				s.flags = Flags(0, 0)
				s.rip += 3
				return True
			if p == 0x88 and (e := self.base(s, 2)):
				self.store(s, s.reg(e[1]), 1, s.reg(e[0]) & 0xFF)
				s.rip += 4
				return True
			if p == 0xC1 and (e := self.two(s, 2, 0xC0)) and e[0] in (4, 5) and f(3) < 64:
				if o == 0x48 and f(2) in (0xE0, 0xE8):
					return False
				x = s.reg(e[1])
				s.regs[e[1]] = (x << f(3)) % WORD if e[0] == 4 else x >> f(3)
				s.flags = Flags(0, 0)
				s.rip += 4
				return True
			if p == 0x33 and (e := self.two(s, 2, 0xC0)):
				a, b = s.reg(e[0]), s.reg(e[1])
				s.regs[e[0]] = a | b if self.mutation == 'XOR is OR' else a ^ b
				s.flags = Flags(0, 0)
				s.rip += 3
				return True
			if p == 0xC1 and (e := self.two(s, 2, 0xC0)) and e[0] == 7 and f(3) < 64:
				s.regs[e[1]] = self.sar(s.reg(e[1]), f(3))
				s.flags = Flags(0, 0)
				s.rip += 4
				return True
			if p == 0xD3 and (e := self.two(s, 2, 0xC0)) and e[0] in (4, 5, 7):
				x, c = s.reg(e[1]), s.reg(RCX) % (256 if self.mutation == 'the count is not masked' else 64)
				if c or self.mutation == 'a count of 0 sets flags':
					s.regs[e[1]] = {4: (x << c) % WORD, 5: x >> c, 7: self.sar(x, c)}[e[0]]
					s.flags = Flags(0, WORD - 1) if self.mutation == 'a count of 0 sets flags' else Flags(0, 0)
				s.rip += 3
				return True
			if p == 0x63 and (e := self.two(s, 2, 0xC0)):
				low = s.reg(e[1]) % 2**32
				s.regs[e[0]] = low if self.mutation == 'MOVSXD has no sign' else sx(low, 2**31)
				s.rip += 3
				return True
			if (o, p) == (0x48, 0x99):
				s.regs[RDX] = WORD - 1 if s.reg(RAX) >= HALF else 0
				s.rip += 2
				return True
			if p == 0xF7 and (e := self.two(s, 2, 0xC0)) and e[0] == 7:
				high, b = s.reg(RDX), s.reg(e[1])
				whole = high * WORD + s.reg(RAX)
				# without signs, then the signs back
				m, d = whole if high < HALF else WORD * WORD - whole, b if b < HALF else WORD - b
				if d == 0:
					return False
				q, r = divmod(m, d)
				if self.mutation == 'IDIV rounds down' and r and (high >= HALF) != (b >= HALF):
					q += 1
				for v, negative in ((q, (high >= HALF) != (b >= HALF)), (r, high >= HALF)):
					if v > HALF or v == HALF and not negative and self.mutation != 'IDIV of the least number by -1':
						return False
				s.regs[RAX] = -q % WORD if (high >= HALF) != (b >= HALF) else q
				s.regs[RDX] = -r % WORD if high >= HALF else r
				if self.mutation == 'the rest has the sign of the divisor':
					s.regs[RDX] = -r % WORD if b >= HALF else r
				s.flags = Flags(0, 0)
				s.rip += 3
				return True
			if o in (0x48, 0x49) and 0xB8 <= p < 0xC0 and (o, p) != (0x48, 0xB8):
				s.regs[8 * (o & 1) + p - 0xB8] = sum(f(2 + k) << (8 * k) for k in range(8))
				s.rip += 10
				return True
			return False
		if 0xB8 <= o < 0xC0 and o not in (0xBB, 0xBC) or o == 0x41 and 0xB8 <= f(1) < 0xC0 and f(1) != 0xBA:
			i = 2 if o == 0x41 else 1
			j = f(1) - 0xB8 + 8 if o == 0x41 else o - 0xB8
			s.regs[j] = sum(f(i + k) << (8 * k) for k in range(4))
			s.rip += i + 4
			return True
		if o == 0xE9:
			s.rip = (s.rip + 5 + self.imm(s, 1, 4)) % WORD
			return True
		if (o, f(1)) == (0xFF, 0xE1):
			s.rip = s.reg(RCX)
			return True
		if (o, f(1)) == (0x0F, 0x8D) or (o, f(1), f(2)) == (0x0F, 0x9C, 0xC0):
			if s.flags.less is None:
				raise LookupError('the model reads SF and OF, which it left open')
			if f(1) == 0x9C:
				s.regs[RAX] = s.reg(RAX) & ~0xFF | s.flags.less
				s.rip += 3
			else:
				d = self.imm(s, 2, 4)
				s.rip = s.rip + 6 if s.flags.less else (s.rip + 6 + d) % WORD
			return True
		return False

	def run(self, s):
		f = lambda k: self.fetch(s, s.rip + k)
		o = f(0)
		if o in (0xFF, 0x8F):
			e = self.ea(s, 1, 6 if o == 0xFF else 0, (RAX, RBX))
			if not e:
				return False
			a, j = e
			if o == 0xFF:
				self.push(s, self.load(s, a, 8))
			else:
				self.store(s, a, 8, self.pop(s))
			s.rip += j
			return True
		if o == 0x8A:
			e = self.ea(s, 1, 1, (RBX,))
			if not e:
				return False
			a, j = e
			s.regs[RCX] = s.reg(RCX) & ~0xFF | self.load(s, a, 1)
			s.rip += j
			return True
		if o == 0x48 and f(1) in (0x8B, 0x89, 0x03, 0x2B, 0x3B):
			e = self.ea(s, 2, 0, (RBX,))
			if not e:
				return False
			a, j = e
			op, rax = f(1), s.reg(RAX)
			if op == 0x89:
				self.store(s, a, 8, rax)
			else:
				x = self.load(s, a, 8)
				if op == 0x8B:
					s.regs[RAX] = x
				elif op == 0x3B:
					self.cmp(s, rax, x)
				else:
					s.regs[RAX] = (rax + x if op == 0x03 else rax - x) % WORD
					s.flags = Flags(0, 0)
			s.rip += j
			return True
		if o == 0x48 and f(1) in (0x83, 0x81):
			w = 1 if f(1) == 0x83 else 4
			for g in (0, 7):
				e = self.ea(s, 2, g, (RBX,))
				if e:
					a, j = e
					y, x = self.imm(s, j, w), self.load(s, a, 8)
					if g == 0:
						self.store(s, a, 8, (x + y) % WORD)
						s.flags = Flags(0, 0)
					else:
						self.cmp(s, x, y)
					s.rip += j + w
					return True
			return False
		if o in (0x6A, 0x68):
			w = 1 if o == 0x6A else 4
			self.push(s, self.imm(s, 1, w))
			s.rip += 1 + w
			return True
		if o == 0x48 and f(1) == 0xB8:
			s.regs[RAX] = sum(f(2 + k) << (8 * k) for k in range(8))
			s.rip += 10
			return True
		if o == 0x0F and f(1) in (0x83, 0x84, 0x85):
			d = self.imm(s, 2, 4)
			cf, zf = s.flags.bit(1), s.flags.bit(0x40)
			taken = {0x83: cf == 0, 0x84: zf == 1, 0x85: zf == 0}[f(1)]
			s.rip = (s.rip + 6 + d) % WORD if taken else s.rip + 6
			return True
		if o == 0x48 and f(1) == 0xC1 and f(2) in (0xE0, 0xE8) and f(3) < 64:
			k, rax = f(3), s.reg(RAX)
			s.regs[RAX] = (rax << k) % WORD if f(2) == 0xE0 else rax >> k
			s.flags = Flags(0, 0)
			s.rip += 4
			return True
		if o == 0x0F and f(1) in (0x94, 0x92) and f(2) == 0xC0:
			p = 0x40 if f(1) == 0x94 else 1
			if self.mutation == 'SETB reads ZF':
				p = 0x40
			s.regs[RAX] = s.reg(RAX) & ~0xFF | s.flags.bit(p)
			s.rip += 3
			return True
		if o == 0x0F and f(1) == 0xB6 and f(2) in (0xC0, 0x00):
			s.regs[RAX] = s.reg(RAX) & 0xFF if f(2) == 0xC0 else self.load(s, s.reg(RAX), 1)
			s.rip += 3
			return True
		if o == 0x88 and f(1) == 0x08:
			self.store(s, s.reg(RAX), 1, s.reg(RCX) & 0xFF)
			s.rip += 2
			return True
		if o in (0x58, 0x5A, 0x5E, 0x5F) or (o == 0x41 and f(1) == 0x58):
			j, n = (R8, 2) if o == 0x41 else (o - 0x58, 1)
			s.regs[j] = self.pop(s)
			s.rip += n
			return True
		if (o, f(1)) == (0x31, 0xFF) or (o, f(1), f(2)) == (0x45, 0x31, 0xC9):
			j, n = (RDI, 2) if o == 0x31 else (R9, 3)
			s.regs[j] = 0
			s.flags = Flags(0, 0)
			s.rip += n
			return True
		if o in (0xBB, 0xBC) or (o == 0x41 and f(1) == 0xBA):
			j, i = {0xBB: (RBX, 1), 0xBC: (RSP, 1)}.get(o, (R10, 2))
			s.regs[j] = sum(f(i + k) << (8 * k) for k in range(4))
			s.rip += i + 4
			return True
		if o == 0xC3:
			s.rip = self.pop(s)
			return True
		return False


# -- The ELF of a case and its run

def mov_imm(r, x):
	return [0x48 | (r >> 3), 0xB8 + (r & 7)] + le(x, 8)


def store_abs(r, a):
	return [0x48 | ((r >> 3) << 2), 0x89, 0x04 | ((r & 7) << 3), 0x25] + le(a, 4)


def epilogue(tag):
	code = [0xC7, 0x04, 0x25] + le(TAG, 4) + le(tag, 4)
	for r in range(16):
		code += store_abs(r, DUMP + 8 * r)
	code += mov_imm(RSP, SCRATCH) + [0x9C, 0x58] + store_abs(RAX, DUMP + 0x80)
	code += mov_imm(RAX, 1) + mov_imm(RDI, 1) + mov_imm(RSI, SEG2) + mov_imm(RDX, AREA) + [0x0F, 0x05]
	code += mov_imm(RAX, 1) + mov_imm(RDI, 1) + mov_imm(RSI, DUMP) + mov_imm(RDX, 0x90) + [0x0F, 0x05]
	code += mov_imm(RAX, 60) + mov_imm(RDI, 0) + [0x0F, 0x05]
	return code


class Case:
	"""
	INS run with registers REGS, RFLAGS FLAGS and the qwords MEM; LABELS(a, b, c) gives octets of INS with the
	addresses of the 3 ends: right after INS, before it and after the 1st
	"""

	def __init__(self, name, ins, regs=(), flags=0x202, mem=(), steps=1, exits=False, raw=False):
		self.name, self.ins, self.flags, self.mem, self.steps, self.exits, self.raw = name, ins, flags, mem, steps, exits, raw
		self.regs = [PATTERN ^ (r * 0x0101010101010101) for r in range(16)]
		self.regs[RSP] = STACK
		self.regs[RBX] = CELLS
		for r, x in regs:
			self.regs[r] = x

	def build(self):
		pre = []
		if not self.raw:
			for a, x in self.mem:
				pre += mov_imm(RAX, x) + store_abs(RAX, a)
			pre += mov_imm(RSP, SCRATCH) + mov_imm(RAX, self.flags) + [0x50, 0x9D]
			for r in range(16):
				pre += mov_imm(r, self.regs[r])
		e = [epilogue(t) for t in (1, 2, 3)]
		start = ENTRY + len(pre) + 5
		before = start
		at = before + len(e[1])
		ins = self.ins(at, before, None) if callable(self.ins) else self.ins
		after = at + len(ins)
		third = after + len(e[0])
		ins = self.ins(after, before, third) if callable(self.ins) else ins
		code = pre + [0xE9] + le(len(e[1]), 4) + e[1] + ins + e[0] + e[2]
		self.at, self.ends = at, {after: 1, before: 2, third: 3}
		return elf(bytes(code))

	def predict(self, mutation=None):
		mem = {SEG1 + i: b for i, b in enumerate(self.elf)}
		mem.update({SEG2 + i: 0 for i in range(SEG2_SIZE)})
		for a, q in self.mem:
			assert SEG2 <= a and a + 8 <= DUMP, a
			for i in range(8):
				mem[a + i] = (q >> (8 * i)) & 0xFF
		regs = [ANY] * 16 if self.raw else self.regs
		s = State(self.at, regs, Flags(0, 0) if self.raw else Flags(self.flags), mem)
		model = Model(SEG1 + len(self.elf), mutation)
		for _ in range(self.steps):
			if not model.step(s):
				return None
		return s


def run(path):
	def limits():
		import resource

		resource.setrlimit(resource.RLIMIT_CORE, (1, 1))

	p = subprocess.run([path], stdin=subprocess.DEVNULL, capture_output=True, preexec_fn=limits, timeout=10, check=False)
	return p.returncode, p.stdout


def compare(case, got, mutation=None):
	"""
	What differs between the CPU and the model, or None
	"""
	status, out = got
	s = case.predict(mutation)
	if s is None:
		# DIV raises SIGFPE
		return None if status in (SEGV, -signal.SIGFPE) else f'no step in the model, the CPU ends with {status}'
	if case.exits:
		if s.regs[RAX] != 60 or status != s.regs[RDI] % 256:
			return f'exit {status}, rax {s.regs[RAX]} and rdi {s.regs[RDI]} in the model'
		return None
	if status != 0 or len(out) != AREA + 0x90:
		return f'the CPU ends with {status} after {len(out)} octets'
	mem, dump = out[:AREA], out[AREA:]
	words = [int.from_bytes(dump[8 * i : 8 * i + 8], 'little') for i in range(18)]
	tag = words[17] & 0xFFFFFFFF
	if case.ends.get(s.rip) != tag:
		return f'rip {s.rip:#x} in the model, end {tag} on the CPU'
	for r in range(16):
		if s.regs[r] is not ANY and s.regs[r] != words[r]:
			return f'r{r} {words[r]:#x} on the CPU, {s.regs[r]:#x} in the model'
	if not s.flags.agrees(words[16]):
		return f'RFLAGS {words[16]:#x} on the CPU, {s.flags.value:#x} on {s.flags.mask:#x}, less {s.flags.less} in the model'
	for i in range(AREA):
		if mem[i] != s.mem[SEG2 + i]:
			return f'octet {SEG2 + i:#x} {mem[i]:#x} on the CPU, {s.mem[SEG2 + i]:#x} in the model'
	return None


# -- The cases

def m(mod_reg, base, d):
	"""
	ModRM with reg MOD_REG and r/m BASE, then the displacement D as select.scm writes it: 1 octet if it fits
	"""
	if -128 <= d < 128:
		return [0x40 + 8 * mod_reg + base] + le(d % 256, 1)
	return [0x80 + 8 * mod_reg + base] + le(d % 2**32, 4)


def far(mod_reg, base, d):
	return [0x80 + 8 * mod_reg + base] + le(d % 2**32, 4)


def cases():
	disps = (-128, -8, 0, 8, 120, 127)
	for d in disps:
		a = CELLS + d
		yield Case(f'push [rbx{d:+}]', [0xFF] + m(6, RBX, d), mem=((a, PATTERN),))
		yield Case(f'pop [rbx{d:+}]', [0x8F] + m(0, RBX, d), mem=((STACK, HALF + 5),))
		yield Case(f'mov cl, [rbx{d:+}]', [0x8A] + m(1, RBX, d), mem=((a, 0xA5),))
		yield Case(f'mov rax, [rbx{d:+}]', [0x48, 0x8B] + m(0, RBX, d), mem=((a, PATTERN),))
		yield Case(f'mov [rbx{d:+}], rax', [0x48, 0x89] + m(0, RBX, d))
	# -129 is 1 octet below the 2nd segment
	for d in (128, 0x1000, 0xD000, -129):
		a = CELLS + d
		preset = lambda x, a=a: ((a, x),) if a >= SEG2 else ()
		yield Case(f'push [rbx{d:+}] far', [0xFF] + far(6, RBX, d), mem=preset(PATTERN))
		yield Case(f'pop [rbx{d:+}] far', [0x8F] + far(0, RBX, d), mem=((STACK, 7),))
		yield Case(f'mov rax, [rbx{d:+}] far', [0x48, 0x8B] + far(0, RBX, d), mem=preset(WORD - 1))
		yield Case(f'mov [rbx{d:+}], rax far', [0x48, 0x89] + far(0, RBX, d))
		yield Case(f'mov cl, [rbx{d:+}] far', [0x8A] + far(1, RBX, d), mem=preset(0xFF))
	base = SEG2 + 0x2000
	for d in (0, 1, 127, -128):
		yield Case(f'push [rax{d:+}]', [0xFF] + m(6, RAX, d), regs=((RAX, base),), mem=((base + d, PATTERN),))
		yield Case(f'pop [rax{d:+}]', [0x8F] + m(0, RAX, d), regs=((RAX, base),), mem=((STACK, PATTERN),))
	# the 1st address wraps around 2^64
	yield Case('push [rax+0x7fffffff] far', [0xFF] + far(6, RAX, 0x7FFFFFFF), regs=((RAX, (base - 0x7FFFFFFF) % WORD),), mem=((base, 9),))
	yield Case('pop [rax-0x80000000] far', [0x8F] + far(0, RAX, -(2**31)), regs=((RAX, base + 2**31),), mem=((STACK, 9),))
	for a in (0, 1, 127, 128, 255, 256, HALF, WORD - 1, PATTERN):
		for b in (0, 1, 2**31, HALF - 1, HALF, WORD - 1, PATTERN):
			for op in (0x03, 0x2B, 0x3B):
				yield Case(f'{op:02x} rax={a:#x} [m]={b:#x}', [0x48, op] + m(0, RBX, 8), regs=((RAX, a),), mem=((CELLS + 8, b),))
	for x in (0, 1, 126, 127, 128, HALF - 1, HALF, WORD - 1):
		for i8 in (0, 1, 0x7F, 0x80, 0xFF):
			yield Case(f'add [m]={x:#x}, ib {i8:#x}', [0x48, 0x83] + m(0, RBX, 0) + [i8], mem=((CELLS, x),))
			for jcc in (0x83, 0x84, 0x85):
				yield Case(
					f'cmp [m]={x:#x}, ib {i8:#x}; j{jcc:x}',
					lambda after, before, third, i8=i8, jcc=jcc: [0x48, 0x83] + m(7, RBX, 0) + [i8, 0x0F, jcc]
					+ le(((third or 0) - after) % 2**32, 4),
					mem=((CELLS, x),), steps=2,
				)
		for i32 in (0x80, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
			yield Case(f'add [m]={x:#x}, id {i32:#x}', [0x48, 0x81] + m(0, RBX, -8) + le(i32, 4), mem=((CELLS - 8, x),))
			yield Case(
				f'cmp [m]={x:#x}, id {i32:#x}; sete; setb',
				[0x48, 0x81] + far(7, RBX, 0x100) + le(i32, 4) + [0x0F, 0x94, 0xC0, 0x48, 0x89] + m(0, RBX, 16)
				+ [0x48, 0x81] + far(7, RBX, 0x100) + le(i32, 4) + [0x0F, 0x92, 0xC0],
				mem=((CELLS + 0x100, x),), steps=5,
			)
	for a in BOUNDARY:
		for b in (0, 1, a, (a + 1) % WORD, (a - 1) % WORD, WORD - 1):
			for jcc in (0x83, 0x84, 0x85):
				yield Case(
					f'cmp rax={a:#x}, [m]={b:#x}; j{jcc:x} back',
					lambda after, before, third, jcc=jcc: [0x48, 0x3B] + m(0, RBX, 0) + [0x0F, jcc]
					+ le((before - (after - 0)) % 2**32, 4),
					regs=((RAX, a),), mem=((CELLS, b),), steps=2,
				)
			for setcc in (0x94, 0x92):
				yield Case(
					f'cmp rax={a:#x}, [m]={b:#x}; set{setcc:x}; movzx', [0x48, 0x3B] + m(0, RBX, 0) + [0x0F, setcc, 0xC0, 0x0F, 0xB6, 0xC0],
					regs=((RAX, a),), mem=((CELLS, b),), steps=3,
				)
	for i8 in (0, 1, 3, 9, 0x3C, 0x7F, 0x80, 0xFF):
		yield Case(f'push ib {i8:#x}', [0x6A, i8])
	for i32 in (0, 0x80, 0x4000BA, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
		yield Case(f'push id {i32:#x}', [0x68] + le(i32, 4))
	for x in (0, 1, HALF, WORD - 1, PATTERN):
		yield Case(f'mov rax, {x:#x}', [0x48, 0xB8] + le(x, 8))
		for k in (0, 1, 7, 31, 32, 63):
			yield Case(f'shl rax={x:#x}, {k}', [0x48, 0xC1, 0xE0, k], regs=((RAX, x),))
			yield Case(f'shr rax={x:#x}, {k}', [0x48, 0xC1, 0xE8, k], regs=((RAX, x),))
	for x in (0, 0x7F, 0x80, 0xFF, 0x100, WORD - 1, PATTERN):
		yield Case(f'movzx eax, al {x:#x}', [0x0F, 0xB6, 0xC0], regs=((RAX, x),))
	for o in (0, 0x7F, 0x80, 0xFF):
		a = SEG2 + 0x3001
		yield Case(f'movzx eax, [rax] {o:#x}', [0x0F, 0xB6, 0x00], regs=((RAX, a),), mem=((a, o | PATTERN & ~0xFF),))
		yield Case(f'mov [rax], cl {o:#x}', [0x88, 0x08], regs=((RAX, a), (RCX, o | PATTERN & ~0xFF)), mem=((a - 4, PATTERN),))
	for o, r in ((0x58, RAX), (0x5A, RDX), (0x5E, RSI), (0x5F, RDI)):
		yield Case(f'pop r{r}', [o], mem=((STACK, PATTERN),))
	yield Case('pop r8', [0x41, 0x58], mem=((STACK, WORD - 1),))
	yield Case('xor edi, edi', [0x31, 0xFF])
	yield Case('xor r9d, r9d', [0x45, 0x31, 0xC9])
	for x in (0, 0x80, 0x10000080, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
		yield Case(f'mov ebx, {x:#x}', [0xBB] + le(x, 4))
		yield Case(f'mov esp, {x:#x}', [0xBC] + le(x, 4))
		yield Case(f'mov r10d, {x:#x}', [0x41, 0xBA] + le(x, 4))
	yield Case('push label; ret', lambda after, before, third: [0x68] + le(third or 0, 4) + [0xC3], steps=2)
	yield Case('ret to before', lambda after, before, third: [0x6A, 0, 0x8F] + m(0, RBX, 0) + [0x68] + le(before, 4) + [0xC3], steps=4)
	# the stack at the edges of the 2nd segment
	yield Case('push at the bottom', [0x6A, 1], regs=((RSP, SEG2 + 8),))
	yield Case('push below the bottom', [0x6A, 1], regs=((RSP, SEG2 + 4),))
	yield Case('pop past the top', [0x58], regs=((RSP, SEG2 + SEG2_SIZE - 4),))
	yield Case('store into the code', [0x48, 0x89] + m(0, RBX, 0), regs=((RBX, ENTRY), (RAX, PATTERN)))
	yield Case('load below the segment',[0x48, 0x8B] + m(0, RBX, -8), regs=((RBX, SEG2),))
	yield Case('load below the segment, far', [0x48, 0x8B] + far(0, RBX, -0x1000), regs=((RBX, SEG2 + 0x800),))
	# the start of image.scm
	yield Case('start', [0xBB, *le(CELLS, 4), 0xBC, *le(SEG2 + SEG2_SIZE, 4)], raw=True, steps=2)
	# the sequences of select.scm around syscall
	yield Case('exit', [0xFF] + m(6, RBX, 0) + [0x5F, 0x6A, 0x3C, 0x58, 0x0F, 0x05], mem=((CELLS, 300),), steps=4, exits=True)


def two(o, mod, j, b, rest=()):
	return [0x48 + 4 * (j >> 3) + (b >> 3), *o, mod + 8 * (j & 7) + (b & 7), *rest]


def reg_cases():
	"""
	The forms of regs.mm0 on all registers, the octets that it leaves to ins.mm0 among them
	"""
	quads = (0x8B, 0x03, 0x2B, 0x23, 0x0B, 0x3B)
	every = [(j, b) for j in range(16) for b in range(16)]
	some = [(j, b) for j, b in every if b in (j, (5 * j + 3) % 16, (j + 8) % 16)]
	values = ((0, 0), (5, 7), (7, 5), (WORD - 1, 1), (HALF, HALF - 1), (PATTERN, 0x0F0FF0F0AA5533CC))
	at = SEG2 + 0x2000
	for o in quads:
		for j, b in every if o == 0x8B else some:
			yield Case(f'{o:02x} r{j}, r{b}', two([o], 0xC0, j, b), regs=((b, PATTERN | 1), (j, PATTERN)))
		for x, y in values:
			yield Case(f'{o:02x} r9={x:#x}, rsi={y:#x}', two([o], 0xC0, R9, RSI), regs=((R9, x), (RSI, y)))
			yield Case(f'{o:02x} r13={x:#x}, [d32]={y:#x}', two([o], 0, 13, 4, [0x25, *le(at, 4)]), regs=((13, x),), mem=((at, y),))
		for j in range(16):
			yield Case(f'{o:02x} r{j}, [d32]', two([o], 0, j, 4, [0x25, *le(at + 8 * j, 4)]), mem=((at + 8 * j, PATTERN),))
		# below the 2nd segment, and the last addresses
		for d in (SEG2 - 4, 0x80000000, 0xFFFFFFF8):
			yield Case(f'{o:02x} rdx, [{d:#x}]', two([o], 0, RDX, 4, [0x25, *le(d, 4)]))
	for j in range(16):
		yield Case(f'mov [d32], r{j}', two([0x89], 0, j, 4, [0x25, *le(at + 8, 4)]))
	yield Case('mov [d32] in the code', two([0x89], 0, RDX, 4, [0x25, *le(ENTRY, 4)]))
	for g in (0, 1, 4, 5, 7):
		for b in range(16):
			yield Case(f'81 /{g} r{b}, 100', two([0x81], 0xC0, g, b, le(100, 4)), regs=((b, PATTERN),))
		for x in (0, 1, 100, 2**31, HALF, WORD - 1, PATTERN):
			for i in (0, 1, 100, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
				yield Case(f'81 /{g} r14={x:#x}, {i:#x}', two([0x81], 0xC0, g, 14, le(i, 4)), regs=((14, x),))
	for j, b in every:
		if b in (4, 12):
			continue
		regs = ((j, PATTERN), (b, at))
		yield Case(f'mov r{j}, [r{b}+0]', two([0x8B], 0x40, j, b, [0]), regs=regs, mem=((at, WORD - 5),))
		yield Case(f'mov [r{b}+0], r{j}', two([0x89], 0x40, j, b, [0]), regs=regs)
		yield Case(f'movzx r{j}, byte [r{b}+0]', two([0x0F, 0xB6], 0x40, j, b, [0]), regs=regs, mem=((at, PATTERN),))
		yield Case(f'mov byte [r{b}+0], r{j}', two([0x88], 0x40, j, b, [0]), regs=regs, mem=((at, WORD - 1),))
	for j, b in every:
		yield Case(f'movzx r{j}, r{b} octet', two([0x0F, 0xB6], 0xC0, j, b), regs=((b, PATTERN ^ 0x80),))
	for a in (0, SEG2 - 1, HALF, WORD - 1):
		yield Case(f'mov r8, [r9={a:#x}]', two([0x8B], 0x40, R8, R9, [0]), regs=((R9, a),))
		yield Case(f'mov [r9={a:#x}], r8', two([0x89], 0x40, R8, R9, [0]), regs=((R9, a),))
	for b in range(16):
		for k in (0, 1, 31, 32, 63):
			yield Case(f'shl r{b}, {k}', two([0xC1], 0xC0, 4, b, [k]), regs=((b, PATTERN),))
			yield Case(f'shr r{b}, {k}', two([0xC1], 0xC0, 5, b, [k]), regs=((b, PATTERN),))
		for x in (0, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
			yield Case(f'mov r{b}d, {x:#x}', [0x41] * (b >> 3) + [0xB8 + (b & 7)] + le(x, 4))
		yield Case(f'mov r{b}, imm64', mov_imm(b, PATTERN ^ b))
	yield Case('jmp forward', lambda after, before, third: [0xE9] + le(((third or 0) - after) % 2**32, 4))
	yield Case('jmp back', lambda after, before, third: [0xE9] + le((before - after) % 2**32, 4))
	yield Case('jmp to the next', [0xE9, 0, 0, 0, 0])
	yield Case('jmp rcx', lambda after, before, third: mov_imm(RCX, third or 0) + [0xFF, 0xE1], steps=2)
	yield from wide_cases(every, some)
	yield from signed_cases()
	yield from more_cases(every, some)


def more_cases(every, some):
	"""
	XOR, SAR, the shifts by cl, MOVSXD, CQO and IDIV
	"""
	edges = (0, 1, 5, HALF - 1, HALF, HALF + 1, WORD - 7, WORD - 1, PATTERN)
	# all of the flags that an instruction may set, and none
	flags = (0x202, 0xAD7)
	for j, b in every:
		yield Case(f'xor r{j}, r{b}', two([0x33], 0xC0, j, b), regs=((b, PATTERN | 1), (j, 0x0F0FF0F0AA5533CC)))
		yield Case(f'movsxd r{j}, r{b}', two([0x63], 0xC0, j, b), regs=((j, PATTERN), (b, 0x1234567890ABCDEF)), flags=0xAD7)
	for x in edges:
		for y in edges:
			yield Case(f'xor r9={x:#x}, rsi={y:#x}', two([0x33], 0xC0, R9, RSI), regs=((R9, x), (RSI, y)))
	for x in (*BOUNDARY, PATTERN, 2**32 + 2**31, WORD - 2**31):
		for f in flags:
			yield Case(f'movsxd r9, rsi={x:#x}, flags {f:#x}', two([0x63], 0xC0, R9, RSI), regs=((RSI, x),), flags=f)
			yield Case(f'cqo, rax={x:#x}, flags {f:#x}', [0x48, 0x99], regs=((RAX, x),), flags=f)
	for b in range(16):
		for k in (0, 1, 31, 32, 63):
			for x in (PATTERN, PATTERN - HALF):
				yield Case(f'sar r{b}={x:#x}, {k}', two([0xC1], 0xC0, 7, b, [k]), regs=((b, x),))
		for g in (4, 5, 7):
			yield Case(f'd3 /{g} r{b}, cl=5', two([0xD3], 0xC0, g, b), regs=((b, PATTERN), (RCX, 0x9ABCDEF012345605)))
	for x in edges:
		for k in (0, 1, 2, 62, 63):
			yield Case(f'sar r14={x:#x}, {k}', two([0xC1], 0xC0, 7, 14, [k]), regs=((14, x),))
		for g in (4, 5, 7):
			for c in (0, 1, 31, 32, 33, 62, 63, 64, 65, 127, 128, 255, 256, WORD - 64, WORD - 1):
				for f in flags:
					yield Case(f'd3 /{g} rdi={x:#x}, rcx={c:#x}, flags {f:#x}', two([0xD3], 0xC0, g, RDI), regs=((RDI, x), (RCX, c)), flags=f)
	# after cqo, then any 128 bits, at the edges of what fits
	for x in edges:
		for y in edges:
			yield Case(f'cqo; idiv rax={x:#x}, rcx={y:#x}', [0x48, 0x99, *two([0xF7], 0xC0, 7, RCX)], regs=((RAX, x), (RCX, y)), steps=2)
			for q in (0, 1, HALF - 1, HALF, HALF + 1):
				d = y if y < HALF else WORD - y
				for r in sorted({0, 1, d - 1} & set(range(2)) | {max(d - 1, 0)}):
					for sign in (1, -1):
						whole = sign * (q * d + r) % (WORD * WORD)
						yield Case(
							f'idiv {whole:#x}, r9={y:#x}', two([0xF7], 0xC0, 7, R9), regs=((RDX, whole // WORD), (RAX, whole % WORD), (R9, y)),
						)
	for b in range(16):
		yield Case(f'idiv r{b}', two([0xF7], 0xC0, 7, b), regs=((RAX, PATTERN), (RDX, 3), (b, 0x1234567)))
		yield Case(f'idiv r{b}, rdx = -1', two([0xF7], 0xC0, 7, b), regs=((RAX, PATTERN), (b, WORD - 0x1234567), (RDX, WORD - 1)))


def wide_cases(every, some):
	"""
	IMUL, MUL and DIV; DIV too with a quotient that does not fit
	"""
	for j, b in every:
		yield Case(f'imul r{j}, r{b}', two([0x0F, 0xAF], 0xC0, j, b), regs=((b, PATTERN | 1), (j, PATTERN)))
	for x in BOUNDARY:
		for y in (0, 1, 3, 2**32, HALF, WORD - 1):
			yield Case(f'imul r9={x:#x}, rsi={y:#x}', two([0x0F, 0xAF], 0xC0, R9, RSI), regs=((R9, x), (RSI, y)))
			yield Case(f'mul rax={x:#x}, rcx={y:#x}', two([0xF7], 0xC0, 4, RCX), regs=((RAX, x), (RCX, y)))
			for high in (0, 1, y - 1, y):
				if 0 <= high:
					yield Case(f'div {high:#x}:{x:#x}, rcx={y:#x}', two([0xF7], 0xC0, 6, RCX), regs=((RDX, high), (RAX, x), (RCX, y)))
	for b in range(16):
		yield Case(f'mul r{b}', two([0xF7], 0xC0, 4, b), regs=((RAX, PATTERN), (b, PATTERN | 5)))
		yield Case(f'div r{b}', two([0xF7], 0xC0, 6, b), regs=((RAX, PATTERN), (RDX, 3), (b, 0x1234567)))
		yield Case(f'div r{b}, rdx = 0', two([0xF7], 0xC0, 6, b), regs=((RAX, PATTERN), (b, 0x1234567), (RDX, 0)))


def signed_cases():
	jge = lambda to, after: [0x0F, 0x8D] + le((to - after) % 2**32, 4)
	for a in BOUNDARY:
		for b in sorted({0, 1, a, (a + 1) % WORD, (a - 1) % WORD, HALF - 1, HALF, WORD - 1}):
			regs = ((R9, a), (RSI, b))
			compare_them = two([0x3B], 0xC0, R9, RSI)
			yield Case(f'cmp r9={a:#x}, rsi={b:#x}; setl', compare_them + [0x0F, 0x9C, 0xC0], regs=regs, steps=2)
			yield Case(f'cmp r9={a:#x}, rsi={b:#x}; jge', lambda after, before, third, c=compare_them: c + jge(third or 0, after), regs=regs, steps=2)
		for i in (0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF):
			yield Case(f'cmp r14={a:#x}, {i:#x}; setl', two([0x81], 0xC0, 7, 14, le(i, 4)) + [0x0F, 0x9C, 0xC0], regs=((14, a),), steps=2)
	# SF, 0x80, and OF, 0x800, as they are set
	for flags in (0x202, 0x282, 0xA02, 0xA82):
		yield Case(f'setl, flags {flags:#x}', [0x0F, 0x9C, 0xC0], flags=flags)
		yield Case(f'jge back, flags {flags:#x}', lambda after, before, third: jge(before, after), flags=flags)


def mmap_sequence():
	"""
	bMmap of select.scm with the length in cell 0, its registers before the syscall in the model
	"""
	return [0xFF] + m(6, RBX, 0) + [
		0x5E, 0x31, 0xFF, 0x6A, 3, 0x5A, 0x41, 0xBA, 0x22, 0x40, 0, 0, 0x6A, 0xFF, 0x41, 0x58, 0x45, 0x31, 0xC9, 0x6A, 9, 0x58,
	]


def check_inventory(tree):
	"""
	The octets of the backends' instructions that INVENTORY does not have
	"""
	listed = set()
	for _, octets in INVENTORY:
		for t in re.findall(r'\b[0-9A-F]{2}\b', octets):
			listed.add(int(t, 16))
	known = listed
	missing = []
	for name in ('amd64-bootstrap/select.scm', 'amd64-bootstrap/ins.scm', 'amd64-baseline/select.scm', 'amd64-baseline/image.scm'):
		path = tree / 'backend' / name
		if not path.exists():
			continue
		for t in re.findall(r'#x([0-9A-Fa-f]+)', path.read_text()):
			v = int(t, 16)
			if v < 256 and v not in known:
				missing.append(f'{name}: #x{t}')
	return missing


def main():
	root = Path('.')
	defs = definitions(root)
	failures = [f'the .mm0 names {n} otherwise' for n in check_names(defs)]
	tree = Path(sys.argv[1]) if len(sys.argv) > 1 else root
	if (tree / 'backend/amd64-bootstrap').is_dir():
		failures += [f'not in the inventory: {x}' for x in check_inventory(tree)]
	tests = [*cases(), *reg_cases()]
	# each with a part of the names of cases that refute it
	mutations = {
		'disp8 unsigned': 'push [rbx-', 'SETB reads ZF': 'set92', 'REX.B ignored': '8b r', 'AND is OR': '23 r', 'OR is XOR': '0b r',
		'CMP has no sign': 'setl', 'DIV without rdx': 'div ', 'the halves swapped': 'mul ',
		'XOR is OR': 'xor r9', 'SAR is SHR': 'sar ', 'the count is not masked': 'd3 /', 'a count of 0 sets flags': 'rcx=0x40',
		'MOVSXD has no sign': 'movsxd', 'IDIV rounds down': 'idiv', 'the rest has the sign of the divisor': 'idiv',
		'IDIV of the least number by -1': 'cqo; idiv',
	}
	with tempfile.TemporaryDirectory() as tmp:
		for k, c in enumerate(tests):
			c.elf = c.build()
			c.path = Path(tmp) / f'{k}.elf'
			c.path.write_bytes(c.elf)
			c.path.chmod(0o700)
			if not value(defs, 'elf_file', File(list(c.elf))):
				failures.append(f'{c.name}: elf_file refuses the ELF')
		bad = bytearray(tests[0].elf)
		bad[0x44] = 7
		if value(defs, 'elf_file', File(list(bad))):
			failures.append('elf_file accepts flags 7 in the 1st program header')
		with ThreadPoolExecutor(os.cpu_count()) as pool:
			got = list(pool.map(lambda c: run(c.path), tests))
		for c, g in zip(tests, got, strict=True):
			d = compare(c, g)
			if d:
				failures.append(f'{c.name}: {d}')
		for mutation, part in mutations.items():
			if not any(compare(c, g, mutation) for c, g in zip(tests, got, strict=True) if part in c.name):
				failures.append(f'the wrong model "{mutation}" agrees with the CPU')
		# mmap as select.scm asks: the model's registers before the call satisfy elf_mmapAsk, and Linux gives fresh
		# memory or an error
		c = Case('mmap', mmap_sequence() + [0x0F, 0x05], mem=((CELLS, 0x2000),), steps=11)
		c.elf = c.build()
		c.path = Path(tmp) / 'mmap.elf'
		c.path.write_bytes(c.elf)
		c.path.chmod(0o700)
		s = c.predict()
		regs = {j: s.regs[j] for j in range(16)}
		if not value(defs, 'elf_mmapAsk', regs) or s.regs[RAX] != 9 or s.regs[RSI] != 0x2000:
			failures.append('the mmap of select.scm is not elf_mmapAsk')
		status, out = run(c.path)
		r = int.from_bytes(out[AREA : AREA + 8], 'little') if status == 0 and len(out) == AREA + 0x90 else None
		if r is None or not (WORD - 4096 < r or (r + 0x2000 <= 2**47 and (r + 0x2000 <= SEG2 or r >= SEG1 + len(c.elf)))):
			failures.append(f'mmap gives {r} with status {status}')
	for line in failures:
		print(f'FAIL: amd64 cpu: {line}', file=sys.stderr)
	if failures:
		sys.exit(1)
	print(f'ok: amd64 cpu, {len(tests)} ELFs, the names of the .mm0, {len(mutations)} wrong models refused')


if __name__ == '__main__':
	main()
