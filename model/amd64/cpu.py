"""
The trusted model of the bootstrap backend's instructions (model/amd64/ins.mm0) and of its ELF (model/linux/elf.mm0)
against the CPU. Each case is an ELF of the layout of backend/amd64-bootstrap/image.scm: its code sets memory, RFLAGS
and all registers, runs the instructions under test, then writes the registers, RFLAGS and memory to stdout. A
transcription of the model here predicts them; what the model leaves open is not compared. The octets and registers
that ins.mm0 names, and `elf_file` and `elf_mmapAsk` themselves, are evaluated from the .mm0 text. Then the negative
controls: 2 wrong models, each of which must disagree with the CPU.

Where the tree, or the one named, has backend/amd64-bootstrap, also checks that every octet written in hex in its
select.scm and ins.scm is in INVENTORY.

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
SEG1, SEG2, SEG2_SIZE = 0x400000, 0x10000000, 0x10000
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
)

# -- The .mm0 definitions that name numbers, octets and the ELF, evaluated

DEFS_FILES = (
	'logic/word/widths.mm0',
	'model/amd64/address.mm0',
	'model/amd64/loader/loader.mm0',
	'model/amd64/cpu/decode.mm0',
	'model/amd64/cpu/host.mm0',
	'model/amd64/ins.mm0',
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
		+ le(0, 4) + [64, 0, 56, 0, 2, 0, 0, 0, 0, 0, 0, 0] + segment(5, SEG1, n, n) + segment(6, SEG2, 0, SEG2_SIZE)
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
	RFLAGS: the bits in MASK are those of VALUE, the others are not known
	"""

	def __init__(self, value, mask=WORD - 1):
		self.value, self.mask = value, mask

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
			if a + i not in s.mem or a + i < self.code_end and s.mem[a + i] != o:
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

	def cmp(self, s, a, c):
		s.flags = Flags((1 if a < c else 0) | (0x40 if a == c else 0), 0x41)

	def step(self, s):
		"""
		Run 1 instruction on S; False where there is no step
		"""
		try:
			return self.run(s)
		except KeyError:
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
		return None if status == SEGV else f'no step in the model, the CPU ends with {status}'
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
	if (words[16] ^ s.flags.value) & s.flags.mask:
		return f'RFLAGS {words[16]:#x} on the CPU, {s.flags.value:#x} on {s.flags.mask:#x} in the model'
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
	yield Case('start', [0xBB, 0x80, 0, 0, 0x10, 0xBC, 0, 0, 1, 0x10], raw=True, steps=2)
	# the sequences of select.scm around syscall
	yield Case('exit', [0xFF] + m(6, RBX, 0) + [0x5F, 0x6A, 0x3C, 0x58, 0x0F, 0x05], mem=((CELLS, 300),), steps=4, exits=True)


def mmap_sequence():
	"""
	bMmap of select.scm with the length in cell 0, its registers before the syscall in the model
	"""
	return [0xFF] + m(6, RBX, 0) + [
		0x5E, 0x31, 0xFF, 0x6A, 3, 0x5A, 0x41, 0xBA, 0x22, 0x40, 0, 0, 0x6A, 0xFF, 0x41, 0x58, 0x45, 0x31, 0xC9, 0x6A, 9, 0x58,
	]


def check_inventory(tree):
	"""
	The octets of the backend's instructions that INVENTORY does not have
	"""
	listed = set()
	for _, octets in INVENTORY:
		for t in re.findall(r'\b[0-9A-F]{2}\b', octets):
			listed.add(int(t, 16))
	known = listed
	missing = []
	for name in ('select.scm', 'ins.scm'):
		text = (tree / 'backend/amd64-bootstrap' / name).read_text()
		for t in re.findall(r'#x([0-9A-Fa-f]+)', text):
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
	tests = list(cases())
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
		for mutation in ('disp8 unsigned', 'SETB reads ZF'):
			if not any(compare(c, g, mutation) for c, g in zip(tests, got, strict=True)):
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
		if r is None or not (WORD - 4096 < r or (r + 0x2000 <= 2**47 and (r + 0x2000 <= SEG1 or r >= SEG2 + SEG2_SIZE))):
			failures.append(f'mmap gives {r} with status {status}')
	for line in failures:
		print(f'FAIL: amd64 cpu: {line}', file=sys.stderr)
	if failures:
		sys.exit(1)
	print(f'ok: amd64 cpu, {len(tests)} ELFs, the names of the .mm0, 2 wrong models refused')


if __name__ == '__main__':
	main()
