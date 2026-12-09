"""Untrusted L0 emitter: YAIR hello fixture -> static ELF64 amd64 image (R4.1-path section 4 profile).

Usage: python3 -I emit.py FIXTURE OUT
"""

import os
import re
import struct
import sys
from dataclasses import dataclass

BASE = 0x400000
PAGE = 4096
EHDR_SIZE = 64
PHDR_SIZE = 56
ENTRY = BASE + EHDR_SIZE + PHDR_SIZE

WORD_MAX = 2**64 - 1
# Linux MAX_RW_COUNT: larger requests are silently truncated by the kernel
WRITE_COUNT_MAX = 0x7FFFF000
IMAGE_SIZE_MAX = 2**31

SYS_WRITE = 1
SYS_EXIT = 60
STDOUT = 1

# REX.W + B8+r: mov r64, imm64
MOV_IMM64 = {"rax": b"\x48\xb8", "rdx": b"\x48\xba", "rsi": b"\x48\xbe", "rdi": b"\x48\xbf"}
SYSCALL = b"\x0f\x05"
MOV_SIZE = 10
WRITE_SIZE = 4 * MOV_SIZE + len(SYSCALL)
EXIT_SIZE = 2 * MOV_SIZE + len(SYSCALL)


class FixtureError(Exception):
	pass


@dataclass(frozen=True)
class Write:
	offset: int
	count: int


@dataclass(frozen=True)
class Program:
	data: bytes
	writes: tuple[Write, ...]
	exit_bit: int


IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
NAT = re.compile(r"0|[1-9][0-9]*|0x[0-9A-Fa-f]+")
TOKEN = re.compile(r'--[^\n]*|\s+|"[^"]*"|[A-Za-z0-9_]+|.')


class Atom(str):
	line: int


class Form(list):
	def __init__(self, line: int):
		super().__init__()
		self.line = line


def covered_ranges(stores):
	ranges = []
	for start, end, _ in sorted(stores):
		if ranges and start <= ranges[-1][1]:
			ranges[-1] = (ranges[-1][0], max(end, ranges[-1][1]))
		else:
			ranges.append((start, end))
	return ranges


class Parser:
	def __init__(self, path: str, text: str):
		self.path = path
		self.text = text
		self.line = 1
		self.handle: str | None = None
		self.consts: dict[str, tuple[int, int]] = {}
		self.ops: list[Form] = []

	def error(self, msg: str) -> FixtureError:
		return FixtureError(f"{self.path}:{self.line}: {msg}")

	def forms(self) -> list:
		stack = [Form(1)]
		self.line = 1
		for match in TOKEN.finditer(self.text):
			token = match[0]
			if token == "(":
				form = Form(self.line)
				stack[-1].append(form)
				stack.append(form)
			elif token == ")":
				if len(stack) == 1:
					raise self.error("unexpected `)`")
				stack.pop()
			elif not token.isspace() and not token.startswith("--"):
				if token == '"':
					raise self.error("unterminated string")
				if len(stack) == 1:
					raise self.error("expected a top-level form")
				atom = Atom(token)
				atom.line = self.line
				stack[-1].append(atom)
			self.line += token.count("\n")
		if len(stack) != 1:
			self.line = stack[-1].line
			raise self.error("unclosed `(`")
		return stack[0]

	def name(self, token) -> str:
		if not isinstance(token, str) or not IDENT.fullmatch(token):
			raise self.error("expected an identifier")
		return token

	def nat(self, token) -> int:
		if not isinstance(token, str) or not NAT.fullmatch(token):
			raise self.error("expected a natural literal (decimal without leading zeros, or hex)")
		try:
			return int(token, 0)
		except ValueError:
			raise self.error("decimal literal too long") from None

	def operand(self, token, width: int) -> int:
		name = self.name(token)
		if name not in self.consts:
			raise self.error(f"unbound bit-vector name {name!r}")
		bound_width, value = self.consts[name]
		if bound_width != width:
			raise self.error(f"wrong bit width for {name!r}")
		return value

	def memory_op(self, memory, slot):
		if memory != self.handle:
			raise self.error("unknown memory handle")
		self.name(slot)

	def parse(self) -> Program:
		return self.validate(self.forms())

	def validate(self, forms) -> Program:
		self.consts.clear()
		self.ops = []
		self.handle = None
		sys_enabled = bool(forms and forms[0][:1] == ["dialect"])
		if sys_enabled:
			dialect, *forms = forms
			self.line = dialect.line
			if dialect != ["dialect", "sys"]:
				raise self.error("expected (dialect sys)")
		if len(forms) != 1:
			if len(forms) > 1:
				self.line = forms[1].line
			raise self.error("expected exactly one block")
		block = forms[0]
		self.line = block.line
		match block:
			case ["block", label, params, ghost, pre, *ops]:
				self.name(label)
			case _:
				raise self.error("expected (block name (parameters) (ghost) (pre FORMULA) ...)")
		self.line = params.line
		match params:
			case [[handle, ["mem", "64"]]]:
				self.handle = self.name(handle)
			case _:
				raise self.error("expected one (mem 64) parameter")
		self.line = ghost.line
		if ghost != ["ghost"]:
			raise self.error("expected (ghost)")
		self.line = pre.line
		match pre:
			case ["pre", str(formula)] if formula.startswith('"') and formula[1:-1].strip() and "\\" not in formula:
				pass
			case _:
				raise self.error("expected (pre FORMULA) with a nonempty string without backslashes")

		stores = []
		writes: list[Write] = []
		exit_bit = None
		size = 0
		for op in ops:
			self.line = op.line
			if not isinstance(op, Form):
				raise self.error("expected an operation")
			if exit_bit is not None:
				raise self.error("unexpected operation after exit")
			match op:
				case ["let", name, ["const", n, v]]:
					name = self.name(name)
					if name == self.handle or name in self.consts:
						raise self.error(f"name {name!r} already bound")
					width, value = self.nat(n), self.nat(v)
					if not width or value.bit_length() > width:
						raise self.error("invalid width or value outside bit-vector range")
					self.consts[name] = (width, value)
				case ["store", memory, addr, k, v, "na", slot]:
					if writes:
						raise self.error("store must precede all writes")
					self.memory_op(memory, slot)
					offset, count = self.operand(addr, 64), self.nat(k)
					if not count:
						raise self.error("store width must be positive")
					value = self.operand(v, 8 * count)
					end = offset + count
					size = max(size, end)
					stores.append((offset, end, value))
				case ["sys_write1", memory, addr, length, slot]:
					if not sys_enabled:
						raise self.error("sys_write1 requires (dialect sys)")
					self.memory_op(memory, slot)
					offset, count = self.operand(addr, 64), self.operand(length, 64)
					if count > WRITE_COUNT_MAX:
						raise self.error(f"count {count} exceeds Linux write bound {WRITE_COUNT_MAX}")
					if offset + count > size:
						raise self.error("slice outside data image")
					if not writes:
						covered = covered_ranges(stores)
					if count and not any(a <= offset and offset + count <= b for a, b in covered):
						raise self.error("slice not covered by stores")
					writes.append(Write(offset, count))
				case ["exit", bit]:
					exit_bit = self.operand(bit, 1)
				case ["store", *_]:
					raise self.error("expected (store m addr k value na theorem)")
				case ["sys_write1", *_]:
					raise self.error("expected (sys_write1 m addr length theorem)")
				case _:
					raise self.error("unsupported or malformed operation")
		if exit_bit is None:
			raise self.error("block must end with exit")
		if EHDR_SIZE + PHDR_SIZE + WRITE_SIZE * len(writes) + EXIT_SIZE + size > IMAGE_SIZE_MAX:
			raise self.error("data exceeds image size bound")
		data = bytearray(size)
		for start, end, value in stores:
			data[start:end] = value.to_bytes(end - start, "little")
		self.ops = ops
		return Program(bytes(data), tuple(writes), exit_bit)


def read_program(path) -> Program:
	with open(path, encoding="utf-8") as f:
		return Parser(str(path), f.read()).parse()


def mov(reg: str, imm: int) -> bytes:
	return MOV_IMM64[reg] + struct.pack("<Q", imm)


def lower(prog: Program) -> bytes:
	code_size = WRITE_SIZE * len(prog.writes) + EXIT_SIZE
	data_base = ENTRY + code_size
	code = bytearray()
	for w in prog.writes:
		code += mov("rax", SYS_WRITE) + mov("rdi", STDOUT)
		code += mov("rsi", data_base + w.offset) + mov("rdx", w.count) + SYSCALL
	code += mov("rax", SYS_EXIT) + mov("rdi", prog.exit_bit) + SYSCALL
	assert len(code) == code_size
	return bytes(code)


def elf_image(code: bytes, data: bytes) -> bytes:
	size = EHDR_SIZE + PHDR_SIZE + len(code) + len(data)
	if size > IMAGE_SIZE_MAX:
		raise FixtureError(f"image of {size} octets exceeds profile bound {IMAGE_SIZE_MAX}")
	ident = b"\x7fELF" + bytes([2, 1, 1, 0]) + bytes(8)  # ELFCLASS64, LSB, EV_CURRENT, SYSV
	ehdr = ident + struct.pack(
		"<HHIQQQIHHHHHH",
		2,  # ET_EXEC
		0x3E,  # EM_X86_64
		1,  # EV_CURRENT
		ENTRY,
		EHDR_SIZE,  # e_phoff
		0,  # e_shoff
		0,  # e_flags
		EHDR_SIZE,
		PHDR_SIZE,
		1,  # e_phnum
		0,  # e_shentsize
		0,  # e_shnum
		0,  # e_shstrndx
	)
	phdr = struct.pack(
		"<IIQQQQQQ",
		1,  # PT_LOAD
		5,  # PF_R | PF_X
		0,  # p_offset
		BASE,
		BASE,
		size,  # p_filesz
		size,  # p_memsz
		PAGE,
	)
	image = ehdr + phdr + code + data
	assert len(ehdr) == EHDR_SIZE and len(phdr) == PHDR_SIZE and len(image) == size
	return image


def main(argv: list[str]) -> int:
	if len(argv) != 3:
		print(f"usage: {argv[0]} FIXTURE OUT", file=sys.stderr)
		return 2
	src, out = argv[1], argv[2]
	try:
		prog = read_program(src)
		image = elf_image(lower(prog), prog.data)
		tmp = f"{out}.tmp"
		with open(tmp, "wb") as f:
			f.write(image)
		os.chmod(tmp, 0o755)
		os.replace(tmp, out)
	except (FixtureError, OSError, UnicodeDecodeError) as e:
		print(f"emit: {e}", file=sys.stderr)
		return 1
	return 0


if __name__ == "__main__":
	sys.exit(main(sys.argv))
