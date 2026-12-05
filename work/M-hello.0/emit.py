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


IDENT = r"[A-Za-z_][A-Za-z0-9_]*"
OPERAND = rf"(?:{IDENT}|0x[0-9A-Fa-f]+|[0-9]+)"
RE_MEMORY = re.compile(rf"memory\s+({IDENT})\s*=\s*\[([0-9A-Fa-f\s]*)\]")
RE_BLOCK = re.compile(rf"block\s+({IDENT})\s*\{{")
RE_LET = re.compile(rf"let\s+({IDENT})\s*:\s*({IDENT})\s*=\s*({OPERAND})")
RE_WRITE = re.compile(rf"sys_write1\(\s*({IDENT})\s*,\s*({OPERAND})\s*,\s*({OPERAND})\s*\)")
RE_EXIT = re.compile(rf"exit\s+({OPERAND})")
RE_OCTET = re.compile(r"[0-9A-Fa-f]{2}")
TYPES = {"word": WORD_MAX, "bit": 1}


class Parser:
	def __init__(self, path: str, text: str):
		self.path = path
		stripped = ((n, line.split("#", 1)[0].strip()) for n, line in enumerate(text.splitlines(), 1))
		self.lines = [(n, line) for n, line in stripped if line]
		self.pos = 0
		self.handle: str | None = None
		self.consts: dict[str, tuple[str, int]] = {}

	def error(self, msg: str) -> FixtureError:
		line = self.lines[self.pos][0] if self.pos < len(self.lines) else "eof"
		return FixtureError(f"{self.path}:{line}: {msg}")

	def next_line(self, what: str) -> str:
		if self.pos >= len(self.lines):
			raise self.error(f"expected {what}")
		return self.lines[self.pos][1]

	def literal(self, text: str) -> int | None:
		if text.startswith("0x"):
			return int(text, 16)
		if not text.isdigit():
			return None
		if len(text) > 1 and text[0] == "0":
			raise self.error(f"leading zero in decimal literal {text!r}")
		return int(text)

	def operand(self, text: str, ty: str) -> int:
		value = self.literal(text)
		if value is None:
			if text not in self.consts:
				raise self.error(f"unbound name {text!r}")
			bound_ty, value = self.consts[text]
			if bound_ty != ty:
				raise self.error(f"{text!r} has type {bound_ty}, expected {ty}")
		if value > TYPES[ty]:
			raise self.error(f"literal {text} does not fit {ty}")
		return value

	def parse(self) -> Program:
		m = RE_MEMORY.fullmatch(self.next_line("memory declaration"))
		if not m:
			raise self.error("expected `memory NAME = [octets]`")
		self.handle = m[1]
		octets = m[2].split()
		if not all(RE_OCTET.fullmatch(o) for o in octets):
			raise self.error("memory octets must be two hex digits each")
		data = bytes(int(o, 16) for o in octets)
		self.pos += 1

		if not RE_BLOCK.fullmatch(self.next_line("block")):
			raise self.error("expected `block NAME {`")
		self.pos += 1

		writes: list[Write] = []
		while True:
			line = self.next_line("statement")
			if m := RE_LET.fullmatch(line):
				name, ty, value = m[1], m[2], m[3]
				if ty not in TYPES:
					raise self.error(f"unknown type {ty!r}")
				if name in self.consts or name == self.handle:
					raise self.error(f"name {name!r} already bound")
				if self.literal(value) is None:
					raise self.error("let binds a literal only")
				self.consts[name] = (ty, self.operand(value, ty))
			elif m := RE_WRITE.fullmatch(line):
				if m[1] != self.handle:
					raise self.error(f"unknown memory handle {m[1]!r}")
				offset = self.operand(m[2], "word")
				count = self.operand(m[3], "word")
				if count > WRITE_COUNT_MAX:
					raise self.error(f"count {count} exceeds Linux write bound {WRITE_COUNT_MAX}")
				if offset + count > len(data):
					raise self.error(f"slice [{offset}, {offset + count}) outside memory of {len(data)} octets")
				writes.append(Write(offset, count))
			elif m := RE_EXIT.fullmatch(line):
				exit_bit = self.operand(m[1], "bit")
				self.pos += 1
				break
			elif line == "}":
				raise self.error("block must end with exit")
			else:
				raise self.error(f"unsupported statement {line!r}")
			self.pos += 1

		if self.next_line("`}` after exit") != "}":
			raise self.error("block must end with `}` right after exit")
		self.pos += 1
		if self.pos != len(self.lines):
			raise self.error("trailing input after block")
		return Program(data, tuple(writes), exit_bit)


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
		with open(src, encoding="ascii") as f:
			prog = Parser(src, f.read()).parse()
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
