"""
The trusted amd64 model (model/amd64/mem/model.mm0, backend/amd64/layout/{isa,sys,wr8}.mm0) against the CPU: YAIR
programs compiled by the backend, untrusted (yair.scm, elf.scm), run here and must end as YAIR says, by the plain
integers below. An access out of bounds jumps to address 0, where the model has no step and the CPU raises SIGSEGV; a
startup that cannot reserve its memory stops on UD2, a SIGILL. 1 ELF per case, so a failure names its case. Then the
negative controls: cases with a wrong expectation, each of which must fail.

The instructions of bootstrap/sx-compiler/src/bk/emit.scm and the programs that run them:

	MOV r64, imm64; MOV [disp32], rax; MOV rdi, [disp32]; NOP; SYSCALL    all
	SUB rcx, rax; JRCXZ taken    all, in the startup
	UD2; JRCXZ not taken    noroom
	MOV rax, [disp32]; MOV rcx, [disp32]; ADD rax, rcx; SUB rax, rcx    add; sub
	SHR rcx, 63; MOV r64, r64; MOV [disp32], rdx    ltu
	MOV [disp32], rcx; SHR rcx, 32; SHL rcx, 32    shr32, shl32; shr32; shl32
	MOVZX eax, al    trunc8
	JMP rcx    branch, loop, rec, tab and, to address 0, each access out of bounds
	MOV rdx, [disp32]; MOVZX eax, byte [rdx + rcx]; MOV [rdx + rcx], al    load8; store8
	MOV rax, [rdx + rcx]; MOV [rdx + rcx], rax    load64, short7, short8; store64
	SHR rcx, K; MOV rax, [rdx + 8 rcx]; MOV [rdx + 8 rcx], rax    get0, get2, tab256; set2, rec

Usage: python3 -I cpu.py YA-ELAB, from the root of the tree
"""

import itertools
import json
import os
import resource
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path('cmd/yair')
WORD = 2**64
HALF = 2**63
BOUNDARY = (0, 1, HALF - 1, HALF, HALF + 1, WORD - 2, WORD - 1)
PATTERN = 0x8877665544332211
UNARY = (
	*BOUNDARY,
	127,
	128,
	255,
	256,
	257,
	2**32 - 1,
	2**32,
	2**32 + 1,
	0xFF00,
	PATTERN,
)

HEAP = (0, 127, 128, 255)
HEAP_SIZE = 5000
# the memory of the 8-octet accesses: distinct octets, no 0
HEAP64 = tuple(range(0xF1, 0xF1 - 64, -1))
# more than a page, of period 7: any 2 loads at indices 7 apart give 1 value
SEVEN = tuple(range(1, 8))
PAGES = 4096 + 16
# sizes of memories around that of 1 access
SHORT = (0, 1, 7, 8, 9)
CELLS = (PATTERN, HALF, WORD - 1, 7)
# indices past every bound, where a sum, a difference or the scaled index wraps
PAST = (2**32, 2**61, HALF - 1, HALF, HALF + 1, WORD - 1)

SEGV = -signal.SIGSEGV
ILL = -signal.SIGILL


def memory(size, octets):
	return f'(memory heap 64 (size {size}) (init {" ".join(map(str, octets))}))'


MEMORY = memory(HEAP_SIZE, HEAP)
MEMORY64 = memory(len(HEAP64), HEAP64)
TABLE = f'(cells-log2 2) (table t 64 (bv 64) (init {" ".join(map(str, CELLS))}))'
TABLE0 = '(table t 64 (bv 64) (init 7))'
SAME = '(let same (int_eq r want)) (exit same)'
LOAD = f'(let m (handle heap)) (let o (load m i 1 na)) (let r (int_zext 64 o)) {SAME}'
STORE = (
	'(let m (handle heap)) (let o (int_trunc 8 v)) (store m i 1 o na) '
	f'(let p (load m j 1 na)) (let r (int_zext 64 p)) {SAME}'
)
LOAD64 = f'(let m (handle heap)) (let r (load m i 8 na)) {SAME}'
# 8 octets stored, read back 1 at a time
STORE64 = (
	'(let m (handle heap)) (store m i 8 v na) '
	f'(let p (load m j 1 na)) (let r (int_zext 64 p)) {SAME}'
)
# a load, a store read back and the first octets restored, at indices 7 apart over a page, so that 1 of the accesses
# crosses into the next page wherever the memory starts; exits 1 when each value is as expected
PAGE64 = f"""(dialect int) {memory(PAGES, (SEVEN * PAGES)[:PAGES])} (entry)
(block main () (let i (const 64 0)) (jump loop (i)))
(block loop ((i (bv 64)))
	(let m (handle heap))
	(let want (const 64 {int.from_bytes(bytes((*SEVEN, SEVEN[0])), 'little')}))
	(let v (const 64 {PATTERN}))
	(let a (load m i 8 na))
	(store m i 8 v na)
	(let b (load m i 8 na))
	(store m i 8 want na)
	(let loaded (int_eq a want))
	(let kept (int_eq b v))
	(branch loaded ((jump second (i kept))) ((exit loaded))))
(block second ((i (bv 64)) (kept (bv 1)))
	(branch kept ((jump advance (i))) ((exit kept))))
(block advance ((i (bv 64)))
	(let step (const 64 7))
	(let next (int_add i step))
	(let end (const 64 4103))
	(let more (int_ltu next end))
	(branch more ((jump loop (next))) ((let ok (const 1 1)) (exit ok))))"""
GET = f'(let h (handle t)) (let r (table-get h i)) {SAME}'
SET = f'(let h (handle t)) (table-set h i v) (let r (table-get h j)) {SAME}'


def program(params, body, data=''):
	entry = ' '.join('0' for _ in params)
	typed = ' '.join(f'({x} (bv {1 if x == "bit" else 64}))' for x in params)
	return f'(dialect int) {data} (entry {entry}) (block main ({typed}) {body})'


# main's parameters are the values of a case. The programs with a parameter `want` exit 1 when the result is `want`
PROGRAMS = {
	'exit': program(['bit'], '(exit bit)'),
	'branch': program(
		['bit'],
		'(branch bit ((let y (const 1 0)) (exit y)) ((let n (const 1 1)) (exit n)))',
	),
	'const': program(['want'], f'(let r (const 64 {PATTERN})) {SAME}'),
	'eq': program(['a', 'b'], '(let c (int_eq a b)) (exit c)'),
	'ltu': program(['a', 'b'], '(let c (int_ltu a b)) (exit c)'),
	'add': program(['a', 'b', 'want'], f'(let r (int_add a b)) {SAME}'),
	'sub': program(['a', 'b', 'want'], f'(let r (int_sub a b)) {SAME}'),
	'trunc8': program(
		['a', 'want'], f'(let o (int_trunc 8 a)) (let r (int_zext 64 o)) {SAME}'
	),
	'shr32': program(['a', 'want'], f'(let r (int_shr32 a)) {SAME}'),
	'shl32': program(['a', 'want'], f'(let r (int_shl32 a)) {SAME}'),
	'load8': program(['i', 'want'], LOAD, MEMORY),
	'store8': program(['i', 'v', 'j', 'want'], STORE, MEMORY),
	'load64': program(['i', 'want'], LOAD64, MEMORY64),
	'store64': program(['i', 'v', 'j', 'want'], STORE64, MEMORY64),
	'page64': PAGE64,
	**{f'load64-{n}': program(['i', 'want'], LOAD64, memory(n, HEAP64[:n])) for n in SHORT},
	**{
		f'store64-{n}': program(['i', 'v', 'j', 'want'], STORE64, memory(n, HEAP64[:n]))
		for n in SHORT
	},
	'noroom': program(['i', 'want'], LOAD, MEMORY),
	'get0': program(['i', 'want'], GET, TABLE0),
	'get2': program(['i', 'want'], GET, TABLE),
	'set2': program(['i', 'v', 'j', 'want'], SET, TABLE),
}
EXAMPLES = ('hello', 'load', 'tab', 'tab256', 'loop', 'rec')


def cases64():
	"""
	The cases of `cases` whose access is 8 octets
	"""
	before = bytes(HEAP64)
	size = len(HEAP64)
	last = size - 8

	def stored(i, octets):
		return octets[:i] + PATTERN.to_bytes(8, 'little') + octets[i + 8 :]

	# every alignment at both ends
	for i in (*range(9), *range(last - 7, last + 1)):
		yield 'load64', (i, int.from_bytes(before[i : i + 8], 'little')), 1
		after = stored(i, before)
		for j in range(max(i - 2, 0), min(i + 10, size)):
			yield 'store64', (i, PATTERN, j, after[j]), 1
	yield 'page64', (), 1
	# 1 to 7 octets past the end, the end, and spans that wrap at 2^64
	for i in (*range(last + 1, size + 1), *PAST, *range(WORD - 8, WORD - 1)):
		yield 'load64', (i, 0), SEGV
		yield 'store64', (i, PATTERN, 0, HEAP64[0]), SEGV
	for n in SHORT:
		octets = before[:n]
		for i in range(n - 7):
			yield f'load64-{n}', (i, int.from_bytes(octets[i : i + 8], 'little')), 1
			after = stored(i, octets)
			for j in range(n):
				yield f'store64-{n}', (i, PATTERN, j, after[j]), 1
		for i in (*range(max(n - 7, 0), n + 1), WORD - 8, WORD - 7, WORD - 1):
			yield f'load64-{n}', (i, 0), SEGV
			yield f'store64-{n}', (i, PATTERN, 0, 0), SEGV


def cases():
	"""
	The cases `(PROGRAM, VALUES, OUTCOME)`, the outcome an exit status or minus a signal
	"""
	for bit in (0, 1):
		yield 'exit', (bit,), bit
		yield 'branch', (bit,), 1 - bit
	yield 'const', (PATTERN,), 1
	yield 'const', (PATTERN ^ HALF,), 0
	for a, b in itertools.product(BOUNDARY, repeat=2):
		yield 'ltu', (a, b), int(a < b)
		yield 'eq', (a, b), int(a == b)
		yield 'add', (a, b, (a + b) % WORD), 1
		yield 'sub', (a, b, (a - b) % WORD), 1
	for a in UNARY:
		yield 'trunc8', (a, a % 256), 1
		yield 'shr32', (a, a // 2**32), 1
		yield 'shl32', (a, a * 2**32 % WORD), 1

	for i, octet in (*enumerate(HEAP), (len(HEAP), 0), (HEAP_SIZE - 1, 0)):
		yield 'load8', (i, octet), 1
	# an octet with bits above it in the register, then its neighbours, then the last octet
	yield 'store8', (1, WORD - 128, 1, 128), 1
	yield 'store8', (1, WORD - 128, 0, HEAP[0]), 1
	yield 'store8', (1, WORD - 128, 2, HEAP[2]), 1
	yield 'store8', (HEAP_SIZE - 1, 255, HEAP_SIZE - 1, 255), 1
	for i in (HEAP_SIZE, *PAST):
		yield 'load8', (i, 0), SEGV
		yield 'store8', (i, 1, 0, 0), SEGV
	yield from cases64()
	yield 'noroom', (0, 0), ILL

	yield 'get0', (0, 7), 1
	for i in (1, *PAST):
		yield 'get0', (i, 7), SEGV
	for i, v in enumerate(CELLS):
		yield 'get2', (i, v), 1
		for j, w in enumerate(CELLS):
			yield 'set2', (i, 42, j, 42 if i == j else w), 1
	for i in (len(CELLS), *PAST):
		yield 'get2', (i, CELLS[0]), SEGV
		yield 'set2', (i, 42, 0, CELLS[0]), SEGV

	for name in EXAMPLES:
		yield name, (), 0


# 1 wrong expectation of each kind: another exit status, a trap where the program exits, an exit where it traps
CONTROLS = (
	('ltu', (0, 1), 0),
	('load8', (0, 0), SEGV),
	('store8', (HEAP_SIZE, 1, 0, 0), 1),
	('load64', (0, int.from_bytes(HEAP64[:8], 'big')), 1),
	('store64', (len(HEAP64) - 7, PATTERN, 0, HEAP64[0]), 1),
)


def shown(outcome):
	return f'exit {outcome}' if outcome >= 0 else signal.Signals(-outcome).name


def run(name, elf):
	def limits():
		# 1, not 0: with 0 a core still goes to a core_pattern that is a pipe
		resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
		if name == 'noroom':
			# below the 4 GiB a memory reserves
			resource.setrlimit(resource.RLIMIT_AS, (2**30, 2**30))

	return subprocess.run(
		[elf], stdin=subprocess.DEVNULL, preexec_fn=limits, timeout=10, check=False
	).returncode


def failures(tests, elfs):
	"""
	A line for each of TESTS that does not end as expected
	"""
	for (name, values, want), elf in zip(tests, elfs, strict=True):
		try:
			got = shown(run(name, elf))
		except subprocess.TimeoutExpired:
			got = 'no end in 10 s'
		if got != shown(want):
			yield f'{" ".join((name, *map(hex, values)))}: {got} on the CPU, not {shown(want)}'


def compiled(lisp, tests, scratch):
	"""
	The ELFs of TESTS, in the directory SCRATCH
	"""

	def translate(name):
		source = HERE / f'{name}.yair'
		if name in PROGRAMS:
			source = scratch / f'{name}.yair'
			source.write_text(PROGRAMS[name])
		subprocess.run(
			[lisp, '-I', '.', 'cmd/yair.scm', source, scratch / f'{name}.in'], check=True
		)

	with ThreadPoolExecutor(os.cpu_count()) as pool:
		list(pool.map(translate, (*PROGRAMS, *EXAMPLES)))
	elfs = [scratch / f'{k}.elf' for k in range(len(tests))]
	jobs = scratch / 'jobs'
	with jobs.open('w') as out:
		for (name, values, _), elf in zip(tests, elfs, strict=True):
			print(
				f'({json.dumps(f"{scratch / name}.in")} {json.dumps(str(elf))}',
				*values,
				')',
				file=out,
			)
	subprocess.run([lisp, '-I', '.', HERE / 'elf.scm', jobs], check=True)
	for elf in elfs:
		elf.chmod(0o700)
	return elfs


def main():
	tests = [*cases()]
	with tempfile.TemporaryDirectory() as tmp:
		elfs = compiled(sys.argv[1], [*tests, *CONTROLS], Path(tmp))
		failed = [*failures(tests, elfs[: len(tests)])]
		refused = [*failures(CONTROLS, elfs[len(tests) :])]
	for line in failed:
		print(f'FAIL: cpu: {line}', file=sys.stderr)
	if len(refused) != len(CONTROLS):
		print(
			f'FAIL: cpu: a wrong expectation holds, refused are only {refused}',
			file=sys.stderr,
		)
	if failed or len(refused) != len(CONTROLS):
		sys.exit(1)
	print(f'ok: cpu, {len(tests)} ELFs')
	print(f'ok: cpu, {len(CONTROLS)} wrong expectations refused')


if __name__ == '__main__':
	main()
