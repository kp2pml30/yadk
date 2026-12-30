# The official tests of WASM, files `*.wast`, against the compiler. Each module becomes an ELF with ./calls.myair, which gets all calls of the module on stdin at once.
#   official.py PARTS SCRATCH JOBS [--lines] DIR ...: PARTS has front, calls and baseline, SCRATCH is an empty directory; with --lines each command that is left out has its line
# wasm-tools, WASM_TOOLS or in the PATH, splits a file into its modules and commands. Exits with 1 if a command fails
import json
import os
import re
import struct
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TOOLS = os.environ.get('WASM_TOOLS', 'wasm-tools')
SECONDS = 60
TYPES = {'i32': 0x7F, 'i64': 0x7E, 'f32': 0x7D, 'f64': 0x7C}
# from this number of ../reasons.myair on it is what the compiler can't do
LIMITS = 48
REASONS = {
	int(m[1]): m[2] for m in re.finditer(r'^\(define \S+ (\d+)\) # (.*)$', (Path(__file__).parent / '../reasons.myair').read_text(encoding='utf-8'), re.M)
}
OTHER_MODULE = 'a function of another module of the tests: a program has 1 module'
CHANGED = 'a call of a module after another one, left out, that imports from it and may have changed it'


class Skipped(Exception):
	pass


class Failed(Exception):
	pass


# -- The files

# the place behind the form at I
def end_of_form(text, i):
	depth = 0
	while True:
		if text[i] == '"':
			i = re.compile(r'"(?:[^"\\]|\\.)*"').match(text, i).end()
			continue
		depth += (text[i] == '(') - (text[i] == ')')
		i += 1
		if depth == 0:
			return i


# What wasm-tools doesn't know any more: the asserts for a NaN, whose type is that of the answer, and the number of a memory or table in front of a segment. And it writes a
# table with its elements inside as a later WASM does, so these get a segment of their own
def with_new_forms(text):
	text = re.sub(r'\((data|elem) (?:\$[^\s()]+|0(?:x0+)?) +(?=\()', r'(\1 ', text)
	out, at = [], 0
	for m in re.finditer(r'\(assert_return_(canonical|arithmetic)_nan\s*|(\(table[^;]*?)funcref\s*(?=\(elem\b)', text):
		end = end_of_form(text, m.end())
		form = text[m.end() : end]
		if m[1]:
			new = f'(assert_return {form} (f32.const nan:{m[1]})'
		else:
			end = text.index(')', end) + 1
			functions = form.removeprefix('(elem').removesuffix(')')
			n = len(functions.split())
			new = f'{m[2]}{n} {n} funcref) (elem (i32.const 0) {functions})'
		out += [text[at : m.start()], new]
		at = end
	return ''.join(out) + text[at:]


def unsigned(octets, at):
	n = shift = 0
	while True:
		n |= (octets[at] & 127) << shift
		shift, at = shift + 7, at + 1
		if octets[at - 1] < 128:
			return n, at


# whether there is an import of this module
def imports_from(wasm, name):
	at = 8
	while at < len(wasm):
		number, (size, start) = wasm[at], unsigned(wasm, at + 1)
		at = start + size
		if number == 2:
			return bytes([len(name)]) + name.encode() in wasm[start:at]
	return False


def commands_of(path, scratch):
	scratch.mkdir()
	(scratch / 'in.wast').write_text(with_new_forms(path.read_text(encoding='utf-8')), encoding='utf-8')
	r = subprocess.run([TOOLS, 'json-from-wast', scratch / 'in.wast', '-o', scratch / 'out.json', '--wasm-dir', scratch], capture_output=True, text=True, timeout=SECONDS, check=False)
	if r.returncode != 0:
		raise Failed(f'wasm-tools: {r.stderr.strip()}')
	return json.loads((scratch / 'out.json').read_text(encoding='utf-8'))['commands']


# -- The compiler and its programs

class Compiler:
	def __init__(self, parts):
		self.front, self.baseline, self.calls = parts / 'front', parts / 'baseline', (parts / 'calls').read_bytes()

	# the number of the reason, or 0 and the records
	def records(self, wasm):
		r = subprocess.run([self.front], input=self.calls + wasm.read_bytes(), capture_output=True, timeout=SECONDS, check=False)
		if r.returncode == 1:
			return int(r.stderr[14:16], 16), None
		if r.returncode != 0:
			raise Failed(f'the front ends with {r.returncode}')
		return 0, r.stdout

	def elf(self, wasm):
		why, records = self.records(wasm)
		if why >= LIMITS:
			raise Skipped(REASONS[why])
		if why:
			raise Failed(f'refused: {REASONS[why]}')
		r = subprocess.run([self.baseline], input=records, capture_output=True, timeout=SECONDS, check=False)
		if r.returncode != 0:
			raise Failed(f'the baseline ends with {r.returncode}: {r.stderr!r}')
		out = wasm.with_suffix('.elf')
		out.write_bytes(r.stdout)
		out.chmod(0o755)
		return out

	# the status and the lines
	def run(self, wasm, calls=b''):
		elf = self.elf(wasm)
		r = subprocess.run([elf], input=calls, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=SECONDS, check=False)
		elf.unlink()
		return r.returncode, r.stdout.decode(errors='replace').splitlines()


def call_of(action):
	name, args = action['field'].encode(), action.get('args', [])
	kind = {'invoke': 0, 'get': 3}[action['type']]
	padded = name + bytes(-len(name) % 8)
	return struct.pack('<3Q', kind, len(name), len(args)) + padded + b''.join(struct.pack('<Q', int(a['value']) % 2**64) for a in args)


# -- What a command wants

def is_trap(line, text):
	reason = line.removeprefix('wasm trap: ')
	# some tests have the number of the element behind the reason
	return line != reason and reason.startswith('wasm `unreachable`' if text == 'unreachable' else re.sub(r'^(uninitialized element) \d+$', r'\1', text))


def is_value(word, bits, want):
	value = want['value']
	if not value.startswith('nan:'):
		return word == int(value) % 2**bits
	fraction = 23 if bits == 32 else 52
	size, quiet = word % 2 ** (bits - 1), 2 ** (bits - 1) - 2 ** (fraction - 1)
	return size == quiet if value == 'nan:canonical' else size >= quiet


# the line that answers the command
def check_answer(command, line):
	kind = command['type']
	if kind in ('assert_trap', 'assert_exhaustion'):
		if not is_trap(line, command['text']):
			raise Failed(f'{line}, not a trap: {command["text"]}')
		return
	if not line.startswith('= '):
		raise Failed(line)
	if kind == 'action':
		return
	expected, (code, digits) = command['expected'], (int(x, 16) for x in line[2:].split())
	if not expected:
		if code:
			raise Failed(f'{line}, but no result is expected')
		return
	name = next((n for n, c in TYPES.items() if c == code), None)
	bits = 32 if name in ('i32', 'f32') else 64
	want = expected[0]
	if len(expected) != 1 or name is None or not (name == want['type'] or (want['value'].startswith('nan:') and name[0] == 'f')) or not is_value(digits % 2**bits, bits, want):
		raise Failed(f'{line}, not {expected}')


class File:
	def __init__(self, path, scratch, compiler):
		self.path, self.scratch, self.compiler = path, scratch, compiler
		self.passed, self.failed, self.skipped = 0, [], []
		# those that `register` gave a name; imports.wast has a module `test`, whose functions calls.myair has too
		self.registered = set()

	def one(self, command, f):
		try:
			f()
			self.passed += 1
		except (Skipped, Failed, subprocess.TimeoutExpired) as e:
			self.not_passed(command, e)

	def not_passed(self, command, e):
		if isinstance(e, Skipped):
			self.skipped.append((command['line'], str(e)))
		else:
			self.failed.append((command['line'], f'{command["type"]}: {e}'))

	def test(self):
		try:
			commands = commands_of(self.path, self.scratch)
		except Failed as e:
			self.failed.append((0, str(e)))
			return self
		# a module, its calls, and those after a change by a module that is left out
		modules, by_name, here, exporters = [], {}, None, {}
		for c in commands:
			kind = c['type']
			if c.get('module_type') != 'text' and 'filename' in c:
				wasm = (self.scratch / c['filename']).read_bytes()
				if kind == 'module' or kind in ('assert_unlinkable', 'assert_uninstantiable'):
					for name, m in exporters.items():
						if name != 'test' and imports_from(wasm, name):
							m[3].append(c['line'])
			if kind == 'module':
				here = (c, [], [], [])
				modules.append(here)
				if 'name' in c:
					by_name[c['name']] = here
			elif kind == 'register':
				self.registered.add(c['as'])
				exporters[c['as']] = by_name[c['name']] if 'name' in c else here
				self.passed += 1
			elif 'action' in c:
				m = by_name[c['action']['module']] if 'module' in c['action'] else here
				m[2 if m[3] else 1].append(c)
			else:
				self.one(c, lambda c=c: self.refused(c))
		for m, calls, changed, _ in modules:
			self.module(m, calls)
			self.skipped += [(c['line'], CHANGED) for c in changed]
		return self

	def not_from_another(self, lines):
		m = re.match(r'(?:unknown import: |incompatible import type for )(.*?)::', lines[-1]) if lines else None
		if m and m[1] in self.registered - {'test'}:
			raise Skipped(OTHER_MODULE)

	def refused(self, c):
		if c.get('module_type') == 'text':
			raise Skipped('a module in text form, which says nothing about the compiler')
		wasm, kind, text = self.scratch / c['filename'], c['type'], c['text']
		if kind in ('assert_invalid', 'assert_malformed'):
			why, _ = self.compiler.records(wasm)
			# the limit of the compiler for locals is below that of WASM
			if why == 0 or (why >= LIMITS and text != 'too many locals'):
				raise Failed(f'{REASONS.get(why, "not refused")}, not {text}')
			return
		status, lines = self.compiler.run(wasm)
		if kind == 'assert_uninstantiable' or (kind == 'assert_unlinkable' and 'does not fit' in text):
			want = {'data segment does not fit': 'out of bounds memory access', 'elements segment does not fit': 'undefined element'}.get(text, text)
			if status != 134 or not is_trap(lines[-1], want):
				raise Failed(f'status {status}, {lines}, not {want}')
		elif kind == 'assert_unlinkable':
			self.not_from_another(lines)
			if status != 1 or not lines or not lines[-1].startswith(text):
				raise Failed(f'status {status}, {lines}, not {text}')
		else:
			raise Failed('an unknown command')

	# the module and its calls
	def module(self, m, calls):
		try:
			status, lines = self.compiler.run(self.scratch / m['filename'], b''.join(call_of(c['action']) for c in calls))
			if status == 1:
				self.not_from_another(lines)
			if not lines or lines[0] != 'ready':
				raise Failed(f'status {status}, {lines}')
		except (Skipped, Failed, subprocess.TimeoutExpired) as e:
			for c in (m, *calls):
				self.not_passed(c, e)
			return
		self.passed += 1
		for i, c in enumerate(calls):
			self.one(c, lambda i=i, c=c: check_answer(c, lines[i + 1] if i + 1 < len(lines) else f'no answer, the program ends with {status}'))
		if status != 0 or len(lines) != len(calls) + 1:
			self.failed.append((m['line'], f'module: status {status}, {len(lines) - 1} answers to {len(calls)} calls'))


def main():
	args = sys.argv[1:]
	lines = '--lines' in args
	parts, scratch, jobs, *dirs = (a for a in args if a != '--lines')
	compiler, scratch = Compiler(Path(parts)), Path(scratch)
	paths = [p for d in dirs for p in sorted(Path(d).glob('*.wast'))]
	if not paths:
		sys.exit('official: no files *.wast')
	with ThreadPoolExecutor(int(jobs)) as pool:
		files = list(pool.map(lambda x: File(x[1], scratch / str(x[0]), compiler).test(), enumerate(paths)))
	reasons = Counter()
	for f in files:
		name = f'{f.path.parent.name}/{f.path.name}'
		for line, why in sorted(f.failed):
			print(f'FAILED {name}:{line}: {why}')
		for why, n in Counter(why for _, why in f.skipped).items():
			reasons[why] += n
			at = ', lines ' + ' '.join(str(line) for line, w in sorted(f.skipped) if w == why) if lines else ''
			print(f'skipped {name}: {n} of {f.passed + len(f.failed) + len(f.skipped)}: {why}{at}')
	for why, n in reasons.most_common():
		print(f'skipped in all: {n}: {why}')
	passed, failed = sum(f.passed for f in files), sum(len(f.failed) for f in files)
	print(f'official: {len(files)} files: {passed} commands passed, {failed} failed, {sum(reasons.values())} skipped')
	sys.exit(failed != 0)


main()
