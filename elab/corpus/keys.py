"""
The key of a corpus task (elab/corpus/TASK.key): hashes of what its last passing run read, a line each. "inputs": its line of tasks.txt,
its libraries and .mm0 files with their imports, its controls and what they name; "pins": TASK.expect and TASK.sha256; "tools": the gate
and ya-elab. Run in the tree, whose tracked files are read as they are there.

keys.py YA-ELAB key TASK: prints the key TASK has now.
keys.py YA-ELAB stale [TASK...]: a line per task (default: all) that is unknown (no key, or a
headline that is not committed) or old (other inputs or pins than its key's),
then the counts, with the tasks that only ran with other tools. Exit status 1 if a task is unknown or old, 2 on an error."""

import hashlib
import json
import os
import posixpath
import subprocess
import sys
from pathlib import Path

CORPUS = 'elab/corpus'
TOOLS = [
	*(f'elab/{x}' for x in ('*.sh', '*.scm', '*.py', 'core/*.scm', 'mm0/*.scm', 'out/*.scm', 'hello/primitives.allow')),
	f'{CORPUS}/*.sh', f'{CORPUS}/*.py', 'tools/pins.lock',
]  # fmt: skip
# read by no run, or only by this file
NOT_TOOLS = {'elab/check.sh', 'elab/file-imports.scm', f'{CORPUS}/keys.py'}
JOBS = 4


def fail(why):
	print(f'keys.py: {why}', file=sys.stderr)
	sys.exit(2)


def digest(lines):
	return hashlib.sha256('\n'.join(lines).encode()).hexdigest()


def tracked(*patterns):
	out = subprocess.run(
		['git', 'ls-files', '-z', '--', *(f':(glob){p}' for p in patterns)],
		capture_output=True,
		check=True,
		text=True,
	)
	return [p for p in out.stdout.split('\0') if p]


def blobs(paths):
	"""the hash of each path's content in the tree, for those that are there"""
	there = [p for p in paths if os.path.exists(p)]
	out = subprocess.run(
		['git', 'hash-object', '--no-filters', '--stdin-paths'],
		input=''.join(f'{p}\n' for p in there),
		capture_output=True,
		check=True,
		text=True,
	)
	return dict(zip(there, out.stdout.split(), strict=True))


def read_imports(lisp, paths):
	"""the imports of each path as it writes them, by elab/file-imports.scm in JOBS processes"""
	parts = [p for p in (paths[i::JOBS] for i in range(JOBS)) if p]
	runs = [
		subprocess.Popen(
			[lisp, 'elab/file-imports.scm', *p],
			cwd=HERE,
			stdout=subprocess.PIPE,
			stderr=subprocess.PIPE,
			text=True,
		)
		for p in parts
	]
	out = {}
	for part, run in zip(parts, runs, strict=True):
		stdout, stderr = run.communicate()
		lines = stdout.splitlines()
		if run.returncode or len(lines) != len(part):
			fail(
				f'{os.path.relpath(part[len(lines)]) if len(lines) < len(part) else "file-imports.scm"}: {stderr.strip()}'
			)
		out.update(
			(p, line.split('\t') if line else []) for p, line in zip(part, lines, strict=True)
		)
	return out


class Tree:
	def __init__(self, lisp):
		self.lisp = lisp
		roots = Path('elab/roots').read_text().split()
		self.files = tracked(*(f'{r}/**' for r in roots), f'{CORPUS}/**')
		self.blob = blobs(self.files)
		self.files = set(self.files)
		self.tasks = {
			f[0]: f[1:]
			for f in map(str.split, Path(f'{CORPUS}/tasks.txt').read_text().splitlines())
			if f and f[0][0] != '#'
		}
		tools = blobs(p for p in tracked(*TOOLS) if p not in NOT_TOOLS)
		self.tools = digest(
			[os.path.realpath(lisp), *(f'{p} {b}' for p, b in sorted(tools.items()))]
		)
		self.imports = self.load_imports(
			[p for p in self.blob if p.endswith(('.scm', '.mm0'))]
		)

	def load_imports(self, paths):
		"""the imports of each path, kept in the result cache by the file's content"""
		base = os.environ.get('YA_ELAB_CACHE') or os.path.join(
			os.environ.get('XDG_CACHE_HOME') or Path.home() / '.cache', 'ya-elab'
		)
		reader = digest(
			[os.path.realpath(self.lisp), (HERE / 'elab/file-imports.scm').read_text()]
		)
		cache = Path(base, f'imports-{reader[:16]}.json')
		try:
			known = json.loads(cache.read_text())
		except (FileNotFoundError, json.JSONDecodeError):
			known = {}
		entry = {p: self.blob[p] + p[-4:] for p in paths}
		new = {entry[p]: p for p in paths if entry[p] not in known}
		if new:
			got = read_imports(self.lisp, [os.path.abspath(p) for p in new.values()])
			known.update((e, got[os.path.abspath(p)]) for e, p in new.items())
			cache.parent.mkdir(parents=True, exist_ok=True)
			part = cache.with_suffix(f'.{os.getpid()}')
			part.write_text(json.dumps(known))
			part.replace(cache)
		return {p: known[e] for p, e in entry.items()}

	def reached(self, roots):
		"""the tracked files that roots reach by imports; a library that is not tracked is ya-elab's own"""
		todo, seen = list(roots), set()
		while todo:
			p = todo.pop()
			if p in seen or p not in self.files:
				continue
			if p not in self.blob:
				fail(f'{p} is tracked but missing')
			seen.add(p)
			for i in self.imports.get(p, []):
				todo.append(
					posixpath.normpath(posixpath.join(posixpath.dirname(p), i))
					if p.endswith('.mm0')
					else i
				)
		return seen

	def named(self, task):
		"""the files that TASK.controls names, and the Python files beside its audit"""
		path = f'{CORPUS}/{task}.controls'
		if path not in self.blob:
			return []
		c = json.loads(Path(path).read_text())
		audit = c.get('audit', {})
		out = [path, *c.get('keeps', [])[:1]]
		for _, edits, unit, *_ in c.get('source', []) + audit.get('leaks', []):
			out += [f'{unit}.scm', f'{unit}.mm0', *(e[0] for e in edits)]
		for script in (audit[x] for x in ('script', 'joined') if x in audit):
			out += [
				p
				for p in self.files
				if p.endswith('.py') and posixpath.dirname(p) == posixpath.dirname(script)
			]
		return out

	def key(self, task):
		"""the key of a task whose headline is committed, else None"""
		if task not in self.tasks:
			fail(f'{task}: not in {CORPUS}/tasks.txt')
		_, stage, head, mm0 = self.tasks[task]
		if stage != 'none' or f'{head}.scm' not in self.files:
			return None
		if mm0 not in self.files:
			fail(f'{task}: {mm0} is not tracked')
		inputs = self.reached([f'{head}.scm', mm0, *self.named(task)])
		pins = [f'{CORPUS}/{task}.{x}' for x in ('expect', 'sha256')]
		return {
			'inputs': digest(
				[f'{head} {mm0}', *(f'{p} {self.blob[p]}' for p in sorted(inputs))]
			),
			'pins': digest(f'{p} {self.blob.get(p)}' for p in pins),
			'tools': self.tools,
		}


def committed(task):
	"""the key of TASK.key, or None"""
	try:
		lines = [x.split() for x in Path(f'{CORPUS}/{task}.key').read_text().splitlines()]
	except FileNotFoundError:
		return None
	return (
		dict(lines)
		if [x[0] for x in lines if len(x) == 2] == ['inputs', 'pins', 'tools']
		and len(lines) == 3
		else None
	)


def main(lisp, cmd, *names):
	tree = Tree(lisp)
	if cmd == 'key':
		[task] = names
		for k, v in (
			tree.key(task) or fail(f'{task}: its headline is not committed')
		).items():
			print(k, v)
		return 0
	if cmd != 'stale':
		fail(f'unknown command {cmd}')
	out, unknown, old, others = [], 0, 0, 0
	for t in names or tree.tasks:
		now, then = tree.key(t), committed(t)
		if now is None or then is None:
			unknown += 1
			out.append(f'unknown: {t}')
		elif why := [k for k in ('inputs', 'pins') if now[k] != then[k]]:
			old += 1
			out.append(f'old: {t}: {", ".join(why)}')
		else:
			others += now['tools'] != then['tools']
	n = len(names or tree.tasks)
	out.append(
		f'{n} tasks: {n - old - unknown} as they ran, {old} old, {unknown} unknown'
		+ (f'; {others} of those with other tools' if others else '')
	)
	print('\n'.join(out))
	return int(old + unknown > 0)


HERE = Path(__file__).resolve().parents[2]
if __name__ == '__main__':
	sys.exit(main(*sys.argv[1:]))
