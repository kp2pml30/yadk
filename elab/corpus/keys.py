"""
The key of a corpus task (elab/corpus/TASK.key): hashes of what its last passing run read, a line each. "inputs": its line of tasks.txt,
its libraries and .mm0 files with their imports, its controls and what they name; "pins": TASK.expect and TASK.sha256; "tools": the gate
and ya-elab. Run in the tree: of the roots what git tracks, as the gate copies it, with the content it has there.

keys.py YA-ELAB key TASK: prints the key TASK has now.
keys.py YA-ELAB stale [--tools] [TASK...]: a line per task (default: all) that is unknown (no key, or a headline that is not committed)
or old (other inputs or pins than its key's), then the counts. Exit status 1 if there is such a task, with --tools also for one that ran
with other tools, 2 on an error."""

import hashlib
import json
import os
import posixpath
import re
import subprocess
import sys
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import controls

CORPUS = 'elab/corpus'
IMPORTS = HERE.parent / 'file-imports.scm'
TOOLS = [
	'elab/*.sh',
	'elab/*.scm',
	'elab/*.py',
	'elab/roots',
	'elab/core/*.scm',
	'elab/mm0/*.scm',
	'elab/out/*.scm',
	'elab/hello/primitives.allow',
	'tools/pins.*',
	f'{CORPUS}/*.sh',
	f'{CORPUS}/*.py',
]
# read by no run, or only by this file
NOT_TOOLS = {'elab/check.sh', 'elab/file-imports.scm', f'{CORPUS}/keys.py'}
KEY = re.compile(r'inputs (\w+)\npins (\w+)\ntools (\w+)\n')


def fail(why):
	print(f'keys.py: {why}', file=sys.stderr)
	sys.exit(2)


def digest(lines):
	return hashlib.sha256('\n'.join(lines).encode()).hexdigest()


def output(*command, **options):
	return subprocess.run(
		command, stdout=subprocess.PIPE, check=True, text=True, **options
	).stdout


def tracked(*patterns):
	files = output('git', 'ls-files', '-z', '--', *(f':(glob){p}' for p in patterns))
	return set(files.split('\0')) - {''}


def blobs(paths):
	"""the hash of each path's content in the tree, for those that are there"""
	there = [p for p in sorted(paths) if os.path.exists(p)]
	hashes = output(
		'git',
		'hash-object',
		'--no-filters',
		'--stdin-paths',
		input=''.join(f'{p}\n' for p in there),
	)
	return dict(zip(there, hashes.split(), strict=True))


def load_imports(lisp, blob):
	"""the imports of each .scm and .mm0 file of blob as it writes them, kept in the result cache by its content"""
	base = os.environ.get('YA_ELAB_CACHE') or os.path.join(
		os.environ.get('XDG_CACHE_HOME') or Path.home() / '.cache', 'ya-elab'
	)
	cache = Path(base, f'imports-{digest([lisp, IMPORTS.read_text()])[:16]}.json')
	try:
		known = json.loads(cache.read_text())
	except (OSError, ValueError):
		known = None
	if not isinstance(known, dict):
		known = {}
	entry = {p: b + p[-4:] for p, b in blob.items() if p.endswith(('.scm', '.mm0'))}
	if new := {e: p for p, e in entry.items() if e not in known}:
		run = subprocess.run(
			[lisp, IMPORTS, *new.values()], check=False, capture_output=True, text=True
		)
		lines = run.stdout.splitlines()
		if run.returncode or len(lines) != len(new):
			fail(f'{[*new.values(), IMPORTS][len(lines)]}: {run.stderr.strip()}')
		known.update(
			(e, line.split('\t') if line else []) for e, line in zip(new, lines, strict=True)
		)
		cache.parent.mkdir(parents=True, exist_ok=True)
		part = cache.with_suffix(f'.{os.getpid()}')
		part.write_text(json.dumps(known))
		part.replace(cache)
	return {p: known[e] for p, e in entry.items()}


class Tree:
	def __init__(self, lisp):
		lisp = os.path.realpath(lisp)
		lines = map(str.split, Path(f'{CORPUS}/tasks.txt').read_text().splitlines())
		self.tasks = {f[0]: f[1:] for f in lines if f and f[0][0] != '#'}
		# the gate reads these whether git tracks them or not
		own = {
			f'{CORPUS}/{t}.{x}' for t in self.tasks for x in ('controls', 'expect', 'sha256')
		}
		roots = Path('elab/roots').read_text().split()
		self.files = tracked(*(f'{r}/**' for r in roots), f'{CORPUS}/*/**') | {
			p for p in own if os.path.exists(p)
		}
		self.blob = blobs(self.files)
		tools = blobs(tracked(*TOOLS) - NOT_TOOLS)
		self.tools = digest([lisp, *(f'{p} {b}' for p, b in tools.items())])
		self.imports = load_imports(lisp, self.blob)

	def reached(self, roots):
		"""the files of the tree that roots reach by imports; a library that is not among them is ya-elab's own"""
		todo, seen = list(roots), set()
		while todo:
			p = todo.pop()
			if p in seen or p not in self.files:
				continue
			if p not in self.blob:
				fail(f'{p} is tracked but missing')
			seen.add(p)
			here = posixpath.dirname(p) if p.endswith('.mm0') else ''
			todo += (
				posixpath.normpath(posixpath.join(here, i)) for i in self.imports.get(p, [])
			)
		return seen

	def named(self, task):
		"""TASK.controls and the files it names, with the Python files beside its scripts, which may load them"""
		path = f'{CORPUS}/{task}.controls'
		if path not in self.blob:
			return []
		files = controls.files(json.loads(Path(path).read_text()))
		beside = {posixpath.dirname(f) for f in files if f.endswith('.py')}
		return [
			path,
			*files,
			*(p for p in self.files if p.endswith('.py') and posixpath.dirname(p) in beside),
		]

	def key(self, task):
		"""the hashes (INPUTS, PINS, TOOLS) of a task whose headline is committed, else None"""
		if task not in self.tasks:
			fail(f'{task}: not in {CORPUS}/tasks.txt')
		_, stage, head, mm0 = self.tasks[task]
		if stage != 'none' or f'{head}.scm' not in self.files:
			return None
		if mm0 not in self.files:
			fail(f'{task}: {mm0} is not tracked')
		inputs = self.reached([f'{head}.scm', mm0, *self.named(task)])
		pins = (f'{CORPUS}/{task}.{x}' for x in ('expect', 'sha256'))
		return (
			digest([f'{head} {mm0}', *(f'{p} {self.blob[p]}' for p in sorted(inputs))]),
			digest(f'{p} {self.blob.get(p)}' for p in pins),
			self.tools,
		)


def stale(tree, tasks, strict):
	ran = old = other = unknown = 0
	for t in tasks:
		path = Path(f'{CORPUS}/{t}.key')
		now, then = tree.key(t), KEY.fullmatch(path.read_text() if path.exists() else '')
		if not now or not then:
			unknown += 1
			print(f'unknown: {t}')
		elif now[:2] != then.groups()[:2]:
			old += 1
			print(
				f'old: {t}: '
				+ ', '.join(
					w for w, a, b in zip(('inputs', 'pins'), now, then.groups()) if a != b
				)
			)
		elif now != then.groups():
			other += 1
		else:
			ran += 1
	print(f'{len(tasks)} tasks: {ran} as they ran, {old} old, {unknown} unknown')
	if other:
		print(f'{other} ran with other tools')
	return int(old + unknown + strict * other > 0)


def main(lisp, cmd, *names):
	tree = Tree(lisp)
	if cmd == 'stale':
		return stale(
			tree, [t for t in names if t != '--tools'] or tree.tasks, '--tools' in names
		)
	if cmd != 'key' or len(names) != 1:
		fail(f'unknown command {cmd} {names}')
	print(
		'inputs {}\npins {}\ntools {}'.format(
			*(tree.key(names[0]) or fail(f'{names[0]}: its headline is not committed'))
		)
	)
	return 0


if __name__ == '__main__':
	try:
		sys.exit(main(*sys.argv[1:]))
	except Exception:  # noqa: BLE001
		traceback.print_exc()
		sys.exit(2)
