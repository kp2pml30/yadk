"""Private library copies for cache.sh prepare; remove with #13."""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def stage(proof, model, tmp, runtime, cache=''):
	work = next(
		(p for p in proof.parents if p.name == 'work' and (p.parent / 'ya-elab').is_dir()),
		None,
	)
	unit = work is not None and re.search(
		rb'^\(define-library ', proof.read_bytes(), re.MULTILINE
	)
	source = work if unit else proof.parent
	project = next(
		(p for p in (source, *source.parents) if (p / '.git').exists()), source
	)
	tracked = None
	if (
		(project / '.git').exists()
		and (project / 'ya-elab').is_dir()
		and (project / 'work').is_dir()
	):
		files = subprocess.check_output(
			['git', '-C', project, 'ls-files', '-z', '--', '*.scm']
		)
		tracked = set(os.fsdecode(files).split('\0'))

	def require_tracked(path):
		if tracked is not None and str(path.relative_to(project)) not in tracked:
			raise ValueError(f'{path}: not tracked; add the proof library to the Git index')

	require_tracked(proof)
	root = tmp / 'tree' / source.relative_to('/')
	root.mkdir(parents=True)
	roots = [source]
	if source.name == 'ya-elab' and (source.parent / 'work').is_dir():
		roots.append(source.parent / 'work')
	if unit or len(roots) == 2:
		for reserved in ('core', 'mm0', 'out'):
			if any((roots[-1] / reserved).rglob('*.scm')):
				raise ValueError(f'library namespace collision: work/{reserved} is reserved')
	dirs = set()

	entry = root / ('[ya-prove].scm' if unit else proof.name)
	if unit:
		names = proof.relative_to(work).with_suffix('').parts
		if not all(re.fullmatch(r'[\w.+-]+', n) for n in names):
			raise ValueError(f'not a library name: {proof}')
		rel = os.path.relpath(model, source)
		if any(c in rel for c in ('"', '\\', '\n')):
			raise ValueError(f'not a proof-file path: {model}')
		text = f'(import (core file) (prefix (only ({" ".join(names)}) F) top:))\n(define P (proof-file "{rel}"))\n(import-unit P top:F)\n(define main (proof-main P))\n'
		entry.write_text(text)
	else:
		shutil.copyfile(proof, entry)
	paths = subprocess.check_output(
		['ya-elab', runtime / 'library-paths.scm', cache, entry, '--', *roots], text=True
	)
	for line in paths.splitlines():
		rel = Path(line)
		candidates = [base / rel for base in roots if (base / rel).is_file()]
		if len(roots) == 2 and all((base / rel.parts[0]).exists() for base in roots):
			raise ValueError(f'library namespace collision: {rel.parts[0]} in {roots}')
		if candidates:
			require_tracked(candidates[0])
			target = root / rel
			target.parent.mkdir(parents=True, exist_ok=True)
			shutil.copyfile(candidates[0], target)
			dirs.add(rel.parts[0])
	if (
		len(roots) == 2 and not (source / 'work').exists() and not (root / 'work').exists()
	):
		(root / 'work').symlink_to(roots[-1])
	(root / 'core').symlink_to(runtime / 'core')
	for name in ('mm0', 'out'):
		for lib in (runtime / name).rglob('*.scm'):
			dest = root / lib.relative_to(runtime)
			dest.parent.mkdir(parents=True, exist_ok=True)
			dest.symlink_to(lib)

	# Unchanged data and non-cacheable imports stay at their original relative paths
	def overlay(original, staged, data_only=False):
		for child in original.iterdir():
			dest = staged / child.name
			data = data_only or (staged == root and child.name in ('mm0', 'out'))
			if dest.is_symlink() or (data and child.suffix == '.scm'):
				continue
			if data and child.is_dir():
				if not child.is_symlink() or not data_only:
					dest.mkdir(exist_ok=True)
					overlay(child, dest, True)
			elif not dest.exists():
				dest.symlink_to(child)
			elif dest.is_dir() and child.is_dir():
				overlay(child, dest)

	base = Path(os.path.commonpath((project, model.parent)))
	if base == Path('/'):
		base = project
		branch = Path('/', model.parts[1])
		if not source.is_relative_to(branch):
			(tmp / 'tree' / branch.name).symlink_to(branch)
	overlay(base, tmp / 'tree' / base.relative_to('/'))
	print(entry)
	for d in sorted(dirs):
		print(d)


if __name__ == '__main__':
	stage(*(Path(arg) for arg in sys.argv[1:5]), sys.argv[5])
