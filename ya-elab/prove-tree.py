"""Private library copies for cache.sh prepare; remove with #13."""

import os
import re
import shutil
import sys
from pathlib import Path


def stage(proof, model, tmp, runtime):
	work = next(
		(p for p in proof.parents if p.name == 'work' and (p.parent / 'ya-elab').is_dir()),
		None,
	)
	unit = work is not None and re.search(
		rb'^\(define-library ', proof.read_bytes(), re.MULTILINE
	)
	source = work if unit else proof.parent
	root = tmp / 'tree' / source.relative_to('/')
	root.mkdir(parents=True)
	roots = [source]
	if source.name == 'ya-elab' and (source.parent / 'work').is_dir():
		roots.append(source.parent / 'work')
	dirs = set()
	seen = set()

	def copy_imports(text):
		for name in re.findall(rb'\(only \(([^()]+)\)', text):
			parts = name.decode().split()
			if not parts or not all(
				re.fullmatch(r'[\w.+-]+', p) and p not in ('.', '..') for p in parts
			):
				continue
			rel = Path(*parts[:-1], parts[-1] + '.scm')
			if rel in seen or parts[0] in ('core', 'mm0', 'out'):
				continue
			seen.add(rel)
			for base in roots:
				if (base / rel).is_file():
					target = root / rel
					target.parent.mkdir(parents=True, exist_ok=True)
					shutil.copyfile(base / rel, target)
					if len(parts) > 1:
						dirs.add(parts[0])
					copy_imports(target.read_bytes())
					break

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
	copy_imports(entry.read_bytes())
	if (
		len(roots) == 2 and not (source / 'work').exists() and not (root / 'work').exists()
	):
		(root / 'work').symlink_to(roots[-1])
	for name in ('core', 'mm0', 'out'):
		for lib in (runtime / name).rglob('*.scm'):
			dest = root / lib.relative_to(runtime)
			dest.parent.mkdir(parents=True, exist_ok=True)
			dest.symlink_to(lib)

	# Unchanged data and non-cacheable imports stay at their original relative paths
	def overlay(original, staged):
		for child in original.iterdir():
			dest = staged / child.name
			if dest.is_symlink():
				continue
			if not dest.exists():
				dest.symlink_to(child)
			elif dest.is_dir() and child.is_dir():
				overlay(child, dest)

	project = next(
		(p for p in (source, *source.parents) if (p / '.git').exists()), source
	)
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
	stage(*(Path(arg) for arg in sys.argv[1:]))
