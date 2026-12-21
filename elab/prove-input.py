import os
import re
import subprocess
import sys
from pathlib import Path

# As roots.sh has it
ROOTS = (Path(__file__).resolve().parent / 'roots').read_text().split()


def resolve(proof, model, tmp, runtime, cache=''):
	tree = next(
		(
			p
			for p in proof.parents
			if (p / 'elab').is_dir() and any(proof.is_relative_to(p / r) for r in ROOTS)
		),
		None,
	)
	unit = tree is not None and re.search(
		rb'^\(define-library ', proof.read_bytes(), re.MULTILINE
	)
	if unit:
		base = tree
	else:
		base = proof.parent
		tree = base.parent if base.name == 'elab' else None
	roots = [base]
	if tree and tree != base and any((tree / r).is_dir() for r in ROOTS):
		roots.append(tree)
	for directory in ('core', 'out', 'mm0'):
		for lib in (base / directory).rglob('*.scm'):
			if not (runtime / lib.relative_to(base)).is_file():
				raise ValueError(f'{lib}: not a runtime library')
	entry = proof
	if unit:
		names = proof.relative_to(base).with_suffix('').parts
		if not all(re.fullmatch(r'[\w.+-]+', n) for n in names):
			raise ValueError(f'not a library name: {proof}')
		rel = os.path.relpath(model, base)
		if any(c in rel for c in ('"', '\\', '\n')):
			raise ValueError(f'not a proof-file path: {model}')
		entry = tmp / 'main.scm'
		entry.write_text(
			f'(import (core file) (core main) (prefix (only ({" ".join(names)}) F) top:))\n(define P (proof-file "{rel}"))\n(import-unit P top:F)\n(define main (proof-main P))\n'
		)
	project = next((p for p in (base, *base.parents) if (p / '.git').exists()), None)
	files = [proof]
	if len(roots) > 1 or project:
		paths = subprocess.check_output(
			['ya-elab', runtime / 'library-paths.scm', cache, entry, '--', *roots], text=True
		)
		for line in paths.splitlines():
			rel = Path(line)
			if sum((p / rel.parts[0]).exists() for p in roots) > 1:
				raise ValueError(f'library namespace collision: {rel.parts[0]} in {roots}')
			files.extend(p / rel for p in roots if (p / rel).is_file())
	if (
		project
		and (project / 'elab').is_dir()
		and any((project / r).is_dir() for r in ROOTS)
	):
		tracked = set(
			os.fsdecode(
				subprocess.check_output(['git', '-C', project, 'ls-files', '-z', '--', '*.scm'])
			).split('\0')
		)
		for path in files:
			if str(path.relative_to(project)) not in tracked:
				raise ValueError(f'{path}: not tracked; add the proof library to the Git index')
	return entry, base, roots


if __name__ == '__main__':
	entry, base, roots = resolve(*(Path(arg) for arg in sys.argv[1:5]), sys.argv[5])
	for path in (entry, base, *roots):
		sys.stdout.buffer.write(os.fsencode(path) + b'\0')
