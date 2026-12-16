import os
import re
import subprocess
import sys
from pathlib import Path


def resolve(proof, model, tmp, runtime, cache=''):
	work = next(
		(p for p in proof.parents if p.name == 'work' and (p.parent / 'ya-elab').is_dir()),
		None,
	)
	unit = work is not None and re.search(
		rb'^\(define-library ', proof.read_bytes(), re.MULTILINE
	)
	base = work if unit else proof.parent
	roots = [base]
	if base.name == 'ya-elab' and (base.parent / 'work').is_dir():
		roots.append(base.parent / 'work')
	if unit or len(roots) == 2:
		for reserved in ('core', 'mm0', 'out'):
			if any((roots[-1] / reserved).rglob('*.scm')):
				raise ValueError(f'library namespace collision: work/{reserved} is reserved')
	for directory in ('core', 'out', 'mm0'):
		for lib in (base / directory).rglob('*.scm'):
			if not (runtime / lib.relative_to(base)).is_file():
				raise ValueError(f'{lib}: not a runtime library')
	entry = proof
	if unit:
		names = proof.relative_to(work).with_suffix('').parts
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
	if len(roots) == 2 or project:
		paths = subprocess.check_output(
			['ya-elab', runtime / 'library-paths.scm', cache, entry, '--', *roots], text=True
		)
		for line in paths.splitlines():
			rel = Path(line)
			if len(roots) == 2 and all((p / rel.parts[0]).exists() for p in roots):
				raise ValueError(f'library namespace collision: {rel.parts[0]} in {roots}')
			files.extend(p / rel for p in roots if (p / rel).is_file())
	if project and (project / 'ya-elab').is_dir() and (project / 'work').is_dir():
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
