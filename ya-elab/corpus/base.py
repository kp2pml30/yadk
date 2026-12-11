"""
Whether a directory of a staged tree is a copy of a directory of work/ with committed libraries (the
base R0.2b, R0.2c, or a task's): it has .mm1 files, they are byte-identical to the base's at the same
paths, and so are the files they import, followed through imports that leave the directory, so the
committed libraries stand for them. With --reach, prints the other directories next to DIR that
those imports reach, one per line: they must be committed copies too, else DIR's committed libraries
would import other units than the staged tree's
Usage: python3 -I -B ya-elab/corpus/base.py [--reach] DIR BASE, exit 0 when it is, 1 when not
"""

import re
import sys
from pathlib import Path

IMPORT = re.compile(r'(?m)^import "([^"]+)";')


def same(directory: Path, base: Path, reached: set) -> bool:
	todo = [
		(f, base / f.relative_to(directory)) for f in sorted(directory.rglob('*.mm1'))
	]
	# a directory with no .mm1 is a copy of nothing
	if not todo:
		return False
	seen = set()
	while todo:
		a, b = todo.pop()
		if (a, b) in seen:
			continue
		seen.add((a, b))
		# an import missing from both is the same (unused experiments import files that are gone)
		if a.is_file() != b.is_file() or a.is_file() and a.read_bytes() != b.read_bytes():
			return False
		if not a.is_file():
			continue
		if not a.is_relative_to(directory) and a.is_relative_to(directory.parent):
			reached.add(a.relative_to(directory.parent).parts[0])
		todo.extend(
			((a.parent / i).resolve(), (b.parent / i).resolve())
			for i in IMPORT.findall(a.read_text())
		)
	return True


if __name__ == '__main__':
	args = sys.argv[1:]
	reach = args[:1] == ['--reach']
	reached = set()
	ok = same(Path(args[reach]).resolve(), Path(args[reach + 1]).resolve(), reached)
	if ok and reach:
		print(*sorted(reached), sep='\n')
	sys.exit(0 if ok else 1)
