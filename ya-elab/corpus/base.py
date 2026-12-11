"""
Whether a directory of a staged tree is a copy of a directory of work/ with committed libraries (the
base R0.2b, R0.2c, or a task's): it has .mm1 files, they are byte-identical to the base's at the same
paths, and so are the files they import, followed through imports that leave the directory, so the
committed libraries stand for them.
Usage: python3 -I -B ya-elab/corpus/base.py DIR BASE, exit 0 when it is, 1 when not
"""

import re
import sys
from pathlib import Path

IMPORT = re.compile(r'(?m)^import "([^"]+)";')


def same(directory: Path, base: Path) -> bool:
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
		todo.extend(
			((a.parent / i).resolve(), (b.parent / i).resolve())
			for i in IMPORT.findall(a.read_text())
		)
	return True


if __name__ == '__main__':
	sys.exit(0 if same(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()) else 1)
