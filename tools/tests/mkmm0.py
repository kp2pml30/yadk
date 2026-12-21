"""Extract the public interface (imports as .mm0, defs, pub theorem statements) of an .mm1 file."""

import re
import sys
from pathlib import Path

src = Path(sys.argv[1]).read_text()
gap = r'(?: *(?:--[^\n]*)?\n)*'
import_after = re.compile(gap + r' *import\b')
# Skip strings and formulas: --| can be literal text there.
for m in re.finditer(r'"(?:\\.|[^"\\])*"|\$[^$]*\$|--[^\n]*', src):
	if m[0].startswith('--|') and import_after.match(src, m.end()):
		line = src.count('\n', 0, m.start()) + 1
		sys.exit(f'{sys.argv[1]}:{line}: mm0-rs ignores this import; use -- instead of --|')
out = []
for m in re.finditer(
	rf'(?ms)^(import "[^"]*\.mm1";|(?: *--\|[^\n]*\n)+(?={gap}(?:def |pub theorem ))|def .*?\$;|pub theorem .*?\$ =|delimiter[^\n]*)',
	src,
):
	t = m.group(0)
	if t.startswith('import'):
		t = t.replace('.mm1"', '.mm0"')
	elif t.startswith('pub theorem'):
		t = t[4:-2].rstrip() + ';'
	out.append(t.rstrip('\n'))
Path(sys.argv[2]).write_text('\n'.join(out) + '\n')
