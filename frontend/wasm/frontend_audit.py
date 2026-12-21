import re
import runpy
import sys
from pathlib import Path


def audit(joined):
	spec = Path(joined).read_text()
	if re.search(r'\bfe_noMem\b', spec):
		sys.exit('obsolete fe_noMem premise')
	forms = runpy.run_path(str(Path(__file__).with_name('asm.py')))['render']()
	for name, body in forms.items():
		matches = re.findall(rf'^def {name}\b[^;]*?=\s*\$([^$]*)\$;', spec, re.MULTILINE)
		if len(matches) != 1 or ' '.join(matches[0].split()) != body[1:-1]:
			sys.exit(f'SSA template differs: {name}')
	print(f'SSA audit: {len(forms)} template bodies match')
	return spec


if __name__ == '__main__':
	audit(sys.argv[1])
