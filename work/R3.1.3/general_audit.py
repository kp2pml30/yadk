import re
import runpy
import sys
from pathlib import Path

spec = runpy.run_path(str(Path(__file__).with_name('frontend_audit.py')))['audit'](sys.argv[1])
for name in ('fe_simGen', 'fe_simGen2', 'fe_termGen'):
	matches = re.findall(rf'^theorem {name}\b[^;]*;', spec, re.MULTILINE)
	if len(matches) != 1 or not all(h in matches[0] for h in ('fe_mentry M Args', 'ws_valid M ->')):
		sys.exit(f'{name}: missing memory entry or validity')
