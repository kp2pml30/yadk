"""
A committed task's mutation controls (ya-elab/corpus/TASK.controls, JSON), run by ya-elab/corpus/check.sh.

"spec": [NAME, BEFORE, AFTER]: the joined .mm0 with BEFORE (once) replaced by AFTER; BEFORE "" appends
AFTER, BEFORE null replaces the whole text. mm0-c must reject it against the task's MMB.
"source": [NAME, [[FILE, BEFORE, AFTER]...], UNIT, CULPRIT]: FILE a committed .scm or a .mm0 under work/
(paths from work/), BEFORE once replaced by AFTER; ya-elab, proving UNIT's library against work/UNIT.mm0,
must reject theorem CULPRIT.
"audit": {"script": SCRIPT, "accept": ACCEPT, "leaks": [[NAME, [[FILE, BEFORE, AFTER]...], UNIT, REJECT]...]}:
SCRIPT (a Python file under work/, run on an MMB) accepts the task's MMB, exit 0 and the text ACCEPT on its
stdout; for each leak, ya-elab proves UNIT's library
with the edits, and SCRIPT exits 1 on that MMB, its stderr holding the text REJECT (e.g. culprit and cause).

spec CONTROLS JOINED OUT: writes OUT/NAME.mm0, prints NAME and the file per line.
source CONTROLS: prints NAME UNIT CULPRIT per line.
audit CONTROLS: prints SCRIPT, ACCEPT, then NAME UNIT REJECT per leak; nothing with no audit.
edit CONTROLS NAME TREE: the source control or leak NAME's edits in TREE, its libraries at their paths under
work/ and its .mm0 files under TREE/work/. Exit status 1 on a BEFORE not found exactly once."""

import json
import sys
from pathlib import Path


def replace(text, before, after, what):
	if before is None:
		return after
	if before == '':
		return text + after
	if text.count(before) != 1 or before == after:
		sys.exit(f'controls.py: {what}: {before!r} is not in it exactly once')
	return text.replace(before, after)


def main(cmd, controls, *rest):
	c = json.loads(Path(controls).read_text())
	if cmd == 'spec':
		joined, out = Path(rest[0]).read_text(), Path(rest[1])
		for name, before, after in c.get('spec', []):
			(out / f'{name}.mm0').write_text(replace(joined, before, after, name))
			print(name, out / f'{name}.mm0')
	elif cmd == 'source':
		for name, _, unit, culprit in c.get('source', []):
			print(name, unit, culprit)
	elif cmd == 'audit':
		if 'audit' in c:
			a = c['audit']
			if '\n' in a['accept']:
				sys.exit('controls.py: audit: ACCEPT spans lines')
			print(a['script'])
			print(a['accept'])
			for name, _, unit, reject in a['leaks']:
				if '\n' in reject:
					sys.exit(f'controls.py: leak {name}: REJECT spans lines')
				print(name, unit, reject)
	elif cmd == 'edit':
		name, tree = rest[0], Path(rest[1])
		[edits] = [e for n, e, _, _ in c.get('source', []) + c.get('audit', {}).get('leaks', []) if n == name]
		for file, before, after in edits:
			f = tree / file if file.endswith('.scm') else tree / 'work' / file
			f.write_text(replace(f.read_text(), before, after, f'{name}: {file}'))
	else:
		sys.exit(f'controls.py: unknown command {cmd}')


if __name__ == '__main__':
	main(*sys.argv[1:])
