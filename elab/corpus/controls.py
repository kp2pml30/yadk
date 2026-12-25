"""
A committed task's mutation controls (elab/corpus/TASK.controls, JSON), run by elab/corpus/check.sh.

"spec": [NAME, BEFORE, AFTER]: the joined .mm0 with BEFORE (once) replaced by AFTER; BEFORE "" appends
AFTER, BEFORE null replaces the whole text. It must be a well-formed .mm0, and mm0-c must reject it against the task's MMB.
"source": [NAME, [[FILE, BEFORE, AFTER]...], UNIT, CULPRIT, REASON?]: FILE a committed .scm or a .mm0 by its path
in the tree, BEFORE once replaced by AFTER; ya-elab, proving UNIT's library against UNIT.mm0,
must reject theorem CULPRIT in its proof, an error line of it holding the text REASON if given; CULPRIT "-": the
library fails before its proofs, a generator refusing, its output holding REASON; REASON "statement" (a program
edited, its .mm0 not): reject the declaration CULPRIT as differing from the .mm0.
"audit": {"script": SCRIPT, "accept": ACCEPT, "leaks": [[NAME, [[FILE, BEFORE, AFTER]...], UNIT, REJECT]...]}:
SCRIPT (a Python file named so too, run on an MMB) accepts the task's MMB, exit 0 and the text ACCEPT on its
stdout; for each leak, ya-elab proves UNIT's library
with the edits, and SCRIPT exits 1 on that MMB, its stderr holding the text REJECT (e.g. culprit and cause).
"audit" may also name a "joined" Python script: called with JOINED, it must exit 0.
"keeps": [BASE, [GROWN...]]: every theorem and def of BASE (a .mm0 by its path from the repository's root, joined) is in the joined
.mm0 with the same text, but a GROWN def, which is BASE's with disjuncts appended (` \\/ ...` before ` $;`).
"runs": [DEF, STATUS]: the octets of def DEF in the joined .mm0 (elab/hello-extract.scm --def), run as a
file with no input, exit STATUS with no output.
Any other key is an error.

spec CONTROLS JOINED OUT: writes OUT/NAME.mm0, prints NAME and the file per line.
source CONTROLS: prints NAME UNIT CULPRIT REASON per line, REASON maybe empty.
audit CONTROLS: prints SCRIPT, ACCEPT, then NAME UNIT REJECT per leak; nothing with no audit.
edit CONTROLS NAME TREE: the source control or leak NAME's edits in TREE, its libraries at the paths that are
their names and its .mm0 files under the roots. Exit status 1 on a BEFORE not found exactly once.
keeps-base CONTROLS: prints BASE, if any.
runs CONTROLS: prints DEF STATUS per line.
keeps CONTROLS JOINED BASE-JOINED: prints how many declarations are kept; exit status 1 on one that is not."""

import json
import re
import subprocess
import sys
from pathlib import Path

DECL = re.compile(r'^(?:pub )?(theorem|def) (\w+)\b[^;]*;', re.MULTILINE)


def replace(text, before, after, what):
	if before is None:
		return after
	if before == '':
		return text + after
	if text.count(before) != 1 or before == after:
		sys.exit(f'controls.py: {what}: {before!r} is not in it exactly once')
	return text.replace(before, after)


def files(c):
	"""the files that the controls c name, for keys.py: edited, proved, run as an audit or kept"""
	audit = c.get('audit', {})
	out = c.get('keeps', [])[:1] + [audit[x] for x in ('script', 'joined') if x in audit]
	for _, edits, unit, *_ in c.get('source', []) + audit.get('leaks', []):
		out += [f'{unit}.scm', f'{unit}.mm0', *(file for file, _, _ in edits)]
	return out


def main(cmd, controls, *rest):
	c = json.loads(Path(controls).read_text())
	unknown = sorted(set(c) - {'spec', 'source', 'audit', 'keeps', 'runs'})
	if unknown:
		sys.exit(f'controls.py: {controls}: unknown kinds {unknown}')
	if cmd == 'spec':
		joined, out = Path(rest[0]).read_text(), Path(rest[1])
		for name, before, after in c.get('spec', []):
			(out / f'{name}.mm0').write_text(replace(joined, before, after, name))
			print(name, out / f'{name}.mm0')
	elif cmd == 'source':
		for name, _, unit, culprit, *why in c.get('source', []):
			if len(why) > 1 or (why and '\n' in why[0]) or (culprit == '-' and not why):
				sys.exit(
					f'controls.py: source {name}: REASON must be 1 line, and given for CULPRIT "-"'
				)
			if culprit == '-' and why == ['statement']:
				sys.exit(f'controls.py: source {name}: REASON "statement" needs a CULPRIT')
			print(name, unit, culprit, *why)
	elif cmd == 'audit-joined':
		tree, joined = rest
		if script := c.get('audit', {}).get('joined'):
			subprocess.run(
				[sys.executable, '-IB', Path(tree) / script, joined],
				check=True,
			)
	elif cmd == 'audit':
		if 'script' in c.get('audit', {}):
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
		[edits] = [
			e
			for n, e, *_ in c.get('source', []) + c.get('audit', {}).get('leaks', [])
			if n == name
		]
		for file, before, after in edits:
			f = tree / file
			f.write_text(replace(f.read_text(), before, after, f'{name}: {file}'))
	elif cmd == 'runs':
		for name, status in c.get('runs', []):
			print(name, status)
	elif cmd == 'keeps-base':
		if 'keeps' in c:
			print(c['keeps'][0])
	elif cmd == 'keeps':
		_, grown = c['keeps']
		new = {m[2]: m[0] for m in DECL.finditer(Path(rest[0]).read_text())}
		old = [(m[1], m[2], m[0]) for m in DECL.finditer(Path(rest[1]).read_text())]
		if not old or not set(grown) <= {n for _, n, _ in old}:
			sys.exit('controls.py: keeps: no declarations, or a grown def not in the base')
		for kind, name, text in old:
			ok = (
				new.get(name, '').startswith(text[: -len(' $;')] + ' \\/')
				if name in grown
				else new.get(name) == text
			)
			if not ok:
				sys.exit(f'controls.py: keeps: {kind} {name} changed or missing')
		print(f'{len(old)} declarations of the base kept, {len(grown)} defs grown')
	else:
		sys.exit(f'controls.py: unknown command {cmd}')


if __name__ == '__main__':
	main(*sys.argv[1:])
