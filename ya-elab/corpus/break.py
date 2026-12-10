"""
Negative controls of the corpus gates (ya-elab/corpus/check.sh).

proof IN.scm OUT.scm: the last theorem form of a transpiled file proved by 'PREV, PREV the theorem
before it; prints the last theorem's name. statement IN.mm0 OUT.mm0: the last theorem of a .mm0
stated as the one before it. Exit status 1 when there are not 2 theorems, their statements are the
same, or the last is proved by the one before it already."""

import re
import sys
from pathlib import Path


def elements(text, start):
	"""the spans of the elements of the list starting at start, and its end"""
	spans, depth, i, at = [], 0, start, None
	while True:
		c = text[i]
		if c == '"' or text.startswith('#"', i):
			j = i + 2 if c == '#' else i + 1
			while text[j] != '"':
				j += 2 if text[j] == '\\' and c == '"' else 1
			if depth == 1 and at is None:
				at = i
			i = j + 1
		elif c == '(':
			if depth == 1 and at is None:
				at = i
			depth += 1
			i += 1
		elif c == ')':
			if depth == 1 and at is not None:
				spans.append((at, i))
				at = None
			depth -= 1
			i += 1
			if depth == 1 and at is not None:
				spans.append((at, i))
				at = None
			if depth == 0:
				return spans, i
		elif c.isspace():
			if depth == 1 and at is not None:
				spans.append((at, i))
				at = None
			i += 1
		else:
			if depth == 1 and at is None:
				at = i
			i += 1


def proof(src, dst):
	text = Path(src).read_text()
	starts = [m.start() + 2 for m in re.finditer(r'(?m)^\t\t\(theorem F ', text)]
	if len(starts) < 2:
		return 1
	names = []
	for s in starts[-2:]:
		spans, _ = elements(text, s)
		words = [text[a:b] for a, b in spans]
		names.append(words[3] if words[2] in ('pub', 'local') else words[2])
	spans, _ = elements(text, starts[-1])
	a, b = spans[-1]
	# a last theorem proved by the one before it already is no control
	if text[a:b].strip() in ("'" + names[0], "'(" + names[0] + ')'):
		return 1
	Path(dst).write_text(text[:a] + "'" + names[0] + text[b:])
	print(names[1])
	return 0


def statement(src, dst):
	text = Path(src).read_text()
	thms = list(re.finditer(r'(?m)^theorem [^;]*\$([^$]*)\$\s*;', text))
	if len(thms) < 2 or thms[-1].group(1) == thms[-2].group(1):
		return 1
	m = thms[-1]
	Path(dst).write_text(text[: m.start(1)] + thms[-2].group(1) + text[m.end(1) :])
	return 0


sys.exit(
	{'proof': proof, 'statement': statement}[sys.argv[1]](sys.argv[2], sys.argv[3])
)
