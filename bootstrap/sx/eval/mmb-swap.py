"""
mmb-swap.py IN.mmb OUT.mmb PREFIX FROM TO [middle]: IN with the first theorem step citing FROM, in the
first theorem named PREFIX.. that has one, citing TO instead; with middle, the middle one of the steps
citing 1 theorem named FROM.. in 1 theorem named PREFIX.., those with the most of them, a step inside a
batch; prints that theorem's name. For the negative controls of check.sh: exit status 1 if there is none"""

import sys
from pathlib import Path

P_PROOF = 24
P_INDEX = 32
NAME_TAG = 0x656D614E
THM_STMTS = {0x02, 0x06, 0x0E}
THM_STEPS = {0x14, 0x15}


def le(b, i, n):
	return int.from_bytes(b[i : i + n], 'little')


def theorem_names(b):
	sorts, terms, thms, index = b[5], le(b, 8, 4), le(b, 12, 4), le(b, P_INDEX, 8)
	for k in range(le(b, index, 8)):
		if le(b, index + 8 + 16 * k, 4) == NAME_TAG:
			table = le(b, index + 16 + 16 * k, 8)
			names = []
			for i in range(sorts + terms, sorts + terms + thms):
				at = le(b, table + 16 * i + 8, 8)
				names.append(b[at : b.index(0, at)].decode())
			return names
	raise ValueError('no Name table')


def command(b, pos):
	width = (0, 1, 2, 4)[b[pos] >> 6]
	return b[pos] & 0x3F, width, le(b, pos + 1, width), pos + 1 + width


# (NAME, [(AT, NEXT, WIDTH) ...]) per theorem named PREFIX.., its steps citing old
def citing(b, names, prefix, old):
	pos, k = le(b, P_PROOF, 4), 0
	while b[pos]:
		code, _, size, start = command(b, pos)
		if code in THM_STMTS:
			if names[k].startswith(prefix):
				at, steps = start, []
				while at < pos + size and b[at]:
					c, width, data, nxt = command(b, at)
					if c in THM_STEPS and data == old:
						steps.append((at, nxt, width))
					at = nxt
				if steps:
					yield names[k], steps
			k += 1
		pos += size


def swap(b, prefix, old, new, middle=None):
	names = theorem_names(b)
	new = names.index(new)
	if middle:
		found = [t for k, n in enumerate(names) if n.startswith(old) for t in citing(b, names, prefix, k)]
		found = sorted(found, key=lambda t: -len(t[1]))[:1]
		pick = lambda steps: steps[len(steps) // 2]
	else:
		found = citing(b, names, prefix, names.index(old))
		pick = lambda steps: steps[0]
	for name, steps in found:
		at, nxt, width = pick(steps)
		if new >= 1 << (8 * width):
			raise ValueError(f'{name}: the index of {names[new]} does not fit')
		b[at + 1 : nxt] = new.to_bytes(width, 'little')
		return name
	return None


if __name__ == '__main__':
	b = bytearray(Path(sys.argv[1]).read_bytes())
	name = swap(b, *sys.argv[3:7])
	if name is None:
		sys.exit(1)
	Path(sys.argv[2]).write_bytes(b)
	print(name)
