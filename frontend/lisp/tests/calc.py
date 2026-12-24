# Random lines for programs/calc.scm, and what they give by the integers of Python
# Usage: calc.py SEED COUNT IN OUT ERR
import random
import sys
from pathlib import Path

LIMIT = 2**29 - 1
LEVEL = {'<': 1, '>': 1, '=': 1, '+': 2, '-': 2, '*': 3, '/': 3, '%': 3, '^': 5}


class Bad(Exception):
	pass


def fits(x):
	if abs(x) > LIMIT:
		raise Bad('more than 30 bits')
	return x


def operate(op, a, b):
	if op in '/%':
		if b == 0:
			raise Bad('division by 0')
		q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
		return q if op == '/' else a - b * q
	if op == '^':
		if b < 0:
			raise Bad('a negative exponent')
		if abs(a) > 1 and b > 30:
			raise Bad('more than 30 bits')
		return fits(a**b)
	if op in '<>=':
		return int({'<': a < b, '>': a > b, '=': a == b}[op])
	return fits({'+': a + b, '-': a - b, '*': a * b}[op])


def value(e, env):
	match e:
		case int():
			return e
		case str():
			return env[e]
		case ('neg', a):
			return -value(a, env)
		case ('not', a):
			return int(value(a, env) == 0)
		case ('if', a, b, c):
			return value(b if value(a, env) else c, env)
		case ('call', (names, body), args):
			return value(body, dict(zip(names, [value(a, env) for a in args])))
		case (op, a, b):
			return operate(op, value(a, env), value(b, env))


# the text of E where only what binds as strongly as LEVEL may stand without parentheses
def text(e, level=0):
	match e:
		case int() | str():
			return str(e)
		case ('neg' | 'not' as op, a):
			own, s = 4, '-!'[op == 'not'] + text(a, 4)
		case ('if', a, b, c):
			own, s = 0, f'{text(a, 1)} ? {text(b)} : {text(c)}'
		case ('call', (names, _), args):
			own, s = 6, f'f{len(names)}({", ".join(map(text, args))})'
		case (op, a, b):
			own = LEVEL[op]
			s = (
				f'{text(a, 6)}^{text(b, 4)}'
				if op == '^'
				else f'{text(a, own)} {op} {text(b, own + 1)}'
			)
	return s if own >= level else f'({s})'


def expression(r, depth, names, functions):
	def sub():
		return expression(r, depth - 1, names, functions)

	if depth == 0 or r.random() < 0.1:
		return (
			r.choice(names)
			if names and r.random() < 0.3
			else r.choice([0, 1, 2, 3, 7, 10, 255, 32768, LIMIT, r.randint(0, LIMIT)])
		)
	kind = r.randrange(12)
	if kind == 0:
		return ('neg', sub())
	if kind == 1:
		return ('not', sub())
	if kind == 2:
		return ('if', sub(), sub(), sub())
	if kind == 3 and functions:
		f = r.choice(functions)
		return ('call', f, [sub() for _ in f[0]])
	if kind == 4:
		return ('^', r.choice([sub(), r.randint(0, 9)]), r.randint(0, 9))
	return (r.choice('+-*/%<>='), sub(), sub())


def main():
	r, count = random.Random(int(sys.argv[1])), int(sys.argv[2])
	functions = [
		(names, expression(r, 3, names, []))
		for names in (['x'], ['x', 'y'], ['x', 'y', 'z'])
	]
	lines = [
		f'fn f{len(names)}({", ".join(names)}) = {text(body)}' for names, body in functions
	]
	env, out, bad = {}, [], 0
	for i in range(count):
		e = expression(r, r.randint(1, 5), list(env), functions)
		name = r.choice(['a', 'b_1', 'Cc']) if r.random() < 0.2 else None
		lines.append(f'let {name} = {text(e)}' if name else text(e))
		try:
			v = value(e, env)
			if name:
				env[name] = v
			else:
				out.append(str(v))
		except Bad as why:
			bad += 1
			out.append(f'line {len(lines)}: {why}')
	for path, ls in zip(
		sys.argv[3:], (lines, out, [f'error: {bad} bad lines'] if bad else [])
	):
		Path(path).write_text(''.join(line + '\n' for line in ls))


main()
