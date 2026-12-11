"""Compare the joined verdict's template bodies with their independent named SSA forms."""

import re
import sys
from pathlib import Path


def idx(k):
	return 'cz' if k == 0 else (f'ir_n{k}' if k <= 13 else f'fe_i{k}')


def lst(xs):
	return 'cz' if not xs else f'(ir_pair {xs[0]} {lst(xs[1:])})'


def body(code, env):
	"""code: list of steps; env: names, index 0 first."""

	def at(n):
		if n not in env:
			raise KeyError(f'{n} not in {env}')
		return idx(env.index(n))

	step, rest = code[0], code[1:]
	kind = step[0]
	if kind == 'op':
		_, name, f, args = step
		return f'(ir_op {f} {lst([at(a) for a in args])} {body(rest, [name] + env)})'
	if kind == 'eff':
		_, f, args = step
		return f'(ir_eff {f} {lst([at(a) for a in args])} {body(rest, env)})'
	if kind == 'br':
		assert not rest
		_, c, k1, k2 = step
		return f'(ir_br {at(c)} {body(k1, env)} {body(k2, env)})'
	if kind == 'jmp':
		assert not rest
		_, t, args = step
		return f'(ir_jmp {at(t)} {lst([at(a) for a in reversed(args)])})'
	if kind == 'exit':
		assert not rest
		return f'(ir_exit {at(step[1])})'
	raise ValueError(kind)


W64 = '(ir_tWord ir_w64)'
W1 = '(ir_tWord ir_w1)'
CODE = '(ir_tCode fe_S0)'
REGS = ['sp', 'fp', 'cp', 'u']


def tab(name, h, e=W64):
	return ('op', name, f'(ir_fTable {h} {e})', [])


def c64(name, lit):
	return ('op', name, f'(ir_fConst64 {lit})', [])


def add(name, a, b):
	return ('op', name, 'ir_fAdd64', [a, b])


def sub(name, a, b):
	return ('op', name, 'ir_fSub64', [a, b])


def eq(name, a, b):
	return ('op', name, 'ir_fEq64', [a, b])


def get(name, t, i, e=W64):
	return ('op', name, f'(ir_fGet {e})', [t, i])


def put(t, i, v, e=W64):
	return ('eff', f'(ir_eSet {e})', [t, i, v])


def addr(name, v, s='fe_S0'):
	return ('op', name, f'(ir_fAddr {v} {s})', [])


def jump(t, args):
	return ('jmp', t, args)


def trap():
	return [('op', 'one', '(ir_fConst1 c1)', []), ('exit', 'one')]


def nxt(target, sp='sp', fp='fp', cp='cp', u='u'):
	return [addr('k', target), jump('k', [sp, fp, cp, u])]


# Bodies: (def name, parameters, entry names, code)
T = {}
T['fe_tConst'] = (
	'(L R: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('x', 'L'),
		put('os', 'sp', 'x'),
		c64('one', 'c1'),
		add('sp1', 'sp', 'one'),
		*nxt('R', sp='sp1'),
	],
)
T['fe_tGet'] = (
	'(I R: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('i', 'I'),
		add('a', 'fp', 'i'),
		get('x', 'os', 'a'),
		put('os', 'sp', 'x'),
		c64('one', 'c1'),
		add('sp1', 'sp', 'one'),
		*nxt('R', sp='sp1'),
	],
)
T['fe_tSet'] = (
	'(I R: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('one', 'c1'),
		sub('sp1', 'sp', 'one'),
		get('x', 'os', 'sp1'),
		c64('i', 'I'),
		add('a', 'fp', 'i'),
		put('os', 'a', 'x'),
		*nxt('R', sp='sp1'),
	],
)
for nm, f in (('fe_tAdd', 'ir_fAdd64'), ('fe_tSub', 'ir_fSub64')):
	T[nm] = (
		'(R: class)',
		REGS,
		[
			tab('os', 'fe_hOS'),
			c64('one', 'c1'),
			sub('sp1', 'sp', 'one'),
			get('b', 'os', 'sp1'),
			sub('sp2', 'sp1', 'one'),
			get('a', 'os', 'sp2'),
			('op', 'r', f, ['a', 'b']),
			put('os', 'sp2', 'r'),
			*nxt('R', sp='sp1'),
		],
	)
T['fe_tEq'] = (
	'(L R: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('one', 'c1'),
		sub('sp1', 'sp', 'one'),
		get('b', 'os', 'sp1'),
		sub('sp2', 'sp1', 'one'),
		get('a', 'os', 'sp2'),
		eq('e', 'a', 'b'),
		(
			'br',
			'e',
			[c64('t', 'L'), put('os', 'sp2', 't'), *nxt('R', sp='sp1')],
			[c64('f', 'cz'), put('os', 'sp2', 'f'), *nxt('R', sp='sp1')],
		),
	],
)
T['fe_tEqz'] = (
	'(L R: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('one', 'c1'),
		sub('sp1', 'sp', 'one'),
		get('a', 'os', 'sp1'),
		c64('z', 'cz'),
		eq('e', 'a', 'z'),
		(
			'br',
			'e',
			[c64('t', 'L'), put('os', 'sp1', 't'), *nxt('R')],
			[put('os', 'sp1', 'z'), *nxt('R')],
		),
	],
)
T['fe_tBlock'] = (
	'(Kd N Bd R: class)',
	REGS,
	[
		tab('tk', 'fe_hK'),
		c64('kd', 'Kd'),
		put('tk', 'cp', 'kd'),
		tab('tn', 'fe_hN'),
		c64('n', 'N'),
		put('tn', 'cp', 'n'),
		tab('tb', 'fe_hB'),
		put('tb', 'cp', 'sp'),
		tab('c1', 'fe_hC1', CODE),
		addr('kb', 'Bd'),
		put('c1', 'cp', 'kb', CODE),
		tab('c2', 'fe_hC2', CODE),
		addr('kr', 'R'),
		put('c2', 'cp', 'kr', CODE),
		c64('one', 'c1'),
		add('cp1', 'cp', 'one'),
		jump('kb', ['sp', 'fp', 'cp1', 'u']),
	],
)
T['fe_tBrIf'] = (
	'(R Br: class)',
	REGS,
	[
		tab('os', 'fe_hOS'),
		c64('one', 'c1'),
		sub('sp1', 'sp', 'one'),
		get('x', 'os', 'sp1'),
		c64('z', 'cz'),
		eq('e', 'x', 'z'),
		('br', 'e', nxt('R', sp='sp1'), nxt('Br', sp='sp1')),
	],
)
# The frame or label on top of the control stack is at `cp - 1`
TOP = [
	c64('one', 'c1'),
	sub('b', 'cp', 'one'),
	tab('tk', 'fe_hK'),
	get('kd', 'tk', 'b'),
	c64('two', 'c2'),
	eq('isf', 'kd', 'two'),
]
RET = [addr('kh', 'fe_aRet'), jump('kh', REGS)]
T['fe_tRet'] = (
	'',
	REGS,
	[*TOP, ('br', 'isf', RET, [addr('k', 'fe_cRet'), jump('k', ['sp', 'fp', 'b', 'u'])])],
)
# Leaving a block label: copy its `N` results down to its base, pop it, continue after it
EXIT = [
	tab('tn', 'fe_hN'),
	get('n', 'tn', 'b'),
	tab('tb', 'fe_hB'),
	get('bs', 'tb', 'b'),
	tab('c2', 'fe_hC2', CODE),
	get('k', 'c2', 'b', CODE),
	sub('src', 'sp', 'n'),
	add('sp1', 'bs', 'n'),
	addr('kc', 'fe_aCp', 'fe_sCp'),
	jump('kc', ['src', 'bs', 'n', 'sp1', 'fp', 'b', 'u', 'k']),
]
LOOP = [
	tab('tb', 'fe_hB'),
	get('bs', 'tb', 'b'),
	tab('c1', 'fe_hC1', CODE),
	get('k', 'c1', 'b', CODE),
	jump('k', ['bs', 'fp', 'cp', 'u']),
]
T['fe_tBr0'] = (
	'',
	REGS,
	[*TOP, ('br', 'isf', RET, [eq('isl', 'kd', 'one'), ('br', 'isl', LOOP, EXIT)])],
)
T['fe_tBrUp'] = (
	'(Br: class)',
	REGS,
	[
		c64('one', 'c1'),
		sub('b', 'cp', 'one'),
		addr('k', 'Br'),
		jump('k', ['sp', 'fp', 'b', 'u']),
	],
)
T['fe_tEnd'] = (
	'',
	REGS,
	[
		c64('z', 'cz'),
		eq('root', 'cp', 'z'),
		(
			'br',
			'root',
			[('op', 'ok', '(ir_fConst1 cz)', []), ('exit', 'ok')],
			[
				*TOP,
				(
					'br',
					'isf',
					RET,
					[
						tab('c2', 'fe_hC2', CODE),
						get('k', 'c2', 'b', CODE),
						jump('k', ['sp', 'fp', 'b', 'u']),
					],
				),
			],
		),
	],
)


def call(general):
	enter = [
		tab('tk', 'fe_hK'),
		c64('two', 'c2'),
		put('tk', 'cp', 'two'),
		tab('tn', 'fe_hN'),
		c64('nr', 'Nr'),
		put('tn', 'cp', 'nr'),
		tab('tb', 'fe_hB'),
		c64('np', 'Np'),
		sub('ob', 'sp', 'np'),
		put('tb', 'cp', 'ob'),
		tab('tf', 'fe_hF'),
		put('tf', 'cp', 'fp'),
		tab('tu', 'fe_hU'),
		put('tu', 'cp', 'u'),
		tab('c1', 'fe_hC1', CODE),
		addr('kr', 'R'),
		put('c1', 'cp', 'kr', CODE),
		c64('nl', 'Nl'),
		add('sp1', 'sp', 'nl'),
		c64('one', 'c1'),
		add('cp1', 'cp', 'one'),
		*([] if general else [c64('c', 'C'), add('u1', 'u', 'c')]),
		addr('kb', 'Bd'),
		addr('kz', 'fe_aZf', 'fe_sZf'),
		jump('kz', ['sp', 'nl', 'sp1', 'ob', 'cp1', 'u1', 'kb']),
	]
	if general:
		return [
			tab('bt', 'fe_hBT'),
			c64('z', 'cz'),
			get('b', 'bt', 'z'),
			c64('c', 'C'),
			add('u1', 'u', 'c'),
			('op', 'deny', 'ir_fLtU64', ['b', 'u1']),
			('br', 'deny', trap(), enter),
		]
	return [
		tab('bt', 'fe_hBT', W1),
		c64('cm', 'Cm'),
		add('a', 'u', 'cm'),
		get('fit', 'bt', 'a', W1),
		('br', 'fit', enter, trap()),
	]


T['fe_tTrap'] = ('', REGS, trap())
ZF = ['p', 'n', 'sp', 'fp', 'cp', 'u', 'k']
T['fe_tZf'] = (
	'',
	ZF,
	[
		c64('z', 'cz'),
		eq('e', 'n', 'z'),
		(
			'br',
			'e',
			[jump('k', REGS)],
			[
				tab('os', 'fe_hOS'),
				put('os', 'p', 'z'),
				c64('one', 'c1'),
				add('p1', 'p', 'one'),
				sub('n1', 'n', 'one'),
				addr('kz', 'fe_aZf', 'fe_sZf'),
				jump('kz', ['p1', 'n1', 'sp', 'fp', 'cp', 'u', 'k']),
			],
		),
	],
)
CP = ['src', 'dst', 'n', 'sp', 'fp', 'cp', 'u', 'k']
T['fe_tCp'] = (
	'',
	CP,
	[
		c64('z', 'cz'),
		eq('e', 'n', 'z'),
		(
			'br',
			'e',
			[jump('k', REGS)],
			[
				tab('os', 'fe_hOS'),
				get('x', 'os', 'src'),
				put('os', 'dst', 'x'),
				c64('one', 'c1'),
				add('s1', 'src', 'one'),
				add('d1', 'dst', 'one'),
				sub('n1', 'n', 'one'),
				addr('kc', 'fe_aCp', 'fe_sCp'),
				jump('kc', ['s1', 'd1', 'n1', 'sp', 'fp', 'cp', 'u', 'k']),
			],
		),
	],
)
# Return to the frame on top: its results go to its operand base, the caller registers come back
T['fe_tHRet'] = (
	'',
	REGS,
	[
		c64('one', 'c1'),
		sub('b', 'cp', 'one'),
		tab('tn', 'fe_hN'),
		get('n', 'tn', 'b'),
		tab('tb', 'fe_hB'),
		get('ob', 'tb', 'b'),
		tab('tf', 'fe_hF'),
		get('cfp', 'tf', 'b'),
		tab('tu', 'fe_hU'),
		get('cu', 'tu', 'b'),
		tab('c1', 'fe_hC1', CODE),
		get('k', 'c1', 'b', CODE),
		sub('src', 'sp', 'n'),
		add('sp1', 'ob', 'n'),
		addr('kc', 'fe_aCp', 'fe_sCp'),
		jump('kc', ['src', 'ob', 'n', 'sp1', 'cfp', 'b', 'cu', 'k']),
	],
)
T['fe_tInvoke'] = ('', REGS, nxt('fe_cInvoke'))


def audit(joined, owner):
	if owner not in ('R3.1.1', 'R3.1.2'):
		sys.exit(f'unknown frontend: {owner}')
	forms = dict(T, fe_tCall=('', REGS, call(owner == 'R3.1.2')))
	src = Path(joined).read_text()
	for name, (_, env, code) in forms.items():
		matches = re.findall(rf'(?ms)^(?:pub )?def {name}\b[^;]*?=\s*\$([^$]*)\$;', src)
		if len(matches) != 1 or ' '.join(matches[0].split()) != body(code, env)[1:-1]:
			sys.exit(f'SSA template differs: {name}')
	print(f'SSA audit: {len(forms)} template bodies match')


if __name__ == '__main__':
	audit(*sys.argv[1:])
