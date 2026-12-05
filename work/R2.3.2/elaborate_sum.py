"""Emit the static and executable interpretations of one closed SSA tree."""
import argparse
import re
from pathlib import Path
from sum_source import BLOCKS


def app(name, *args):
    return '(' + ' '.join((name, *args)) + ')'


def nat(n):
    if not isinstance(n, int) or n < 0:
        raise ValueError(f'not a natural: {n}')
    return 'cz' if n == 0 else f'c{n}'


def width(n):
    if n <= 0:
        raise ValueError(f'nonpositive width: {n}')
    return nat(n)


def cons(xs):
    value, pf = 'tyNil', 'eqcid'
    for x, h in reversed(xs):
        value, pf = app('tyCons', x, value), app('tyNodes', h, pf)
    return value, pf


def formal(t):
    if isinstance(t, int):
        return app('tyWord', width(t))
    return app('tyCode', cons([(formal(a), 'eqcid') for a in t])[0])


def valid_name(name):
    return name != '_' and re.fullmatch('[A-Za-z_][A-Za-z0-9_]*', name)


def emit(blocks):
    lines = ['import "sumJumps.mm1";', 'import "typing.mm1";', '']
    decl = {}
    for label, (params, _) in blocks.items():
        if not valid_name(label) or label in {'heap', 'e', 'o', 'st', 'V', 'R'}:
            raise ValueError(f'invalid block name {label}')
        sig = cons([(formal(t), 'eqcid') for _, t in params])[0]
        decl[label] = (app('tyAddr', sig), 'eqcid')

    def block(label, params, ops):
        env = {'heap': (app('tyMem', 'c64'), 'eqcid'), **decl}
        binders = []

        def bind(name, val):
            if not valid_name(name) or name in {'st', 'o', 'e', 'V', 'R'} or name in env or name in binders:
                raise ValueError(f'{label}: invalid or shadowing definition {name}')
            binders.append(name)
            env[name] = val

        def local(name):
            if name not in env:
                raise ValueError(f'{label}: undefined SSA name {name}')
            return env[name]

        def fresh():
            name = f'tmp{len(binders)}'
            if name in env:
                raise ValueError(f'{label}: reserved internal name {name}')
            binders.append(name)
            return name

        for name, t in params:
            bind(name, (formal(t), 'eqcid'))
        binders.append('st')

        def walk(rows):
            row, *rest = rows
            kind = row[0]
            if kind in ('exit', 'branch', 'direct', 'indirect') and rest:
                raise ValueError('instructions after terminator')
            if kind == 'exit':
                a, h = local(row[1])
                return app('tyExit', a), app('tyValidI', h), app('yExit', 'V', 'o', row[1])
            if kind in ('direct', 'indirect'):
                _, dest, *args = row
                if kind == 'direct' and dest not in decl:
                    raise ValueError(f'undefined block {dest}')
                t, h = local(dest)
                sig, k = cons([local(a) for a in args])
                static = app('tyDirect' if kind == 'direct' else 'tyIndirect', t, sig)
                args = args + ['st']
                tails = [fresh() for _ in range(len(args) + 1)]
                run = app('yJmp', 'o', dest, tails[-1])
                for i, arg in reversed(list(enumerate(reversed(args)))):
                    run = app('yMk', arg, tails[i], tails[i + 1], run)
                return static, app('tyJumpI', h, k), app('yMk0', tails[0], run)
            if kind == 'branch':
                _, c, left, right = row
                t, h = local(c)
                before = env.copy()
                a, ha, ra = walk(left)
                env.clear()
                env.update(before)
                b, hb, rb = walk(right)
                return (app('tyBranch', t, a, b), app('tyValidI', app('iani', app('iani', h, ha), hb)),
                        app('yBr', 'V', 'o', c, ra, rb))
            name, op, *operands = row
            if op == 'const':
                w, literal = operands
                t, out, h = app('tyConst', width(w)), formal(w), 'eqcid'
                run = ['yConst', 'V', width(w), nat(literal), 'o']
            elif op in ('int_eq', 'int_add', 'int_sub'):
                w, a, b = operands
                ta, ha = local(a)
                tb, hb = local(b)
                t = app('ty' + op.removeprefix('int_').title(), width(w), ta, tb)
                out = formal(1 if op == 'int_eq' else w)
                h = app('tyGateI', app('iani', ha, hb))
                run = [op, 'V', width(w), 'o', a, b]
            elif op == 'int_zext':
                w, n, a = operands
                if w > n:
                    raise ValueError('zext narrows its input')
                ta, ha = local(a)
                t, out, h = app('tyZext', width(w), width(n), ta), formal(n), app('tyGateI', ha)
                run = [op, 'V', width(w), width(n), 'o', a]
            elif op == 'load':
                w, k, m, i = operands
                if k <= 0 or k.bit_length() > w:
                    raise ValueError('load byte count does not fit the address width')
                tm, hm = local(m)
                ti, hi = local(i)
                out = formal(8*k)
                t = app('tyLoad', width(w), width(8*k), tm, ti)
                h = app('tyGateI', app('iani', hm, hi))
                run = ['state_load', 'V', width(w), width(8*k), nat(k), 'o', 'st', m, i]
            else:
                raise ValueError(f'unknown operation {op}')
            alias = f'{label}_{name}'
            bind(name, (alias, alias + 'Type'))
            lines.extend((f'def {alias}: class = $ {t} $;',
                          f'theorem {alias}Type: $ {alias} = {out} $ = \'{h};'))
            k, hk, r = walk(rest)
            return (app('tyBind', alias, k), app('tyValidI', app('iani', app('tyProduced', alias + 'Type'), hk)),
                    app(*run, name, r))

        t, h, r = walk(ops)
        names = [p for p, _ in params] + ['st']
        def decode(typ):
            if isinstance(typ, int):
                return app('wWc', 'V', width(typ))
            if typ == (64,) and label == 'asum':
                return 'R'
            raise ValueError(f'no linked entry class for {typ}')

        dec = [decode(typ) for _, typ in params] + ['yAnyT']
        tails = ['e'] + [fresh() for _ in names]
        r = app('yNil', tails[-1], r)
        for i, name in reversed(list(enumerate(names))):
            r = app('yDec', tails[i], dec[i], name, tails[i+1], r)
        header = '(V R: class) (heap asum e o' if label == 'asum' else '(V: class) (e o'
        lines.extend((f'def {label}_syntax: class = $ {t} $;',
                      f'theorem {label}_checks: $ tyValidated {label}_syntax $ = \'{h};',
                      f'def {label}_run {header} .' + ' .'.join(binders) + f': set): wff = $ {r} $;', ''))

    for label, (params, ops) in blocks.items():
        block(label, params, ops)
    lines.extend(('pub theorem sum_syntax: $ tyValidated (tyBoth asum_syntax aret_syntax) $ =',
                  "  '(tyValidI (iani asum_checks aret_checks));",
                  'pub theorem sum_source (V R: class) (heap asum e o: set):',
                  '  $ asum_run V R heap asum e o <-> sumBody V R heap asum e o $ = (fresh \'Lbiid);',
                  'pub theorem sum_retSource (V: class) (e o: set): $ aret_run V e o <-> retBody V e o $ = (fresh \'Lbiid);',
                  'pub theorem sum_validated (V: class) (heap asum aret: set) (hL: $ sumLaws V $):',
                  '  $ tyValidated (tyBoth asum_syntax aret_syntax) /\\ yTypedJump (sumPc V heap asum aret) (sumTyped V asum aret) $ =',
                  "  '(iani sum_syntax (sum_jumps hL));", ''))
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.write_text(emit(BLOCKS))
