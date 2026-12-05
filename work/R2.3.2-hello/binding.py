"""Cross-check the two text fixtures against public terms; this is not R2.5.1 validation."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'fixtures'))
from emit import Parser


def body(source, name):
    match = re.search(rf'\bdef {name}\b[^;]*?=\s*\$([^$]+)\$;', source)
    if not match:
        raise ValueError(f'missing {name}')
    return ' '.join(match[1].split())


def expand(expr):
    tokens = iter(re.findall(r'[\w]+', expr))

    def parse():
        token = next(tokens)
        if token == 'mz':
            return 0
        if token in ('Tb0', 'Tb1'):
            return 2 * parse() + int(token[-1])
        if token == 'bytes_one':
            return bytes([parse()])
        if token == 'bytes_cat':
            left, offset, right = parse(), parse(), parse()
            if offset != len(left):
                raise ValueError('wrong concat offset')
            return left + right
        raise ValueError(token)

    result = parse()
    if next(tokens, None) is not None:
        raise ValueError('extra tokens in literal')
    return result


def check(name, program, literals, terms):
    words = {0: 'z', 1: 'u'}
    for n, param in [(5, 'f'), (12, 'n')]:
        assert expand(body(literals, f'img_{n}')) == n
        words[n] = param
    if name == 'hello':
        spec, fragments, binders = 'raw_hello', ['hello'], [('B R D', 'x', 't')]
        data = expand(body(literals, 'img_hello'))
    else:
        spec, fragments = 'raw_two', ['head', 'tail']
        binders = [('B R D', 'x', 't'), ('C S F', 'y', 'q')]
        assert body(terms, 'img_two') == 'bytes_cat img_tail img_5 img_head'
        data = expand(body(literals, 'img_tail')) + expand(body(literals, 'img_head'))
    assert program.data == data and len(program.writes) == len(binders)
    trace = 'tr'
    nodes = []
    for call, frag, (labels, result, tail) in zip(program.writes, fragments, binders, strict=True):
        assert data[call.offset:call.offset + call.count] == expand(body(literals, 'img_' + frag))
        nodes.append(f'src_write s h {words[call.offset]} {words[call.count]} {trace} {labels} {result} {tail}')
        trace = tail
    expr = f'src_exit o {words[program.exit_bit]} {trace}'
    for node in reversed(nodes):
        expr = f'{node} ({expr})'
    assert body(terms, spec) == expr, (spec, expr)


def check_bindings(name, text, terms):
    """Keep silent let positions and widths; raw offset substitution alone loses those."""
    one = name == 'hello'
    args = iter('z n b'.split() if one else 'f n z k u'.split())
    writes = iter([('B R D', 'x', 't'), ('C S F', 'y', 'q')])
    env, ops, tr, expr = {}, [], 'tr', None

    def operand(token, width):
        if token in env:
            return env[token]
        literal = {0: 'cz', 1: 'c1', 5: 'img_5', 12: 'img_12'}[int(token, 0)]
        var = next(args)
        ops.append(f'lets_bind {width} {literal} {var}')
        return var

    for line in text.splitlines():
        line = line.split('#', 1)[0].strip()
        if line.startswith('let '):
            m = re.fullmatch(r'let (\w+): (word|bit) = (\w+)', line)
            env[m[1]] = operand(m[3], 'c64' if m[2] == 'word' else 'c1')
        elif line.startswith('sys_write1'):
            m = re.fullmatch(r'sys_write1\(\w+, (\w+), (\w+)\)', line)
            a, n = operand(m[1], 'c64'), operand(m[2], 'c64')
            schedule, result, tail = next(writes)
            ops.append(f'src_write s h {a} {n} {tr} {schedule} {result} {tail}')
            tr = tail
        elif line.startswith('exit '):
            expr = f'src_exit o {operand(line[5:], "c1")} {tr}'
    assert expr and next(args, None) is None
    for op in reversed(ops):
        expr = f'{op} ({expr})'
    assert body(terms, 'lets_hello' if one else 'lets_two') == expr


if __name__ == '__main__':
    literals = (ROOT / 'source/imageLiterals.mm0').read_text()
    terms = '\n'.join((ROOT / 'source' / s).read_text() for s in ('rawFixtures.mm0', 'images.mm0', 'lets.mm0'))
    for name in ['hello', 'two-writes']:
        file = ROOT / 'fixtures' / (name + '.yair')
        text = file.read_text()
        check(name, Parser(name, text).parse(), literals, terms)
        check_bindings(name, text, terms)
        changed = re.sub(r'\bexit (ok|1)', 'exit ' + ('1' if name == 'hello' else '0'), text)
        try:
            check(name, Parser(name, changed).parse(), literals, terms)
        except AssertionError:
            pass
        else:
            raise RuntimeError(f'wrong exit for {name} not detected')
    print('Text/term cross-check: both images, call offsets, lengths, order and exit bits; 2 changed exits rejected')
