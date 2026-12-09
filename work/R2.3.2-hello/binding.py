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


def check_bindings(name, parser, terms):
    """Compare let order and widths after folding the leading stores into the image."""
    one = name == 'hello'
    args = iter('z n b'.split() if one else 'f n z k u'.split())
    writes = iter([('B R D', 'x', 't'), ('C S F', 'y', 'q')])
    env, ops, tr, expr = {}, [], 'tr', None
    init, live = set(), set()
    for op in parser.ops:
        if op[0] == 'store':
            init.update((op[2], op[4]))
        elif op[0] == 'sys_write1':
            live.update(op[2:4])
        elif op[0] == 'exit':
            live.add(op[1])
    store_only = init - live

    for op in parser.ops:
        if op[0] == 'let' and op[1] not in store_only:
            width, value = parser.consts[op[1]]
            literal = {0: 'cz', 1: 'c1', 5: 'img_5', 12: 'img_12'}[value]
            var = env[op[1]] = next(args)
            ops.append(f'lets_bind c{width} {literal} {var}')
        elif op[0] == 'sys_write1':
            a, n = env[op[2]], env[op[3]]
            schedule, result, tail = next(writes)
            ops.append(f'src_write s h {a} {n} {tr} {schedule} {result} {tail}')
            tr = tail
        elif op[0] == 'exit':
            expr = f'src_exit o {env[op[1]]} {tr}'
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
        parser = Parser(name, text)
        forms = parser.forms()
        program = parser.validate(forms)
        check(name, program, literals, terms)
        check_bindings(name, parser, terms)
        exit_name = parser.ops[-1][1]
        const, = (op[2] for op in parser.ops if op[:2] == ['let', exit_name])
        const[2] = str(1 - program.exit_bit)
        changed = parser.validate(forms)
        try:
            check(name, changed, literals, terms)
        except AssertionError:
            pass
        else:
            raise RuntimeError(f'wrong exit for {name} not detected')
    print('Text/term cross-check: both images, call offsets, lengths, order and exit bits; 2 changed exits rejected')
