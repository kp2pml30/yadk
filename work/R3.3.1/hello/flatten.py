"""Expand a literal octet def of an MM0 spec to its bytes.

Usage: python3 -I flatten.py SPEC.mm0 DEFNAME OUT.bin

Only bytes_cat, bytes_one, bytes_empty and numerals mz/Tb0/Tb1 are accepted; every `bytes_cat A n B` must
have n = length of A, and every octet must be below 256.
"""
import re
import sys

ARITY = {'bytes_cat': 3, 'bytes_one': 1, 'bytes_empty': 0, 'Tb0': 1, 'Tb1': 1, 'mz': 0}


class Bad(Exception):
    pass


def definition(spec, name):
    spec = re.sub(r'--[^\n]*', '', spec)
    found = re.findall(rf'(?:^|;)\s*def\s+{re.escape(name)}\s*:\s*class\s*=\s*\$([^$]*)\$\s*;', spec)
    if len(found) != 1:
        raise Bad(f'{name}: expected exactly one class def, found {len(found)}')
    return found[0]


def parse(text):
    tokens = re.findall(r'[()]|[^\s()]+', text)
    pos = 0

    def peek():
        return tokens[pos] if pos < len(tokens) else None

    def take():
        nonlocal pos
        if pos >= len(tokens):
            raise Bad('unexpected end of term')
        pos += 1
        return tokens[pos - 1]

    def atom():
        t = take()
        if t == '(':
            e = app()
            if take() != ')':
                raise Bad('expected )')
            return e
        if t not in ARITY or ARITY[t]:
            raise Bad(f'unexpected token {t!r}')
        return (t,)

    def app():
        t = take()
        if t == '(':
            e = app()
            if take() != ')':
                raise Bad('expected )')
            return e
        if t not in ARITY:
            raise Bad(f'unsupported symbol {t!r}')
        return (t, *(atom() for _ in range(ARITY[t])))

    e = app()
    if peek() is not None:
        raise Bad(f'trailing tokens from {peek()!r}')
    return e


def number(e):
    op, *args = e
    if op == 'mz':
        return 0
    if op in ('Tb0', 'Tb1'):
        return 2 * number(args[0]) + (op == 'Tb1')
    raise Bad(f'{op} is not a numeral')


def octets(e, out):
    op, *args = e
    if op == 'bytes_empty':
        return
    if op == 'bytes_one':
        v = number(args[0])
        if v >= 256:
            raise Bad(f'octet {v} out of range')
        out.append(v)
        return
    if op == 'bytes_cat':
        start = len(out)
        octets(args[0], out)
        n = number(args[1])
        if n != len(out) - start:
            raise Bad(f'bytes_cat length {n} but left part has {len(out) - start} octets')
        octets(args[2], out)
        return
    raise Bad(f'{op} is not an octet tree')


def main(argv):
    if len(argv) != 4:
        print(f'usage: {argv[0]} SPEC.mm0 DEFNAME OUT.bin', file=sys.stderr)
        return 2
    with open(argv[1], encoding='utf-8') as f:
        spec = f.read()
    try:
        sys.setrecursionlimit(100000)
        out = bytearray()
        octets(parse(definition(spec, argv[2])), out)
    except Bad as e:
        print(f'flatten: {e}', file=sys.stderr)
        return 1
    with open(argv[3], 'wb') as f:
        f.write(out)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
