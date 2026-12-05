"""Materialize the octets that a checked `bk_compile` theorem names, from the joined MM0 spec alone.

Usage: python3 -I extract.py SPEC.mm0 THEOREM 'AST ARGS' OUT.bin
       python3 -I extract.py SPEC.mm0 --def NAME OUT.bin

The first form requires `theorem THEOREM: $ bk_compile AST = bk_okv NAME $;` verbatim up to whitespace, with
NAME a nullary class def, and writes NAME's octets. The second form writes a nullary def's octets. A def body may use
only `bytes_cat A n B` (n must equal the octet count of A), `bytes_one v` (v < 256), `bytes_empty`, numerals
`mz Tb0 Tb1`, and other nullary class defs of the same kind. Independent of the emitter and of the proof generator.
"""
import re
import sys

ARITY = {'bytes_cat': 3, 'bytes_one': 1, 'bytes_empty': 0, 'Tb0': 1, 'Tb1': 1, 'mz': 0}


class Bad(Exception):
    pass


def statements(spec):
    """Declarations with their `;`, whitespace-normalized; `;` inside comments or math strings does not split"""
    out, cur = [], []
    for m in re.finditer(r'--[^\n]*|\$[^$]*\$|[^;$-]+|.', spec, re.S):
        t = m[0]
        if t.startswith('--'):
            cur.append(' ')
        elif t == '$':
            raise Bad('unterminated math string')
        else:
            cur.append(t)
            if t == ';':
                out.append(' '.join(''.join(cur).split()))
                cur.clear()
    if ''.join(cur).strip():
        raise Bad('unterminated declaration')
    return out


def lookup(stmts, kind, name):
    found = [s for s in stmts if re.match(rf'{kind} {re.escape(name)}\b', s)]
    if len(found) != 1:
        raise Bad(f'{kind} {name}: expected exactly one declaration, found {len(found)}')
    return found[0]


def body(stmts, name):
    m = re.fullmatch(rf'def {re.escape(name)}\s*:\s*class\s*=\s*\$(.*)\$\s*;', lookup(stmts, 'def', name))
    if not m:
        raise Bad(f'{name} is not a nullary class def')
    return m[1]


class Expander:
    def __init__(self, stmts):
        self.stmts, self.cache, self.active = stmts, {}, set()

    def tokens(self, text):
        return re.findall(r'[()]|[^\s()]+', text)

    def parse(self, toks, pos):
        if toks[pos] == '(':
            e, pos = self.parse_app(toks, pos + 1)
            if toks[pos] != ')':
                raise Bad('expected )')
            return e, pos + 1
        t = toks[pos]
        if t in ARITY and ARITY[t]:
            raise Bad(f'{t} needs arguments')
        return (t,), pos + 1

    def parse_app(self, toks, pos):
        t = toks[pos]
        if t == '(':
            return self.parse(toks, pos)
        args, pos = [], pos + 1
        for _ in range(ARITY.get(t, 0)):
            a, pos = self.parse(toks, pos)
            args.append(a)
        return (t, *args), pos

    def term(self, name):
        toks = self.tokens(body(self.stmts, name))
        e, pos = self.parse_app(toks, 0)
        if pos != len(toks):
            raise Bad(f'{name}: trailing tokens')
        return e

    def number(self, e):
        op, *args = e
        if op == 'mz':
            return 0
        if op in ('Tb0', 'Tb1'):
            return 2 * self.number(args[0]) + (op == 'Tb1')
        raise Bad(f'{op} is not a numeral')

    def octets(self, e):
        op, *args = e
        if op == 'bytes_empty':
            return b''
        if op == 'bytes_one':
            v = self.number(args[0])
            if v > 255:
                raise Bad(f'octet {v} out of range')
            return bytes([v])
        if op == 'bytes_cat':
            left = self.octets(args[0])
            if self.number(args[1]) != len(left):
                raise Bad(f'bytes_cat length {self.number(args[1])} but left part has {len(left)} octets')
            return left + self.octets(args[2])
        if op in ARITY or args:
            raise Bad(f'{op} is not an octet tree')
        return self.named(op)

    def named(self, name):
        if name in self.active:
            raise Bad(f'cyclic def {name}')
        if name not in self.cache:
            self.active.add(name)
            self.cache[name] = self.octets(self.term(name))
            self.active.discard(name)
        return self.cache[name]


def main(argv):
    if len(argv) != 5:
        print(__doc__, file=sys.stderr)
        return 2
    _, path, which, arg, out = argv
    try:
        sys.setrecursionlimit(100000)
        with open(path, encoding='utf-8') as f:
            stmts = statements(f.read())
        if which == '--def':
            name = arg
        else:
            stmt = lookup(stmts, 'theorem', which)
            ast = ' '.join(arg.split())
            m = re.fullmatch(rf'theorem {re.escape(which)}\s*:\s*\$ bk_compile {re.escape(ast)} = bk_okv (\w+) \$\s*;', stmt)
            if not m:
                raise Bad(f'{which} is not `bk_compile {ast} = bk_okv NAME`: {stmt[:200]}')
            name = m[1]
        data = Expander(stmts).named(name)
    except Bad as e:
        print(f'extract: {e}', file=sys.stderr)
        return 1
    with open(out, 'wb') as f:
        f.write(data)
    print(f'extract: {name}: {len(data)} octets')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
