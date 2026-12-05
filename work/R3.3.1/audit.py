"""Gate the joined spec against the choice-free basis and write the rejection controls."""
from pathlib import Path
import re
import sys

build = Path(sys.argv[1])
spec = (build / 'all.flat.mm0').read_text()
if not __debug__:
    raise SystemExit('audit requires Python assertions')


def declarations(text):
    # MM0 comments and math strings are not declaration boundaries
    result, parts = [], []
    for m in re.finditer(r'--[^\n]*|\$[^$]*\$|[^;$-]+|.', text, re.S):
        token = m[0]
        if token.startswith('--'):
            parts.append(' ')
        elif token == ';':
            result.append(' '.join(''.join(parts).split()))
            parts.clear()
        elif token == '$':
            raise ValueError('unterminated MM0 math string')
        else:
            parts.append(token)
    if ''.join(parts).strip():
        raise ValueError('unterminated MM0 declaration')
    return result


def primitives(text):
    trusted = []
    for stmt in declarations(text):
        kind = stmt.split(' ', 1)[0]
        if kind in {'axiom', 'term', 'sort', 'strict', 'pure', 'provable', 'free'}:
            trusted.append(stmt)
        elif kind not in {'def', 'theorem', 'delimiter', 'notation', 'infixl', 'infixr', 'prefix', 'coercion'}:
            raise ValueError(f'unsupported declaration: {stmt[:60]}')
    return trusted


reference = [s for s in primitives(Path('../../third-party/mm0/examples/set.mm0').read_text())
             if not s.startswith('axiom ax_ac ')]
assert sum(s.startswith('axiom ') for s in reference) == 23
assert primitives((build / 'work/R0.2b/basis/set.mm0').read_text()) == reference
assert primitives(spec) == reference
assert not any(re.search(r'\b(?:sorry|ax_ac)\b', s) for s in declarations(spec))
assert primitives('term t: set;  axiom extra: $ T. $;') == ['term t: set', 'axiom extra: $ T. $']
print('23 foundation axioms and all primitive sorts/terms matched; no choice')


def sexpr(text):
    tokens = re.findall(r'[()]|[^\s()]+', text)
    pos = 0

    def parse():
        nonlocal pos
        t = tokens[pos]; pos += 1
        if t != '(':
            return t
        items = []
        while tokens[pos] != ')':
            items.append(parse())
        pos += 1
        return items
    tree = parse()
    assert pos == len(tokens)
    return tree


def num(t):
    if t == 'mz':
        return 0
    assert isinstance(t, list) and t[0] in ('Tb0', 'Tb1') and len(t) == 2, t
    return 2 * num(t[1]) + int(t[0][-1])


def numeral(n):
    return f'(Tb{n % 2} {numeral(n // 2)})' if n else 'mz'


def render(t):
    return t if isinstance(t, str) else '(' + ' '.join(map(render, t)) + ')'


def length(t):
    if t == 'bytes_empty':
        return 0
    if t[0] == 'bytes_one':
        return 1
    assert t[0] == 'bytes_cat'
    return length(t[1]) + length(t[3])


def replace_octet(t, i, old, new):
    if t[0] == 'bytes_one':
        assert i == 0 and num(t[1]) == old, (i, t)
        return ['bytes_one', sexpr(numeral(new))]
    k = length(t[1])
    if i < k:
        return ['bytes_cat', replace_octet(t[1], i, old, new), t[2], t[3]]
    return ['bytes_cat', t[1], t[2], replace_octet(t[3], i - k, old, new)]


def mutate_statement(text, name, old, new):
    m = re.search(rf'(?ms)^theorem {name}\b.*?;', text)
    assert m and m[0].count(old) == 1, name
    return text[:m.start()] + m[0].replace(old, new) + text[m.end():]


def mutate_literal(text, name, index, old, new):
    m = re.search(rf'(?ms)^def {name}: class = \$(.*?)\$;', text)
    assert m, name
    body = render(replace_octet(sexpr(m[1]), index, old, new))
    return text[:m.start(1)] + f' {body} ' + text[m.end(1):]


statements = {
    'decode-buffer-address': ('wr_decode', '(wr_imm T V F N K)', '(x_at V K)'),
    'decode-next-rip': ('wr_decode', '(wr_rip T (ms K))', '(wr_rip T K)'),
    'data-address': ('wr_data', '(pAdd (wr_rip T N) I) = x_at D I', '(pAdd (wr_rip T N) (ms I)) = x_at D I'),
    'image-length': ('wr_imageSeq', '(wr_size T N D)', '(ms (wr_size T N D))'),
    'entry': ('wr_entryRip', 'x_entry', 'x_addr mz'),
    'empty-accepted': ('wr_noEntry', '~ x_elf', 'x_elf'),
}
# hello: octet 142 is the low octet of the RSI buffer address 0x4000b8, octet 18 is e_machine 0x3e
literals = {
    'hello-buffer-address': ('wr_helloElf', 142, 0xb8, 0xb9),
    'hello-machine': ('wr_helloElf', 18, 0x3e, 0x3f),
    'two-buffer-address': ('wr_twoElf', 142, 0xe7, 0xe8),
}
negative = build / 'negative'
negative.mkdir()
for name, args in statements.items():
    (negative / f'{name}.mm0').write_text(mutate_statement(spec, *args))
for name, args in literals.items():
    (negative / f'{name}.mm0').write_text(mutate_literal(spec, *args))
print(f'{len(statements) + len(literals)} controls written')
