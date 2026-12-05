"""Emit the proof for this fixed ELF; no serializer or ELF parameters."""
from functools import cache
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / 'R1.2.1/literals'))
from emit import Proofs, balanced, build_succ, num, succ, term

IMAGE = bytes.fromhex('''
7f454c4602010100 0000000000000000 02003e0001000000 7800400000000000
4000000000000000 0000000000000000 0000000040003800 0100000000000000
0100000005000000 0000000000000000 0000400000000000 0000400000000000
7a00000000000000 7a00000000000000 0010000000000000 0f05
''')
tree = balanced(IMAGE)
definition = f'def x_fixture: class = $ {term(tree)} $;'
exports = {
    'x_fixtureElf': 'x_elf x_fixture',
    'x_fixtureLength': 'x_len x_fixture = Tb0 (ms (Tb0 (Tb0 x_elfF)))',
    'x_fixtureTail0': 'x_at x_fixture x_elf78 = x_elfF',
    'x_fixtureTail1': 'x_at x_fixture (ms x_elf78) = Tb1 u2',
}
header = 'import "../loader/loader.mm0";\nimport "../../R1.2.1/bytes/closure.mm0";'
spec = [header, definition, *(f'theorem {k}: $ {v} $;' for k, v in exports.items())]
if sys.argv[1:] == ['--spec']:
    print('\n'.join(spec)); sys.exit()

proof = Proofs('fx')
def save(name, goal, body):
    proof.lines.append(f"theorem {name}: $ {goal} $ = '{body};")
    return name
seq = save('fxSequence', f'bytes_seq x_fixture {num(len(IMAGE))}', proof.sequence(tree))

# Parse only the first-order fragment used by the canonical loader predicates.
defs = {n: (args.split() if args else [], text) for n, args, text in re.findall(
    r'def (\w+)(?: \(([A-Z ]+):class\))?: (?:class|wff) = \$(.*?)\$;',
    (HERE.parent/'loader/loader.mm0').read_text(), re.S)}
defs['x_addr'] = (['I'], 'pAdd u400000 I')
arity = {op: len(args) for op, (args, _) in defs.items()}
arity.update(ms=1, Tb0=1, Tb1=1, pAdd=2, pMul=2, x_len=1, x_seq=1, x_at=2, paLT=2)
infix = {'=', '/\\', '\\/'}

def parse(text, env):
    tokens = iter(re.findall(r'\w+|/\\|\\/|[()=]', text))
    def atom(t):
        if t == '(':
            return expr(next(tokens), ')')
        if t in env:
            return env[t]
        return (t, *(atom(next(tokens)) for _ in range(arity.get(t, 0))))
    def expr(t, stop):
        a = atom(t); t = next(tokens, None)
        if t == '=':
            a = ('=', a, atom(next(tokens))); t = next(tokens, None)
        if t in infix:
            return (t, a, expr(next(tokens), stop))
        assert t == stop
        return a
    return expr(next(tokens), None)

@cache
def render(t):
    op, *args = t
    if op in infix:
        return f'({render(args[0])} {op} {render(args[1])})'
    return '(' + ' '.join([op, *map(render, args)]) + ')' if args else op

@cache
def product(a, b):
    if not b:
        return f'(Tmul0 {proof.guard(a)})'
    # All multipliers in the reader are powers of two. Double the result
    # of the immediately smaller multiplier; no general multiplication tactic.
    if a == 1:
        return f'(Teqtr (Tmuleq1 Tb10) (Tmul11 {proof.guard(b)}))'
    assert a % 2 == 0
    g, h = proof.guard(a//2), proof.guard(b)
    return f'(Teqtr (Taddmul {g} {g} {h}) (Tb0eq {product(a//2,b)}))'

@cache
def evaluate(t):
    """Return value and private theorem: original expression = binary normal form."""
    op, *args = t
    v = True
    if op in defs:
        names, body = defs[op]
        v, p = evaluate(parse(body, dict(zip(names, args, strict=True))))
    elif op == 'mz' or re.fullmatch(r'u[0-9a-f]+', op):
        v = 0 if op == 'mz' else int(op[1:], 16); p = 'mEqId'
    elif op == 'x_seq':
        p = f'(x_seqView {seq})'
    elif op == 'x_len':
        v = len(IMAGE); p = f'(x_seqLength {seq})'
    elif op == 'x_at':
        i, j = evaluate(args[1]); v = IMAGE[i]
        read = f'(fxRead {seq} {proof.guard(i)} {proof.guard(v)} {proof.hit(tree,i)})'
        p = f'(Teqtr (x_atCong {j}) {read})'
    elif op in ('Tb0','Tb1','ms'):
        a,h = evaluate(args[0]); v = a+1 if op=='ms' else 2*a+int(op[-1]);
        p = f'({op}eq {h})' if op!='ms' else f'(Teqtr (Tsuceq {h}) {proof.proof(succ(build_succ(a),a))})'
    elif op == '\\/':
        p = f'(orl {evaluate(args[0])[1]})'
    else:
        (a,h),(b,j) = map(evaluate,args)
        if op == 'pAdd':
            v = a+b; p = f'(fxPlus {h} {j} {proof.plus(a,b)})'
        elif op == 'pMul':
            v = a*b; p = f'(fxTimes {h} {j} {product(a,b)})'
        elif op == 'paLT':
            assert a < b; p = f'(fxLt {h} {j} {proof.less(a,b)})'
        elif op == '=':
            assert a == b; p = f'(Teqtr {h} (Teqcom {j}))'
        elif op == '/\\':
            p = f'(iani {h} {j})'
        else:
            raise ValueError(op)
    goal = render(t) if v is True else f'{render(t)} = {num(v)}'
    return v,save(f'fxE{len(proof.lines)}',goal,p)

for name, text in exports.items():
    _, body = evaluate(parse(text, {}))
    proof.lines.append(f"pub theorem {name}: $ {text} $ = '{body};")
for name, goal in [('fxNextFits', 'paLT (ms x_elf78) (x_len x_fixture)'),
                   ('fxEscapeFits', 'paLT x_elfF u100'), ('fxSysFits', 'paLT (Tb1 u2) u100'),
                   ('fxZeroLtRdi', 'paLT mz (Tb1 (Tb1 u1))'),
                   ('fxExitFits', 'paLT (Tb0 (Tb0 x_elfF)) u10000000000000000')]:
    save(name, goal, evaluate(parse(goal, {}))[1])
print('\n'.join(['import "helpers.mm1";', definition, *proof.lines]))
