import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'R0.2c/word'))
from guarded import Emit, build_add, build_succ
from source import add, succ


def num(n):
    return f'(Tb{n % 2} {num(n // 2)})' if n else 'mz'


@dataclass(frozen=True)
class Tree:
    data: bytes
    left: 'Tree | None' = None
    right: 'Tree | None' = None


def join(left, right):
    return Tree(left.data + right.data, left, right)


def balanced(data):
    if len(data) < 2:
        return Tree(data)
    k = len(data) // 2
    return join(balanced(data[:k]), balanced(data[k:]))


def depth(t):
    return 0 if t.left is None else 1 + max(depth(t.left), depth(t.right))


def term(t):
    if t.left is not None:
        return f'(bytes_cat {term(t.left)} {num(len(t.left.data))} {term(t.right)})'
    return f'(bytes_one {num(t.data[0])})' if t.data else 'bytes_empty'


class Proofs(Emit):
    def __init__(self, prefix):
        self.prefix = prefix
        self.lines = []
        self.guards = {0: 'pZeroNat'}

    def guard(self, n):
        if n not in self.guards:
            parent = self.guard(n // 2)
            name = f'{self.prefix}_nat{n}'
            self.lines.append(f"theorem {name}: $ pNat {num(n)} $ = '(gd{n%2} {parent});")
            self.guards[n] = name
        return self.guards[n]

    def plus(self, a, b):
        return self.proof(add(build_add(a, b), a, b))

    def less(self, a, b):
        d = b - a - 1
        step = self.proof(succ(build_succ(a), a))
        return f'(gLt {self.guard(d)} (Teqtr (Taddeq1 {step}) {self.plus(a+1,d)}))'

    def sequence(self, t):
        if t.left is not None:
            a, b = t.left, t.right
            # Name intermediate lengths: inference should not have to unfold the tree.
            return (f'(lit_seqLen {self.plus(len(a.data),len(b.data))} '
                    f'(bytes_catSeq {self.sequence(a)} {self.sequence(b)}))')
        if not t.data:
            return 'bytes_emptySeq'
        v = t.data[0]
        return f'(lit_seqLen (Teqcom Tb10) (bytes_oneSeqC {self.guard(v)} {self.less(v,256)}))'

    def hit(self, t, i):
        if not 0 <= i < len(t.data):
            raise IndexError(i)
        if t.left is None:
            return 'lit_hitOne'
        k = len(t.left.data)
        if i < k:
            return f'(lit_left {self.hit(t.left,i)})'
        return f'(lit_right {self.guard(i-k)} {self.plus(k,i-k)} {self.hit(t.right,i-k)})'


def module(prefix, trees, definitions, reads, changed=None, spec_import='../bytes/closure.mm0'):
    if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*', prefix):
        raise ValueError('invalid theorem prefix')
    spec = [f'import "{spec_import}";', '', *definitions, '']
    proof = ['import "../bytes/closure.mm1";', 'import "helpers.mm1";', *definitions]
    e = Proofs(prefix)

    def export(name, variables, hypotheses, goal, body, fresh=False):
        stmt = 'theorem ' + name
        if variables:
            stmt += ' ' + variables
        assumptions = ''.join(f'$ {expr} $ > ' for _, expr in hypotheses)
        spec.append(f'{stmt}: {assumptions}$ {goal} $;')
        args = ''.join(f' ({x}:$ {expr} $)' for x, expr in hypotheses)
        proof_term = f"(fresh '{body})" if fresh else f"'{body}"
        e.lines.append(f'pub {stmt}{args}: $ {goal} $ = {proof_term};')

    for name, t in trees.items():
        export(name+'_seq', '', [], f'bytes_seq {name} {num(len(t.data))}', e.sequence(t))
    for name, indexes in reads.items():
        t = trees[name]
        for i in indexes:
            export(f'{name}_at{i}', '(i b: set)', [('pi',f'i = {num(i)}'),('pv',f'b = {num(t.data[i])}')],
                   f'bytes_at {name} i b', f'(lit_readAt {e.hit(t,i)} pi pv)')
    if changed:
        name, i, old = changed
        v = trees[name].data[i]
        assert v < old
        all_bad = f'(!! lit_badAll x y {name}_seq {e.guard(v)} {e.hit(trees[name],i)} (lit_lessNe {e.guard(v)} {e.less(v,old)}))'
        export(name+'_not_old', '(i b: set)', [('pi', f'i = {num(i)}'), ('pv', f'b = {num(old)}')],
               f'~ bytes_at {name} i b', f'(!! lit_readBad x y {all_bad} pi pv)', fresh=True)
    return '\n'.join(spec)+'\n', '\n'.join(proof + e.lines)+'\n'


def literal(name, data, indexes=None):
    tree = balanced(data)
    indexes = list(dict.fromkeys((0, len(data)-1))) if indexes is None and data else indexes or []
    return module(name, {name: tree}, [f'def {name}: class = $ {term(tree)} $;'], {name: indexes})


def sample():
    trees = {f'lit_{name}': balanced(b) for name,b in [('hdr',b'\x7fE'),('code',b'\x90\xc3'),
             ('data',b'hello world\n'),('changed',b'Hello world\n')]}
    defs = [f'def {name}: class = $ {term(t)} $;' for name,t in trees.items()]
    trees['lit_prefix'] = join(trees['lit_hdr'], trees['lit_code'])
    trees['lit_image'] = join(trees['lit_prefix'], trees['lit_data'])
    defs += ['def lit_prefix: class = $ bytes_cat lit_hdr u2 lit_code $;',
             'def lit_image: class = $ bytes_cat lit_prefix u4 lit_data $;']
    return module('lit', trees, defs, {'lit_image':[0,1,2,3,4,15], 'lit_data':[0,11], 'lit_changed':[0]},
                  ('lit_changed',0,104), '../bytes/seq.mm0')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Emit MM0 source or checked MM1 proofs to stdout')
    parser.add_argument('--hex', help='arbitrary octets in hexadecimal; default: sample')
    parser.add_argument('--name', default='literal')
    parser.add_argument('--at', type=int, action='append', help='physical index (repeatable; default: endpoints)')
    parser.add_argument('--spec', action='store_true')
    args = parser.parse_args()
    pair = sample() if args.hex is None else literal(args.name, bytes.fromhex(args.hex), args.at)
    print(pair[0 if args.spec else 1], end='')
