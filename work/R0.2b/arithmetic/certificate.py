"""Build witness-glue proof from the public lifted recursive arithmetic relations."""
from pathlib import Path
import sys


def make():
    spec, proof = [], []
    spec.append('import "../word/ordinal/generic/mult.mm0";\nimport "../arithmetic/transport.mm0";')
    proof.append(spec[0].replace('.mm0', '.mm1'))

    def df(s):
        for lines in spec, proof:
            lines.append('def ' + s + ';')

    def thm(s, p, public=False):
        if public:
            spec.append('theorem ' + s + ';')
        proof.append(('pub ' if public else '') + 'theorem ' + s + ' = ' + "(fresh '" + p + ');')

    thm('sameRep (x y: set) (A: class): $ x = A -> y = A -> x =s y $',
        '(exp @ Lsyl (bi1i mSetEq) @ !! iald i @ bitr4d (Lsyl (!! eal i) anl) (Lsyl (!! eal i) anr))')
    for op, obj, run, lift in [('P','zPlus','runP','liftPlus'), ('T','zTimes','runT','liftTimes')]:
        for pos, stmt in [('L',f'{obj} a n v <-> {obj} b n v'), ('M',f'{obj} n a v <-> {obj} n b v'), ('R',f'{obj} n v a <-> {obj} n v b')]:
            if op == 'P':
                body = {'L':'foldInit','M':'foldL','R':'foldR'}[pos]
            else:
                body = {'L':'tFirstArg','M':'!! exeqd e @ aneq2d foldL','R':'!! exeqd e @ aneq2d foldR'}[pos]
            thm(f'arg{op}{pos} (a b n v: set): $ a =s b -> ({stmt}) $', '(' + body + ')' if ' ' in body else body)
        thm(f'agree{op} (G: wff) (a b c x y z: set) (h: $ G -> {obj} a b c $) (l: $ G -> a =s x $) (m: $ G -> b =s y $) (r: $ G -> c =s z $): $ G -> {obj} x y z $',
            f'(mpbid (bitrd (bitrd (Lsyl arg{op}L l) (Lsyl arg{op}M m)) (Lsyl arg{op}R r)) h)')
        thm(f'transfer{op} (a x y z: set) (A B C: class): $ ((x = A /\\ y = B /\\ z = C) /\\ a = A) -> {run} a B C -> {obj} x y z $',
            f'(Lcom12 @ !! eex b @ !! eex c @ exp @ agree{op} anlr (sylc sameRep anrr (Lsyl an3l anr)) (sylc sameRep an3l (Lsyl anllr anr)) (sylc sameRep anllr (Lsyl anlr anr)))')
        thm(f'relate{op} (x y z: set) (A B C: class): $ {lift} A B C -> (x = A /\\ y = B /\\ z = C) -> {obj} x y z $',
            f'(!! eex a @ exp @ Lmpd anlr (Lsyl transfer{op} (iand anr anll)))')
    # Arbitrary representatives of a literal are interchangeable by extensionality.
    # Quantification is in the object language, not an English convention.
    def conj(xs):
        return '(' + ' /\\ '.join(xs) + ')'

    def proj(i,n):
        if n == 1: return 'Lid'
        if i == n-1: return 'anr'
        if i == 0 and n == 2: return 'anl'
        return '(anwl ' + proj(i,n-1) + ')'

    def several(ps):
        if len(ps) == 1: return ps[0]
        return '(iand ' + several(ps[:-1]) + ' ' + ps[-1] + ')'

    df('boundRM (R M: class) (.r .m: set): wff = $ A. r A. m ((r = R /\\ m = M) -> r es. m) $')
    thm('boundAt {r m: set} (R M: class): $ boundRM R M -> (r = R /\\ m = M) -> r es. m $', '(Lsyl (!! eal m) (!! eal r))')
    for op,obj,lift in [('P','zPlus','liftPlus'),('T','zTimes','liftTimes')]:
        vars = 'abmqurt'  # operands, modulus, quotient, quotient times modulus, residue, full result
        labels = vars.upper()
        rels = [f'{obj} a b t','zTimes m q u','zPlus u r t','r es. m']
        premises = [f'{lift} A B T','liftTimes M Q U','liftPlus U R T','boundRM R M']
        tags = [f'{v} = {l}' for v,l in zip(vars, labels)]
        triples = [('a','b','t'),('m','q','u'),('u','r','t'),('r','m')]
        use = ['relate'+op,'relateT','relateP','boundAt']
        bound = ' '.join('.'+v for v in vars)
        df(f'cert{op} ({" ".join(labels)}: class) ({bound}: set): wff = $ ' +
           ' '.join(f'A. {v}' for v in vars) + f' ({conj(tags)} -> {conj(rels)}) $')
        pv = [f'(sylc {lemma} (anwl {proj(i,4)}) (anwr {several([proj(vars.index(v),7) for v in vs])}))'
              for i,(lemma,vs) in enumerate(zip(use,triples))]
        thm(f'certify{op} ({" ".join(labels)}: class): $ {conj(premises)} -> cert{op} {" ".join(labels)} $',
            '(' + ' @ '.join([f'!! iald {v}' for v in vars]) + ' @ exp ' + several(pv) + ')', True)
    return spec, proof


if __name__ == '__main__':
    for lines, ext in zip(make(), ['mm0','mm1']):
        p = Path(sys.argv[1]) / ('certificate.' + ext)
        with p.open('x') as f:
            f.write('\n'.join(lines)+'\n')
