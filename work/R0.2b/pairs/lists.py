"""Specialize the finite-carrier closure derivation to octet-cons edges."""
import os
import re
import sys
from pathlib import Path

W = Path(__file__).resolve().parents[1]
EDGE = 'def listEdge (a b .h: set): wff = $ E. h octetCons h a b $;'
CLOSED = r'''def listInd (P: class) (.z .a .b: set): wff = $ (A. z (zEmpty z -> z ec. P)) /\
  A. a A. b (a ec. P -> listEdge a b -> b ec. P) $;'''


def generate(dest):
    dest.mkdir(exist_ok=False)
    src = (W / 'library/finite.mm1').read_text()
    names = {name: 'list_' + name for name in re.findall(r'\b(?:def|theorem) (\w+)', src)}
    names.update(finiteNat='octetList', finiteZero='listNil', finiteStep='listPrepend',
                 finiteInduction='listInduction', zSucc='listEdge', zIndC='listInd',
                 indCBase='listICBase', indCStep='listICStep')
    for ext in ('mm0', 'mm1'):
        dirs = ['library/induction', 'pairs/insert', 'octets/octets']
        lines = [f'import "{os.path.relpath(W / p, dest)}.{ext}";' for p in dirs]
        lines += [EDGE, CLOSED]
        if ext == 'mm1':
            lines += ["theorem listICBase {z: set} (P: class): $ listInd P -> zEmpty z -> z ec. P $ = (fresh '(Lsyl (!! eal z) anl));",
                      "theorem listICStep {a b: set} (P: class): $ listInd P -> a ec. P -> listEdge a b -> b ec. P $ = (fresh '(Lsyl (!! eal b) @ Lsyl (!! eal a) anr));"]
        src = (W / ('library/finite.' + ext)).read_text().split('def locallyInd', 1)[1]
        lines.append(re.sub(r'\b\w+\b', lambda m: names.get(m[0], m[0]), 'def locallyInd' + src))
        if ext == 'mm1':
            lines += [
                "theorem upArg (x y a u: set): $ x =s y -> (upair x a u <-> upair y a u) $ = '(!! aleqd i @ bieq2d @ oreq1d eqeq2);",
                "theorem upBoth (x y u: set): $ x =s y -> (upair x x u <-> upair y y u) $ = '(!! aleqd i @ bieq2d @ bitrd (oreq1d eqeq2) (oreq2d eqeq2));",
                "theorem opArg (x y a u: set): $ x =s y -> (zOp x a u <-> zOp y a u) $ = '(!! exeqd s @ !! exeqd t @ aneq1d @ aneqd upBoth upArg);",
                "theorem byteArg (x y: set): $ x =s y -> (octet x <-> octet y) $ = '(!! exeqd m @ aneq2d elemEq);",
                "theorem edgeI (h t l: set): $ octetCons h t l -> listEdge t l $ = '(!! put j @ bi2d @ aneqd byteArg opArg);"]
        for name, args, goal, proof in [
            ('listCons', '{t l: set} (h: set t l)', 'octetList t -> octetCons h t l -> octetList l', '(syl5 edgeI listPrepend)'),
            ('nilConsExists', '{l: set}', 'E. l (oneZero l /\\ octetList l)',
             '(!! eximi l (iand Lid (!! eex e @ sylc listCons (Lsyl listNil anl) anr)) (!! oneZeroExists l))')]:
            stmt = f'theorem {name} {args}: $ {goal} $'
            lines.append(stmt + ';' if ext == 'mm0' else 'pub ' + stmt + " = '" + proof + ';')
        (dest / ('lists.' + ext)).write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    generate(Path(sys.argv[1]).resolve())
