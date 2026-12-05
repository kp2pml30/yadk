import re
import sys
from pathlib import Path

D = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(D.parent / 'signature'))
from signature import parse, translate


def generate():
    sig = D.parent / 'signature'
    rows = [parse(row) for row in re.findall(r'^info: (\((?:def|term) .+\))$', (sig/'capture.log').read_text(), re.M)]
    decls = translate(rows).splitlines()
    assert decls == [line for line in (sig/'all.mm1').read_text().splitlines() if line.startswith('def ')]
    defs = [row for row in rows if row[0] == 'def']
    args = {row[1]: row[2] for row in rows}
    output = []

    def theorem(stmt, proof):
        output.append(('theorem ' + stmt, proof))

    theorem('domVar (x: set): $ finiteNat x -> pNat x $', 'bNatCv')
    theorem('domOpen {x: set} (G: wff) (P: wff x) (h: $ G -> pAll x P $): $ (G /\\ finiteNat x) -> P $', '(imp @ Lsyl (!! eal x) h)')
    theorem('domClose {x: set} (G: wff) (P: wff x) (h: $ (G /\\ finiteNat x) -> P $): $ G -> pAll x P $', '(!! iald x @ exp h)')
    theorem('domBinderAdd {x: set} (G: wff) (V: class x) (h: $ G -> pAll x (pNat V) $): $ G -> pAll x (pNat (pAdd x V)) $', '(!! domClose x @ sylc pAddNat (Lsyl domVar anr) (!! domOpen x h))')

    for row, decl in zip(defs, decls, strict=True):
        _, n, formals, ret, _, dummies, body = row
        if ret[0] != 'nat':
            continue
        assert ret[1] == []
        target, lhs = decl[4:].split(': class = $')[0].strip().split(' ', 1) if ' ' in decl[4:].split(': class = $')[0].strip() else (decl.split()[1], '')
        lhs = re.sub(r'\{\.v\d+: set\}', '', lhs).strip()
        fields = ['(G: wff)', lhs]
        variables = {a[0]: f'v{i}' for i, a in enumerate(formals + dummies)}
        hyps = {}
        for i, a in enumerate(formals):
            if len(a) != 3 or a[1] != 'nat':
                continue
            prop = f'pNat v{i}'
            for dep in reversed(a[2]):
                prop = f'pAll {variables[dep]} ({prop})'
            fields.append(f'(h{i}: $ G -> {prop} $)')
            hyps[a[0]] = f'h{i}'

        def proof(e):
            if isinstance(e, str):
                return hyps[e]
            op, *values = e
            if op == 'the':
                return '(La1i pTheNat)'
            if op == 'd0':
                return '(La1i pZeroNat)'
            if op == 'suc':
                return f'(Lsyl pSuccNat {proof(values[0])})'
            if op in ('add', 'mul'):
                return f'(sylc p{op.title()}Nat {proof(values[0])} {proof(values[1])})'
            subproofs = []
            for f, v in zip(args[op], values, strict=True):
                if len(f) == 3 and f[1] == 'nat':
                    assert not f[2], (op, f)
                    subproofs.append(proof(v))
            return '(' + ' '.join(['dom_' + op, *subproofs]) + ')' if subproofs else 'dom_' + op

        app = ' '.join([target, *(variables[a[0]] for a in formals)])
        result = f'({app})' if formals else app
        theorem(f'dom_{n} ' + ' '.join(x for x in fields if x) + f': $ G -> pNat {result} $', proof(body))

    for ext in ('mm0', 'mm1'):
        parts = [f'import "../signature/all.{ext}";']
        for declaration, pf in output:
            parts.append(declaration + ';' if ext == 'mm0' else f"pub {declaration} = '{pf};")
        (D / f'domain.{ext}').write_text('\n'.join(parts) + '\n')


if __name__ == '__main__':
    generate()
