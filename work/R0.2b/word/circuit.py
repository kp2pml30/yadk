"""Emit a concrete acyclic word circuit. Only operand pins contain input literals."""
from pathlib import Path
from os.path import relpath
from word import HERE, HELPERS, both, either, cases, iff, atom, rule, call, conj, lit, bits


def emit(directory, op, pairs, width=64):
    assert op in ('add', 'mul') and width >= 1
    directory.mkdir(parents=True, exist_ok=True)
    specs = ['def wZero: wff = $ ~T. $;',
             'def wCarryIn (a b c: wff): wff = $ (a /\\ b) \\/ ((a \\/ b) /\\ c) $;',
             'def wParity (a b c: wff): wff = $ (a <-> b) <-> c $;']
    impl = specs.copy() + [HELPERS]
    impl.extend(cases('wC', 'abc', either(both('a','b'), both(either('a','b'),'c')), 'wCarryIn a b c'))
    impl.extend(cases('wP', 'abc', iff(iff('a','b'),'c'), 'wParity a b c'))
    impl.extend(cases('wM', 'ab', both('a','b'), 'a /\\ b'))
    for i,(x,y) in enumerate(pairs):
        def define(name, value):
            definition = f'def {name}: wff = $ {value} $;'
            specs.append(definition); impl.append(definition)

        def pins(pin, value):
            result = []
            for j,v in enumerate(bits(value,width)):
                name = f'w{i}{pin}{j}'; define(name, lit(v))
                result.append((name, atom(v)))
            return result

        a,b = pins('X', x),pins('Y', y)
        zero = ('wZero', atom(0))

        def gate(name, primitive, x, y, c):
            a,p = x; b,q = y; carry,h = c
            define(name, f'{primitive} {a} {b} {carry}')
            if primitive=='wParity':
                v = p[0]^q[0]^h[0]; tag='wP'
            else:
                v = (p[0]&q[0])|((p[0]|q[0])&h[0]); tag='wC'
            proof=rule(tag,p,q,h)
            lemma='fact'+name
            impl.append(f'theorem {lemma}: $ {"" if v else "~"}{name} $ = \u0027{proof};')
            return name,(v,lemma)

        # A dense alphabet shares low-nibble trie branches in the stock C parser.
        lane = list('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789') + ['Aa','Ab']
        def stage(row, lo, prev, inc):
            carry=zero; result=prev[:lo]
            for j in range(lo,width):
                left=prev[j]; right=inc[j-lo]
                result.append(gate(f'w{i}S{row}b{lane[j]}', 'wParity', left, right, carry))
                if j+1<width:
                    carry=gate(f'w{i}C{row}b{lane[j]}', 'wCarryIn', left, right, carry)
            return result

        if op=='add':
            output=stage(0,0,a,b); expected=x+y
        else:
            output=[zero]*width
            for j,(select,hs) in enumerate(b):
                inc=[(f'({wire} /\\ {select})',(h[0]&hs[0],rule('wM',h,hs))) for wire,h in a[:width-j]]
                output=stage(j,j,output,inc)
            expected=x*y
        assert bits(expected,width)==[p[0] for _,p in output]
        terminals=[]; proofs=[]
        for j,(wire,(v,pr)) in enumerate(output):
            name=f'w{i}Out{j}'; define(name,wire)
            terminals.append(('' if v else '~')+name); proofs.append(pr)
        goal=conj(terminals,lambda l,r:'('+l+' /\\ '+r+')')
        proof=conj(proofs,lambda l,r:call('wBoth',l,r)); stmt=f'theorem wResult{i}: $ {goal} $'
        specs.append(stmt+';'); impl.append('pub '+stmt+" = '"+proof+';')
    for ext,lines in [('mm0',specs),('mm1',impl)]:
        basis=relpath(HERE.parent/'basis'/f'set.{ext}',directory)
        (directory/f'circuit.{ext}').write_text(f'import "{basis}";\n'+'\n'.join(lines)+'\n')
