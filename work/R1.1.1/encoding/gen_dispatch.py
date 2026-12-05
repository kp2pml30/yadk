"""Emit the seven disjoint R2.3 tag cases, in wire order."""
from pathlib import Path

names = ['W', 'Num', 'Add', 'Sub', 'Lt', 'Zext', 'Byte']
tags = ['cz', 'c1', 'c2', 'c3', 'c4', 'c5', 'c6']
classes = ' '.join(names)
model = f'word_model {classes}'

def right(op, terms):
    result = terms[-1]
    for t in reversed(terms[:-1]):
        result = f'({op} {t} {result})'
    return result

arms = [f'word_arm {tag} {name} p' for tag, name in zip(tags, names)]
body = arms[-1]
for arm in reversed(arms[:-1]):
    body = f'{arm} \\/ ({body})'
out = ['import "encoding.mm1";', f'def word_model ({classes}:class) (.p:set): class = $ {{p | {body}}} $;',
       f'theorem word_modelMem ({classes}:class) (p:set): $ p ec. {model} <-> {body} $ =',
       f"  (fresh '(clabE {right('oreqd', ['word_armCong']*7)}));"]
for i, (tag, name) in enumerate(zip(tags, names)):
    cases = []
    for j in range(7):
        if j == i:
            cases.append('(bi1d word_armHit)')
        elif j > i:
            cases.append(f'(word_armMiss word_width{i}Ne{j})')
        else:
            cases.append(f'(word_armMiss (mt Teqcom word_width{j}Ne{i}))')
    intro = '(bi2d word_armHit)'
    if i < 6:
        intro = f'(syl6 orl {intro})'
    for _ in range(i):
        intro = f'(syl6 orr {intro})'
    out += [f'theorem word_readTag{i} ({classes} N:class) (n t:set):',
            f'  $ n = N -> (wR ({model}) (wKey {tag} N) t <-> yRun {name} n t) $ =',
            f"  (fresh '(!! eex a (exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid",
            f"    {right('eord', cases)} {intro}) (!! word_tag{i}Set a)));"]
    if i == 0:
        args, form, rhs, proof = 'x', 'N x', 'yRun W n x', 'word_readTag0'
    elif i == 1:
        args, form = 'x', 'N L x'
        rhs = 'E. l (l = L /\\ E. t (zOp l x t /\\ yRun Num n t))'
        proof = '!! rexeqd l @ !! rexeqd t word_readTag1'
    elif i in (2, 3, 6):
        args, form = 'a b c', 'N a b c'
        rhs = f'E. s (zOp b c s /\\ E. t (zOp a s t /\\ yRun {name} n t))'
        proof = f'!! rexeqd s @ !! rexeqd t word_readTag{i}'
    else:
        args, form = 'a b', ('U N a b' if i == 5 else 'N a b')
        rhs = f'E. t (zOp a b t /\\ yRun {name} n t)'
        proof = f'!! rexeqd t word_readTag{i}'
    extra = ' L' if i == 1 else ' U' if i == 5 else ''
    bound = '{l t:set} ' if i == 1 else '{s t:set} ' if i in (2,3,6) else '{t:set} ' if i in (4,5) else ''
    key = 'wKey U N' if i == 5 else 'N'
    out += [f'pub theorem word_read{name} {bound}({classes} N{extra}:class) (n {args}:set):',
            f"  $ n = {key} -> (w{name} ({model}) {form} <-> {rhs}) $ = (fresh '({proof}));"]
Path(__file__).with_name('dispatch.mm1').write_text('\n'.join(out)+'\n')
