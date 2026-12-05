import re
W='/home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2/'
def stmts(p):
    t=open(p).read(); out={}
    for m in re.finditer(r'(?m)^(?:pub )?(?:theorem|axiom) (\w+)', t):
        i=m.end(); j=t.index('$',i); k=t.index('$',j+1)
        out[m.group(1)]=' '.join(t[i:k+1].split())
    return out
a=stmts(W+'bk/flow.mm1'); b=stmts(W+'wip/P0/P0b/bk/flow.mm1')
bad=0
for n in a:
    if n not in b: print('MISSING',n); bad=1
    elif a[n]!=b[n]: print('DIFF',n); bad=1
t=open(W+'wip/P0/P0b/bk/flow.mm1').read()
print('stmts ok' if not bad else 'STMT MISMATCH', 'axioms:', len(re.findall(r'(?m)^axiom ',t)), 'sorry:', t.count('sorry'))
