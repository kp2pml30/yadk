"""Assemble set-natural, shared-witness generic arithmetic checksums."""
import argparse
import os
from pathlib import Path
from checksum import HERE, corpus, known, num, th

class Out:
    pass

def conjoin(terms):
    out=terms[0]
    for t in terms[1:]: out=f'(iani {out} {t})'
    return out

def operands(op,a,b,width=64):
    M=1<<width;t=a+b if op=='add' else a*b;q,r=divmod(t,M)
    return a,b,M,q,q*M,r,t

def final_goal(op,values,wrong=False):
    xs=[f'({num(v)})' for v in values]; tag='P' if op=='add' else 'T'
    if wrong: xs[5]=f'(w0 {xs[5]})'
    return f'cert{tag} '+ ' '.join(xs)

def wrap(d,op,pairs,width=64):
    e=Out(); cert=os.path.relpath(HERE/'realize',d)
    e.s=['import "o.mm0";',f'import "{cert}.mm0";'];e.p=[v.replace('.mm0','.mm1') for v in e.s]
    for index,(a,b) in enumerate(pairs):
        k=str(index); tag='P' if op=='add' else 'T'; head='genericAdd' if op=='add' else 'genericMul';vs=operands(op,a,b,width)
        bound='strict'+k;e.p.append(f"theorem {bound}: $ boundRM ({num(vs[5])}) ({num(vs[2])}) $ = (fresh '(!! ax_gen r @ !! ax_gen m @ !! residueBound{k} r));")
        arithmetic=f'(certify{tag} {conjoin([head+k,"genericMulQ"+k,"genericAddR"+k,bound])})'
        certified=th(e,'agreed'+k,'',final_goal(op,vs),arithmetic)
        goal='('+final_goal(op,vs).replace('cert'+tag,'actual'+tag,1)+') /\\ ('+final_goal(op,vs)+')'
        nat=' '.join(known('nat',v,'mNZZero') for v in vs)
        th(e,'wordResult'+k,'',goal,f'(iani (materialize{tag} {nat} {certified}) {certified})',True)
    for ext,lines in [('mm0',e.s),('mm1',e.p)]: (d/f'final.{ext}').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('op');p.add_argument('n',type=int);p.add_argument('family',nargs='?',default='dense');a=p.parse_args();wrap(a.out,a.op,corpus(a.n,a.family))
