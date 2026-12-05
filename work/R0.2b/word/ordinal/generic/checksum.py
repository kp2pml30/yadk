"""Generate closed checksums involving the independently defined set operations."""
import argparse
import os
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from ordgen import Emit, app, bits, corpus, nest, use
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parents[2]/'library'))
from bounds import add_bound_basis, add_bound

def num(v,x='mz'):
    return nest([f'w{i}' for i in bits(v)],x)

def th(e,name,args,goal,proof,public=False):
    stmt=f'theorem {name} {args}: $ {goal} $'; e.p.append(('pub ' if public else '')+stmt+" = '"+proof+';')
    if public: e.s.append(stmt+';')
    return name

def basis(e):
    for i in range(2*e.w):
        for stem,start,l,r in [('nat','mNZSucc','mNZ X',f'mNZ (w{i} X)'),('plus','liftNext','liftPlus A B C',f'liftPlus A (w{i} B) (w{i} C)'),('run','rNext','runP u B C',f'runP u (w{i} B) (w{i} C)')]:
            args={'nat':'(X: class)','plus':'(A B C: class)','run':'(u: set) (B C: class)'}[stem]
            th(e,stem+str(i),args,l+' -> '+r,start if not i else f'(Lsyl {stem}{i-1} {stem}{i-1})')

def known(stem,v,proof):
    for i in reversed(bits(v)): proof=f'(ax_mp {proof} {stem}{i})'
    return proof

def add(e,a,b,k):
    # zPlus recurs on its second argument.
    proof=known('plus',b,f"(ax_mp {known('nat',a,'mNZZero')} liftZero)")
    norm=use(e.add(bits(b),bits(a)),'mz')
    th(e,'genericAdd'+str(k),'',f'liftPlus ({num(a)}) ({num(b)}) ({num(a+b)})',f'(ax_mp {proof} (liftCong {norm}))',True)

def mul(e,a,b,k):
    e.pair(k,'mul',b,a)
    for i in range(b.bit_length()):
        prefix=f'prod{k}z'; f=f'p{k}z{i}'
        if not i:
            proof='rZero'
            for j in reversed(bits(a)): proof=f'(Lsyl run{j} {proof})'
            if not a:
                th(e,'zeroId'+k,'(C: class)',f'C = {f} C',f'(:verb (:conv (wceq C ({f} C)) (wceq C (:unfold {f} (C) () C)) (mEqId C)))')
                proof=f'(Lsyl (rCong (! zeroId{k} $C$)) rZero)'
            out=num(a,'C') if a else f'{f} C'
            th(e,'move'+k,'(u: set) (C: class)',f'u = C -> runP u ({num(a)}) ({out})',proof)
            proof=f'(fresh \'(!! prodNext u move{k}))'
            stmt=f'theorem {prefix}0 (B C: class): $ liftTimes ({num(a)}) B C -> liftTimes ({num(a)}) (w0 B) ({f} C) $';e.p.append(stmt+' = '+proof+';')
        else:
            th(e,prefix+str(i),'(B C: class)',f'liftTimes ({num(a)}) B C -> liftTimes ({num(a)}) (w{i} B) ({f} C)',f'(Lsyl {prefix}{i-1} {prefix}{i-1})')
    proof=known(f'prod{k}z',b,f"(ax_mp {known('nat',a,'mNZZero')} prodZero)")
    th(e,'genericMul'+k,'',f'liftTimes ({num(a)}) ({num(b)}) ({num(a*b)})',f'(ax_mp {proof} (prodCong closed{k}))',True)

def generate(d,op,pairs,width=64):
    e=Emit(d,width); lib=os.path.relpath(HERE/'mult',d); e.s=[f'import "{lib}.mm0";'];e.p=[f'import "{lib}.mm1";'];e.base();basis(e);add_bound_basis(e,d)
    for index,(a,b) in enumerate(pairs):
        k=str(index); M=1<<width; t=a+b if op=='add' else a*b; q,r=divmod(t,M)
        (add if op=='add' else mul)(e,a,b,k)
        mul(e,M,q,'Q'+k); add(e,M*q,r,'R'+k); add_bound(e,'residueBound'+k,r)
    for ext,ls in [('mm0',e.s),('mm1',e.p)]: (d/f'o.{ext}').write_text('\n'.join(ls)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);p.add_argument('op');p.add_argument('n',type=int);p.add_argument('family',nargs='?',default='dense');a=p.parse_args();a.out.mkdir(exist_ok=True);generate(a.out,a.op,corpus(a.n,a.family))
