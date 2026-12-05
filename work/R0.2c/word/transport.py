"""Specialize source binary arithmetic proof trees to indexed successor actions."""
import argparse
import os
import sys
from functools import cache
from pathlib import Path
sys.dont_write_bytecode=True
from source import HERE, load, arithmetic
GEN=HERE.parents[1]/'R0.2b/word/ordinal/generic'
sys.path.insert(0,str(GEN)); sys.path.insert(0,str(GEN.parent))
from checksum import Emit, bits, known, num, th, basis, use, add_bound_basis, add_bound
from ordgen import app, lift, tr, nest
from wrap import conjoin, operands, final_goal

class Transport(Emit):
    def __init__(self,d):
        super().__init__(d,64)
        lib=os.path.relpath(GEN/'realize',d)
        self.s=[f'import "{lib}.mm0";']; self.p=[f'import "{lib}.mm1";']
        for i in range(129):
            g=f'w{i-1}';f=f'w{i}'
            self.df(f,nest([g,g]) if i else 'ms x',True)
            self.congr(f,lift(g,lift(g,'h')) if i else '(mSuccEq h)')
        basis(self); add_bound_basis(self,d)

    @cache
    def swap(self,i,j):
        g=f'w{j-1}'
        prev=self.swap(i,j-1) if j>i+1 else None
        p=tr(use(prev,app(g)),lift(g,use(prev))) if prev else 'mEqId'
        return self.eq(f's{i}z{j}',nest([f'w{i}',f'w{j}']),nest([f'w{j}',f'w{i}']),p)

    @cache
    def comm(self,t,u):
        if len(t)==len(u)==1: return self.swap(t[0],u[0])
        return super().comm(t,u)

    def f(self,a,k=0): return self.block(bits(a<<k))

    def carry(self,p,a,k):
        tag=p[0]
        if tag=='eqcom': body='mEqId'
        elif tag=='sucb0': body='mEqId'
        elif tag=='eqtr': body=tr('mEqId',use(self.carry(p[3][2],a//2,k+1)))
        else: raise ValueError(tag)
        return self.eq(self.name('sc'),nest([self.f(a,k),f'w{k}']),app(self.f(a+1,k)),body)

    def plus(self,p,a,b,k,rev):
        l,r=(b,a) if rev else (a,b); sharp=lambda t:self.f(t,k); w=f'w{k}'
        if p[0] in ('add01','add0'): proof='mEqId'
        else:
            hi=l//2*2; hj=r//2*2; i=l%2; j=r%2
            child=p[3][2]; sub=child[2][2] if i and j else child
            normal=self.plus(sub,a//2,b//2,k+1,rev)
            proof=use(normal,nest([w]*(i+j)))
            if i and j: proof=tr(proof,use(self.carry(child[3],(hi+hj)//2,k+1)))
            if i and hj:
                comm=use(self.comm((k,),bits(hj<<k)),app(w) if j else 'x')
                proof=tr(lift(sharp(hi),comm),proof)
        return self.eq(self.name('pa'),nest([sharp(l),sharp(r)]),app(sharp(a+b)),proof)

    def relational_add(self,p,a,b,k):
        norm=self.plus(p,a,b,0,True)
        raw=known('plus',b,f"(ax_mp {known('nat',a,'mNZZero')} liftZero)")
        return th(self,'genericAdd'+k,'',f'liftPlus ({num(a)}) ({num(b)}) ({num(a+b)})',f'(ax_mp {raw} (liftCong {use(norm,"mz")}))')

    def prod(self,p,a,b,k):
        # At offset k, recurse on b with operators scaled by 2^k.
        if not b or not a: return '',self.eq(self.name('pm'),'x','x','mEqId')
        h=b//2; f,pr=self.prod(p[2],a,h,k+1)
        if b%2:
            g=self.f(a,k); lhs=self.name('pr'); self.df(lhs,nest([f,g])); self.congr(lhs,lift(f,lift(g,'h')))
            step=use(pr,app(g))
            if h: step=tr(step,use(self.plus(p[3],2*h*a,a,k,False)))
        else: lhs=f;step=use(pr)
        return lhs,self.eq(self.name('pm'),app(lhs),app(self.f(a*b,k)),step)

    def relational_mul(self,p,a,b,k):
        f,pr=self.prod(p,a,b,0)
        nat=known('nat',a,'mNZZero'); current=f'(ax_mp {nat} prodZero)'
        for i in range(b.bit_length()):
            fn=self.f(a,i); goal=f'liftTimes ({num(a)}) B C -> liftTimes ({num(a)}) (w{i} B) ({app(fn,"C")})'; name='times'+k+'z'+str(i)
            if not i:
                move='rZero'
                for j in reversed(bits(a)): move=f'(Lsyl run{j} {move})'
                th(self,'move'+k,'(u: set) (C: class)',f'u = C -> runP u ({num(a)}) ({app(fn,"C")})',move)
                self.p.append(f"theorem {name} (B C: class): $ {goal} $ = (fresh '(!! prodNext u move{k}));")
            else:
                old='times'+k+'z'+str(i-1);d=bits(a<<(i-1)); norm=use(self.add(d,d),'C'); th(self,name,'(B C: class)',goal,f'(Lsyl (prodCong {norm}) (Lsyl {old} {old}))')
        current=known('times'+k+'z',b,current)
        return th(self,'genericMul'+k,'',f'liftTimes ({num(a)}) ({num(b)}) ({num(a*b)})',f'(ax_mp {current} (prodCong {use(pr,"mz")}))')

def generate(d,op,rows):
    e=Transport(d)
    for idx,row in enumerate(rows):
        a,b,m,r,_=row;k=str(idx);raw,decomp=arithmetic(op,row);vs=operands(op,a,b);q=vs[3];tag='P' if op=='add' else 'T'
        ra=(e.relational_add if op=='add' else e.relational_mul)(raw,a,b,k)
        # R0.2b certifies M*Q, whereas PA multiplies Q*M. Establish M*Q
        # independently; the source Q*M proof is checked too, not assumed symmetric.
        from checksum import mul as native_mul
        e.relational_mul(decomp[2][2],q,m,'SrcQ'+k)
        native_mul(e,m,q,'Q'+k)
        rem=e.relational_add(decomp[3],q*m,r,'R'+k)
        add_bound(e,'residueBound'+k,r); strict='strict'+k
        e.p.append(f"theorem {strict}: $ boundRM ({num(r)}) ({num(m)}) $ = (fresh '(!! ax_gen r @ !! ax_gen m @ !! residueBound{k} r));")
        cert=th(e,'agreed'+k,'',final_goal(op,vs),f'(certify{tag} {conjoin([ra,"genericMulQ"+k,rem,strict])})')
        goal='('+final_goal(op,vs).replace('cert'+tag,'actual'+tag,1)+') /\\ ('+final_goal(op,vs)+')'; nat=' '.join(known('nat',v,'mNZZero') for v in vs)
        th(e,'wordResult'+k,'',goal,f'(iani (materialize{tag} {nat} {cert}) {cert})',True)
    for ext,lines in [('mm0',e.s),('mm1',e.p)]: (d/f'word.{ext}').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('case',choices=['add1','mul1','add8','mul8','base']);ap.add_argument('--wrong',action='store_true');a=ap.parse_args();d=HERE/a.case
    op=a.case[:3];rows=[] if a.case=='base' else load(op,int(a.case[3:]))
    if a.wrong:
        raw=(d/'flat.mm0').read_text();head,tail=raw.rsplit('theorem ',1); vs=operands(op,*rows[-1][:2]); old=final_goal(op,vs);assert old in tail
        (d/'wrong.mm0').write_text(head+'theorem '+tail.replace(old,final_goal(op,vs,True),1))
    else: generate(d,op,rows)
