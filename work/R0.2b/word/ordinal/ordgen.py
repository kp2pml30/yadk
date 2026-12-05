"""Generate first-order MM1 certificates for compositions of successor powers."""
import argparse
import os
import random
from pathlib import Path
from functools import cache

HERE = Path(__file__).resolve().parent

def app(f, x='x'):
    return x if not f else f'{f} ({x})'

def bits(n):
    return tuple(i for i in reversed(range(n.bit_length())) if n >> i & 1)

def nest(fs, x='x'):
    for f in reversed(fs): x = app(f, x)
    return x

def use(name, x='x'):
    return f'(! {name} ${x}$)'

def tr(p,q): return f'(mEqTr {p} {q})'

def lift(f,p): return f'(c{f} {p})' if f else p

def mid(t):
    # Split on an aligned bit-position interval boundary, stable across rows.
    top, bottom = t[0], t[-1]
    return (top >> (top ^ bottom).bit_length() << (top ^ bottom).bit_length()) + (1 << ((top ^ bottom).bit_length()-1))

def split(t,m): return tuple(i for i in t if i >= m), tuple(i for i in t if i < m)

class Emit:
    def __init__(self,d,width):
        self.w = width
        base = os.path.relpath(HERE.parents[1]/'machine/core', d)
        self.s = [f'import "{base}.mm0";']; self.p = [f'import "{base}.mm1";']
        self.count = 0

    def name(self,prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def df(self,f,rhs,public=False):
        stmt = f'def {f} (x: class): class = $ {rhs} $;'
        if public: self.s.append(stmt)
        self.p.append(('' if public else 'local ') + stmt)

    def eq(self,n,l,r,p,public=False,args='(x: class)'):
        stmt=f'theorem {n} {args}: $ {l} = {r} $'
        if public: self.s.append(stmt+';')
        self.p.append(('pub ' if public else '') + stmt + " = '" + p + ';')
        return n

    def congr(self,f,p):
        self.eq('c'+f,app(f,'x'),app(f,'y'),p,args='(x y: class) (h: $ x = y $)')

    def base(self):
        for i in range(2*self.w):
            f=f'w{i}'; g=f'w{i-1}'
            self.df(f,nest([g,g]) if i else 'ms x',True)
            self.congr(f,lift(g,lift(g,'h')) if i else '(mSuccEq h)')
        for i in range(2*self.w):
            for j in range(i+1,2*self.w):
                a,b,g=f'w{i}',f'w{j}',f'w{j-1}'
                p='mEqId' if j==i+1 else tr(use(f's{i}z{j-1}',app(g)),lift(g,use(f's{i}z{j-1}')))
                self.eq(f's{i}z{j}',nest([a,b]),nest([b,a]),p)

    @cache
    def block(self,t):
        if not t: return ''
        if len(t)==1: return f'w{t[0]}'
        a,b=map(self.block,split(t,mid(t))); f=self.name('v')
        self.df(f,nest([a,b])); self.congr(f,lift(a,lift(b,'h')))
        return f

    @cache
    def comm(self,t,u):
        # All entries of t are strictly lower than all entries of u.
        if len(t)==len(u)==1: return f's{t[0]}z{u[0]}'
        f,g=self.block(t),self.block(u)
        if len(t)>=len(u):
            a,b=split(t,mid(t)); p=tr(lift(self.block(a),use(self.comm(b,u))),use(self.comm(a,u),app(self.block(b))))
        else:
            a,b=split(u,mid(u)); p=tr(use(self.comm(t,a),app(self.block(b))),lift(self.block(a),use(self.comm(t,b))))
        return self.eq(self.name('k'),nest([f,g]),nest([g,f]),p)

    @cache
    def add(self,t,u):
        n=sum(1<<i for i in t)+sum(1<<i for i in u)
        out=bits(n); f,g,h=map(self.block,(t,u,out))
        if not t or not u or (len(t)==len(u)==1 and t==u): p='mEqId'
        else:
            # Merge the lower interval first; its carry becomes another upper summand.
            m=mid(tuple(sorted(set(t+u),reverse=True)))
            a,b=split(t,m); c,d=split(u,m); A,B,C,D=map(self.block,(a,b,c,d))
            lo=sum(1<<i for i in b+d); carry=lo>>m; rem=bits(lo % (1<<m)); R=self.block(rem)
            chain=[]
            if b and c: chain.append(lift(A,use(self.comm(b,c),app(D))))
            if b and d: chain.append(lift(A,lift(C,use(self.add(b,d)))))
            low=app(self.block(bits(lo)))
            if a and c: chain.append(use(self.add(a,c),low))
            if carry:
                high=bits(sum(1<<i for i in a+c)); chain.append(use(self.add(high,(m,)),app(R)))
            p=chain.pop() if chain else 'mEqId'
            while chain: p=tr(chain.pop(),p)
        return self.eq(self.name('n'),nest([f,g]),app(h),p)

    def pair(self,k,op,a,b):
        raw=lambda t: [f'w{i}' for i in bits(t)]
        if op=='add':
            lhs=nest(raw(a)+raw(b)); proof=use(self.add(bits(a),bits(b))); n=a+b
        else:
            ps=[]; sums=[]
            for i in range(a.bit_length()):
                f=f'p{k}z{i}'; p0=ps[-1] if i else None
                self.df(f,nest([p0,p0]) if i else nest(raw(b)),True)
                h=self.block(bits(b<<i)); p='mEqId'
                if not i and not b:
                    p=f'(:verb (:conv (wceq ({f} x) x) (wceq (:unfold {f} (x) () x) x) (mEqId x)))'
                if i:
                    prev=self.block(bits(b<<(i-1))); old=sums[-1]
                    p=tr(use(old,app(p0)),tr(lift(prev,use(old)),use(self.add(bits(b<<(i-1)),bits(b<<(i-1))))))
                ps.append(f); sums.append(self.eq(self.name('d'),app(f),app(h),p))
            total=0; seq=[]; old=None
            for i in reversed(bits(a)):
                term=b<<i; p=use(sums[i],nest(seq)); f=self.block(bits(term))
                if old: p=tr(p,lift(f,use(old)))
                p=tr(p,use(self.add(bits(term),bits(total)))); total+=term; seq.insert(0,ps[i]); old=self.eq(self.name('e'),nest(seq),app(self.block(bits(total))),p)
            lhs=nest(seq); n=a*b; proof=use(old) if old else 'mEqId'
        q,r=divmod(n,1<<self.w); rhs=nest([f'w{i+self.w}' for i in bits(q)]+raw(r))
        eq=self.eq(f'action{k}',lhs,rhs,proof,True)
        self.eq(f'closed{k}',lhs.replace('(x)','(mz)') if lhs!='x' else 'mz',rhs.replace('(x)','(mz)') if rhs!='x' else 'mz',use(eq,'mz'),True,args='')


def generate(d,op,pairs,width=64):
    e=Emit(d,width); e.base()
    for k,(a,b) in enumerate(pairs): e.pair(k,op,a,b)
    for ext,ls in [('mm0',e.s),('mm1',e.p)]: (d/f'o.{ext}').write_text('\n'.join(ls)+'\n')

def corpus(n, family='dense'):
    rng = random.Random(0xB164 if family=='minus1' else 0xC0FFEE64)
    return [(rng.getrandbits(63)|1<<63, (1<<64)-1 if family=='minus1' else rng.getrandbits(63)|1<<63) for _ in range(n)]

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('out',type=Path); ap.add_argument('op',choices=['add','mul']); ap.add_argument('count',type=int,choices=range(9)); ap.add_argument('family',nargs='?',choices=['dense','minus1'],default='dense'); a=ap.parse_args(); a.out.mkdir(exist_ok=True)
    generate(a.out,a.op,corpus(a.count,a.family))
