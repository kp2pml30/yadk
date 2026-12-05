"""Replay actual PA ground equality trees over the interpreted ring in ZF."""
import sys
from pathlib import Path
from functools import cache
from source import HERE, load, arithmetic, succ, add, num

@cache
def value(term): return 0 if term==('z',) else 2*value(term[1])+int(term[0][1])

def build_succ(a):
    if not a: return ('eqcom','b10')
    if not a%2: return 'sucb0'
    return ('eqtr','sucb1',('b0eq',build_succ(a//2)))

def build_add(a,b):
    if not a or not b: return 'add01' if not a else 'add0'
    i,j=a%2,b%2;p=build_add(a//2,b//2)
    if i and j: p=('eqtr',('suceq',p),build_succ(a//2+b//2))
    return ('eqtr',f'addb{i}{j}',(f'b{i^j}eq',p))

class Emit:
    def __init__(self):
        self.s=['import "../../transport/wordops.mm0";','import "../graph.mm0";']
        self.p=[v.replace('.mm0','.mm1') for v in self.s]; self.lits={0:'mz'}
        self.p.extend(["theorem gd0 (X:class) (h:$ pNat X $): $ pNat (Tb0 X) $ = '(pAddNat h h);", "theorem gd1 (X:class) (h:$ pNat X $): $ pNat (Tb1 X) $ = '(pSuccNat (gd0 h));"])

    def nat(self,n):
        if n not in self.lits:
            parent=self.nat(n//2); tag=f'u{n:x}';self.lits[n]=tag
            df=f'def {tag}: class = $ Tb{n%2} {parent} $;';self.p.append((n,df));self.s.append((n,df))
            self.p.append(f"theorem t{tag}: $ pNat {tag} $ = '(gd{n%2} {self.guard(n//2)});")
        return self.lits[n]

    def guard(self,n): return 'pZeroNat' if not n else 't'+self.nat(n)

    def proof(self,node):
        label,terms,*children=node
        args=[] if label=='addeq1' else [self.guard(value(t)) for t in terms]
        args.extend(self.proof(c) for c in children)
        name='T'+label
        return '('+' '.join([name,*args])+')' if args else name

    def word(self,op,row,k):
        a,b,m,r,_=row; v,p=arithmetic(op,row);t=a+b if op=='add' else a*b;q=t//m;d=m-r-1
        A,B,M,R,T,Q,D=map(self.nat,[a,b,m,r,t,q,d]);oper='pAdd' if op=='add' else 'pMul'
        def private(name,goal,proof):
            name+=str(k);self.p.append(f"theorem {name}: $ {goal} $ = '{proof};");return name
        raw=private('exact',f'{oper} {A} {B} = {T}',self.proof(v))
        dec=private('decomp',f'pAdd (pMul {Q} {M}) {R} = {T}',self.proof(p))
        # PA lt is le(suc r,m); supply an explicit difference, not the PA comparison proof.
        ss=private('succR',f'ms {R} = {self.nat(r+1)}',self.proof(succ(build_succ(r),r)))
        sumd=private('diff',f'pAdd {self.nat(r+1)} {D} = {M}',self.proof(add(build_add(r+1,d),r+1,d)))
        lt=private('strict',f'paLT {R} {M}',f'(gLt {self.guard(d)} (Teqtr (Taddeq1 {ss}) {sumd}))')
        stmt=f'theorem word{k}: $ paRem ({oper} {A} {B}) {M} {R} $'; self.p.append(f"pub {stmt} = '(gWrap {raw} {dec} {lt} {self.guard(q)});");self.s.append(stmt+';')
        for x in (a,b,m,r):
            while x: self.public.add(x); x//=2

    def lines(self,items,slim):
        # slim: only numerals reachable from a public statement are spec defs, the rest are local
        out=[]
        for it in items:
            if isinstance(it,str): out.append(it)
            elif not slim or it[0] in self.public: out.append(it[1])
            elif items is self.p: out.append('local '+it[1])
        return out

def generate(case,slim=False):
    e=Emit();e.public=set();d=HERE/(('slim-' if slim else 'guard-')+case);d.mkdir(exist_ok=True)
    if case!='base':
        for i,row in enumerate(load(case[:3],int(case[3:]))):e.word(case[:3],row,i)
    for ext,ls in [('mm0',e.s),('mm1',e.p)]: (d/f'word.{ext}').write_text('\n'.join(e.lines(ls,slim))+'\n')

if __name__=='__main__':generate(sys.argv[1],'--slim' in sys.argv[2:])
