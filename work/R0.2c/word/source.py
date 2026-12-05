"""Read the restricted proof language in R0.3 dense-bit MM1 exports."""
import re
from functools import cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parents[1]/'R0.3/word'

def expr(text):
    stack=[]
    for tok in re.findall(r'\(|\)|[^\s()]+',text):
        if tok=='(': stack.append([])
        elif tok==')':
            item=tuple(stack.pop())
            if stack: stack[-1].append(item)
            else: return item
        else: stack[-1].append(tok)
    raise ValueError('unclosed expression')

def number(text):
    digits=re.findall(r'b([01])',text)
    if not re.fullmatch(r'(?:b[01]\s+\(?)*0\)*',text.strip()): raise ValueError(text)
    return int(''.join(reversed(digits)) or '0',2)

def load(op,n):
    sign='+' if op=='add' else '*'; rows=[]
    for line in (SOURCE/f'dense-{op}-bit-{n}.mm1').read_text().splitlines():
        if not line.startswith('pub theorem word'): continue
        goal,proof=line.split(" $ = '"); left,rest=goal.split(': $ (')[1].split(f' {sign} '); right,rest=rest.split(') % '); m,r=rest.split(' = ')
        rows.append((*map(number,(left,right,m,r)),expr(proof[:-1])))
    if len(rows)!=n: raise ValueError('missing word')
    return rows

@cache
def num(n): return ('z',) if not n else (f'b{n%2}',num(n//2))

def node(p,tag,*args,n=0):
    """Require exactly the source application expected; retain its theorem label."""
    if isinstance(p,str): p=(p,)
    if p[0]!=tag or len(p)!=n+1: raise ValueError(f'expected {tag}/{n}, got {p[0]}/{len(p)-1}')
    return p[0],args

def succ(p,a):
    if not a:
        return (*node(p,'eqcom',n=1),node(p[1],'b10'))
    if a%2==0: return node(p,'sucb0',num(a//2))
    return (*node(p,'eqtr',n=2),node(p[1],'sucb1',num(a//2)),(*node(p[2],'b0eq',n=1),succ(p[2][1],a//2)))

def add(p,a,b):
    if not a or not b: return node(p,'add01' if not a else 'add0',num(b or a))
    i,j=a%2,b%2; h=a//2+b//2; branch=p[2][1];
    root=node(p,'eqtr',n=2); step=node(p[1],f'addb{i}{j}',num(a//2),num(b//2)); cong=node(p[2],f'b{i^j}eq',n=1)
    if i and j:
        inner=(*node(branch,'eqtr',n=2),(*node(branch[1],'suceq',n=1),add(branch[1][1],a//2,b//2)),succ(branch[2],h))
    else: inner=add(branch,a//2,b//2)
    return (*root,step,(*cong,inner))

def mul(p,a,b):
    if not a or not b: return node(p,'mul01' if not a else 'mul0',num(b if not a else a))
    u=a*(b//2); guards=(num(a),num(b//2),num(u))
    if b%2==0: return (*node(p,'wEven',*guards,n=1),mul(p[1],a,b//2))
    q=p[2]; s=add(q,2*u,a) if u else (*node(q,'eqtr',n=2),(*node(q[1],'addeq1',num(a),n=1),node(q[1][1],'b00')),node(q[2],'add01',num(a)))
    return (*node(p,'wOdd',*guards,num(a*b),n=2),mul(p[1],a,b//2),s)

def arithmetic(op,row):
    a,b,m,r,p=row;t=a+b if op=='add' else a*b;q=t//m
    if m!=1<<64 or r!=t%m: raise ValueError('unexpected modulus or residue')
    node(p,'wWrap',n=4)
    raw=(add if op=='add' else mul)(p[1],a,b); d=p[2]
    decomp=(*node(d,'eqtr',n=2),(*node(d[1],'addeq1',num(r),n=1),mul(d[1][1],q,m)),add(d[2],q*m,r))
    return raw,decomp
