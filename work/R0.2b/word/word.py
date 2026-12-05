"""Proof-producing, fixed-width, LSB-first Boolean tuple arithmetic."""
from pathlib import Path
from itertools import product
import random

HERE = Path(__file__).resolve().parent


def add_trace(a, b, n):
    c = out = 0
    for i in range(n):
        x, y = a >> i & 1, b >> i & 1
        out |= (x ^ y ^ c) << i
        c = (x & y) | ((x ^ y) & c)
    return out


def mul_trace(a, b, n):
    stages = [0]
    for i in reversed(range(n)):
        stages.append(add_trace(stages[-1] << 1, a if b >> i & 1 else 0, n))
    return stages


def corpus(family, count):
    rand = random.Random(0xB164 if family == 'minus1' else 0xC0FFEE64)
    num = lambda: rand.getrandbits(63) | (1 << 63)
    return [(num(), (1 << 64)-1 if family == 'minus1' else num()) for _ in range(count)]


def call(name, *args):
    return '(' + ' '.join((name, *args)) + ')'


def ib(a,b): return ('im',a,b)
def no(a): return ('not',a)
def both(a,b): return no(ib(a,no(b)))
def iff(a,b): return both(ib(a,b),ib(b,a))
def either(a,b): return ib(no(a),b)


def evalprop(expr, env):
    if isinstance(expr,str): return env[expr]
    p,h = evalprop(expr[1],env)
    if expr[0]=='not': return (not p, call('wDbl',h) if p else h)
    q,k = evalprop(expr[2],env)
    if q: return True,call('a1i',k)
    if not p: return True,call('wVac',h)
    return False,call('wImpNeg',h,k)


CARRY = either(both('a','b'),both(either('a','b'),no('z')))
SUM = iff('z',iff(iff('a','b'),'c'))


def cases(tag, args, expr, form):
    out=[]
    for vs in product((0,1), repeat=len(args)):
        env={a:(v,'h'+a) for a,v in zip(args,vs)}
        yes,pr=evalprop(expr,env)
        for a in args:
            if 'h'+a not in pr: pr=call('wKeep','h'+a,pr)
        hyp=' '.join(f'(h{a}: $ {"" if v else "~"}{a} $)' for a,v in zip(args,vs))
        out.append(f'theorem {tag}{"".join(map(str,vs))} ({" ".join(args)}: wff) {hyp}: $ {"" if yes else "~"}({form}) $ = \u0027{pr};')
    return out


def vec(p,n): return [f'{p}{i}' for i in range(n)]
def bits(x,n): return [x>>i&1 for i in range(n)]
def lit(v): return 'T.' if v else 'wZero'
def names(xs): return ' '.join(xs)
def app(s,*xs): return s+' '+names(xs)


def defs(n):
    ds=['def wZero: wff = $ ~T. $;',
        'def wCarry (a b z: wff): wff = $ (a /\\ b) \\/ ((a \\/ b) /\\ ~z) $;',
        'def wAdd1 (c a b z: wff): wff = $ z <-> ((a <-> b) <-> c) $;']
    k=2
    while k<=n:
        a,b,z=[vec(p,k) for p in 'abz']; h=k//2
        lower=app(f'wAdd{h}','c',*a[:h],*b[:h],*z[:h]); co=call('wCarry',a[h-1],b[h-1],z[h-1]); upper=app(f'wAdd{h}',co,*a[h:],*b[h:],*z[h:]); ds.append(f'def wAdd{k} (c {names(a+b+z)}: wff): wff = $ ({lower}) /\\ ({upper}) $;'); k*=2
    a,b,z=[vec(p,n) for p in 'abz']; row=app(f'wAdd{n}','wZero','wZero',*b[:-1],*[f'({x} /\\ t)' for x in a],*z); ds.append(f'def wRow (t {names(a+b[:-1]+z)}: wff): wff = $ {row} $;')
    k=2
    while k<=n:
        t=vec('t',k); old=vec('p',n-1); rows=[vec(f'r{j}b',n) for j in range(k)]; h=k//2
        def block(ts, old, rs):
            if h==1: return app('wRow',ts[0],*a,*old,*rs[0])
            return app(f'wBlock{h}',*a,*ts,*old,*(bit for row in rs for bit in row))
        args=a+t+old+[bit for row in rows for bit in row]
        ds.append(f'def wBlock{k} ({names(args)}: wff): wff = $ ({block(t[:h],old,rows[:h])}) /\\ ({block(t[h:],rows[h-1][:-1],rows[h:])}) $;'); k*=2
    return ds


HELPERS=r'''theorem wKeep (a b: wff) (h: $ a $) (k: $ b $): $ b $ = '(ax_mp h (a1i k));
theorem wDbl (a: wff) (h: $ a $): $ ~~a $ = '(ax_mp h (ax_mp id con2));
theorem wVac (a b: wff) (h: $ ~a $): $ a -> b $ = '(ax_mp (a1i h) ax_3);
theorem wMt (a b: wff) (h: $ a -> b $) (n: $ ~b $): $ ~a $ = '(ax_mp n (ax_mp (syl (ax_mp id con2) h) con2));
theorem wImpNeg (a b: wff) (h: $ a $) (n: $ ~b $): $ ~(a -> b) $ = '(wMt (ax_mp h mpcom) n);
theorem wBoth (a b: wff) (h: $ a $) (k: $ b $): $ a /\ b $ = '(wImpNeg h (wDbl k));
theorem wNZ: $ ~wZero $ = '(wDbl tru);
'''


def proof_cases():
    return [HELPERS,*cases('wK','abz',CARRY,'wCarry a b z'),*cases('wS','cabz',SUM,'wAdd1 c a b z'),*cases('wM','ab',both('a','b'),'a /\\ b')]


def conj(xs, op):
    if len(xs)==1: return xs[0]
    h=len(xs)//2
    return op(conj(xs[:h],op),conj(xs[h:],op))


def atom(v): return (v,'tru' if v else 'wNZ')
def rule(name, *args): return call(name+''.join(str(v) for v,_ in args),*(p for _,p in args))


def adder(c,a,b,z):
    if len(a)==1:
        assert z[0][0] == (a[0][0]^b[0][0]^c[0]); return rule('wS',c,a[0],b[0],z[0])
    h=len(a)//2; l=[t[h-1] for t in (a,b,z)]; x,y,s=[v for v,_ in l]; carry=(x&y)|((x|y)&(1-s)); co=(carry,rule('wK',*l)); return call('wBoth',adder(c,a[:h],b[:h],z[:h]),adder(co,a[h:],b[h:],z[h:]))


def emit(directory,n,op,pairs):
    directory.mkdir(parents=True,exist_ok=True)
    spec=defs(n); impl=spec.copy()+proof_cases()
    for ix,(x,y) in enumerate(pairs):
        a,b=bits(x,n),bits(y,n); statements=[]; proofs=[]
        if op=='add':
            z=bits((x+y)%(1<<n),n); statements=[app(f'wAdd{n}','wZero',*map(lit,a+b+z))]; proofs=[adder(atom(0),list(map(atom,a)),list(map(atom,b)),list(map(atom,z)))]
        else:
            stages=mul_trace(x,y,n); assert stages[-1] == x*y%(1<<n)
            for t,p,q in zip(reversed(b),stages,stages[1:]):
                old,z=bits(p,n),bits(q,n); statements.append(app('wRow',lit(t),*map(lit,a+old[:-1]+z))); masked=[(v&t,rule('wM',atom(v),atom(t))) for v in a]; proofs.append(adder(atom(0),list(map(atom,[0]+old[:-1])),masked,list(map(atom,z))))
        # Named row predicates keep the public theorem short enough for mm0-c's parser.
        rownames=[]; rowproof=[]
        for i,(s,p) in enumerate(zip(statements,proofs)):
            name=f'wCase{ix}Row{i}'; d=f'def {name}: wff = $ {s} $;'; spec.append(d); impl.append(d); rownames.append(name); rowproof.append(f'wProof{ix}Row{i}'); impl.append(f'theorem {rowproof[-1]}: $ {name} $ = \u0027{p};')
        goal=rownames[0] if op=='add' else app(f'wBlock{n}',*map(lit,a+b[::-1]+[0]*(n-1)+[bit for v in stages[1:] for bit in bits(v,n)]))
        end=f'theorem wResult{ix}: $ {goal} $'; spec.append(end+';'); impl.append('pub '+end+" = '"+conj(rowproof,lambda l,r:call('wBoth',l,r))+';')
    from os.path import relpath
    for ext,lines in [('mm0',spec),('mm1',impl)]:
        basis=relpath(HERE.parent/'basis'/f'set.{ext}',directory); (directory/f'word.{ext}').write_text(f'import "{basis}";\n'+'\n'.join(lines)+'\n')
