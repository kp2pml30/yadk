"""Interpret an elaborated equality/induction fragment, preserving every inference."""
from transport import BITS, RING, D, source

ATOM = {'d0':'mz','suc':'ms','add':'pAdd','mul':'pMul','b0':'Tb0','b1':'Tb1','eq':'wceq','im':'wi','iff':'wb'}
INFIX = {'eq':'=', 'im':'->','iff':'<->'}
LOGIC = 'eqcom eqtr eqtr2 eqtr3 eqtr4 eqid id suceq suceqd addeq muleq addeq1 addeq2 muleq1 muleq2 b0eq b1eq addeq2d muleq2d addeqd eqeqd eqeq1d'.split()
LIFTED = 'syl5eq syl6eqr eqtr4g suceqd'.split()
AX = {'add0':'pAdd0','mul0':'pMul0','addS':'pAddS','mulS':'pMulS'}
NAMES = {'eqid':'mEqId','id':'Lid','addeq':'pAddEq','muleq':'pMulEq'}

def call(n,*args): return '('+' '.join((n,*args))+')' if args else n

def expr(n,ctx,math=False):
    if isinstance(n,str):
        if n in ctx: return ctx[n]
        raise ValueError('unbound object '+n)
    f,*ts=n
    if f in ('d1','d2'):
        return expr(['suc',['d0' if f=='d1' else 'd1']],ctx,math)
    args = [expr(t,ctx,math) for t in ts]
    if math and f in INFIX: return '('+f' {INFIX[f]} '.join(args)+')'
    if not ts: return ATOM[f] if math else '('+ATOM[f]+')'
    return call(ATOM[f],*args)

def guard(n,ctx):
    if isinstance(n,str): return ctx[n]
    op,*xs=n
    if op=='d0': return '(La1i pZeroNat)'
    if op=='d1': return guard(['suc',['d0']],ctx)
    if op=='d2': return guard(['suc',['d1']],ctx)
    if op=='b1': return guard(['suc',['b0',xs[0]]],ctx)
    if op=='b0':
        # Don't duplicate guard subproofs for a doubled term.
        return call('Lsyl','Tb0Nat',guard(xs[0],ctx))
    hs = [guard(x,ctx) for x in xs]
    return call('Lsyl' if op=='suc' else 'sylc',{'add':'pAddNat','mul':'pMulNat','suc':'pSuccNat'}[op],*hs)

def replay(n,ds,vs,guards,G,locals_):
    if isinstance(n,str): return locals_[n]
    f,*xs=n
    if f==':conv':
        # The kernel checks the conversion again using the translated definitions.
        return replay(xs[-1],ds,vs,guards,G,locals_)
    bs,hs,_,_ = ds[f]
    if len(xs)!=len(bs)+len(hs): raise ValueError('bad source arity '+f)
    args,ps=xs[:len(bs)],xs[len(bs):]
    def inner(x): return replay(x,ds,vs,guards,G,locals_)
    if f=='ind':
        x,y,a,px,p0,pa,py,psuc=args
        if vs.get(x)!='(cv ,xx)' or vs.get(y)!='(cv ,yy)': raise ValueError('unexpected ind binders')
        ha,h0,hy,hS,b,s=ps
        congr = [replay(p,ds,vs,{},None,{}) for p in (h0,ha,hy,hS)]
        gs={k:call('anwl',v) for k,v in guards.items()}; gs[y]='anr'
        step = replay(s,ds,vs,gs,call('wa',G,call('pNat',vs[y])),{})
        val=call('!','interpIndD',',xx',',yy',G,*[expr(t,vs) for t in args[2:]],*congr,inner(b),step)
        return call('Lmpd',guard(a,guards),val)
    es=[expr(t,vs) for t in args]
    ps=[inner(p) for p in ps]
    if f=='ax_mp': return call('Lmpd' if G else 'ax_mp',ps[1],ps[0])
    if f in AX and G:
        leaf = call('!',AX[f],*es)
        return call('Lsyl' if len(args)==1 else 'sylc',leaf,*[guard(t,guards) for t in args])
    if f in RING+BITS+['wOdd','wEven','wLMul','wLAdd'] and G:
        return call('!','D'+f,G,*es,*[guard(t,guards) for t in args],*ps)
    if f in LIFTED and G and ps: return call('!','H'+f,G,*es,*ps)
    if f not in LOGIC or (G and ps): raise ValueError('unsupported inference '+f)
    out = call('!',NAMES.get(f,'T'+f),*es,*ps)
    return call('La1i',out) if G else out

def generate():
    allnames=RING + BITS
    deps=sorted(set(LOGIC + LIFTED + list(AX) + ['ind','ax_mp']))
    ds=source(allnames,leaves=deps)
    impl=['import "base.mm1";','import "../logic/ind.mm1";']
    spec=['import "base.mm0";','import "../logic/ind.mm0";']
    for n in allnames:
        bs,hs,ty,(dummies,p)=ds[n]
        if hs or any((b[1:] != ['nat',[]]) for b in bs): raise ValueError(n)
        vs={a:a.upper() for a,_,_ in bs}; gs={a:'h'+a for a in vs}
        objs=''.join(' ('+v+':class)' for v in vs.values())
        goal=expr(ty,vs,True)
        if dummies:
            if dummies != [['x','nat'],['y','nat']]: raise ValueError(dummies)
            vs.update(x='(cv ,xx)',y='(cv ,yy)')
        pf=replay(p,ds,vs,gs,'G',{})
        for h in gs.values():
            if h not in pf: pf=call('Lmpd',h,call('a1d',pf))
        pf="'"+pf if not dummies else "(let ([xx (dummy! 'xx 'set)] [yy (dummy! 'yy 'set)]) (refine '"+pf+"))"
        impl.append('theorem D'+n+' (G:wff)'+objs+''.join(f' ({h}:$ G -> pNat {vs[a]} $)' for a,h in gs.items())+f': $ G -> {goal} $ = {pf};')
        stmt='theorem T'+n+objs+''.join(f' ({h}:$ pNat {vs[a]} $)' for a,h in gs.items())+f': $ {goal} $'
        wrapper=call('ax_mp','tru',call('!','D'+n,'(wtru)',*[vs[a] for a in gs],*[call('La1i',h) for h in gs.values()]))
        impl.append('pub '+stmt+" = '"+wrapper+';'); spec.append(stmt+';')
    for ext,buf in [('mm1',impl),('mm0',spec)]: (D/('ring.'+ext)).write_text('\n'.join(buf)+'\n')

def wordops():
    names=['wEven','wOdd','wLAdd','wLMul']
    deps=sorted(set(LOGIC+RING+BITS+list(AX)+['ax_mp']))
    ds=source(names,D.parents[1]/'R0.3/word/dense-mul-bit-1.mm1',leaves=deps)
    impl=['import "ring.mm1";']; spec=['import "ring.mm0";']
    for n in names:
        bs,hs,ty,(du,p)=ds[n]
        if du or any(b[1:]!=['nat',[]] for b in bs): raise ValueError(n)
        vs={a:a.upper() for a,_,_ in bs}; gs={a:'kn'+a for a in vs}; locals_={h:'kh'+h for h,_ in hs}
        goal=expr(ty,vs,True); objs=''.join(' ('+v+':class)' for v in vs.values())
        hyps=[*( (g,'pNat '+vs[a]) for a,g in gs.items()), *((locals_[h],expr(t,vs,True)) for h,t in hs)]
        pf=replay(p,ds,vs,gs,'G',locals_)
        for h,_ in hyps:
            if h not in pf: pf=call('Lmpd',h,call('a1d',pf))
        impl.append('theorem D'+n+' (G:wff)'+objs+''.join(f' ({h}:$ G -> {t} $)' for h,t in hyps)+f": $ G -> {goal} $ = '{pf};")
        stmt='theorem T'+n+objs+''.join(f' ({h}:$ {t} $)' for h,t in hyps)+f': $ {goal} $'
        wrapper=call('ax_mp','tru',call('!','D'+n,'(wtru)',*vs.values(),*[call('La1i',h) for h,_ in hyps]))
        impl.append('pub '+stmt+" = '"+wrapper+';'); spec.append(stmt+';')
    for ext,buf in [('mm1',impl),('mm0',spec)]: (D/('wordops.'+ext)).write_text('\n'.join(buf)+'\n')

if __name__=='__main__': generate(); wordops()
