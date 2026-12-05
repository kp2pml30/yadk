"""Emit bounded-reach presentations and Hilbert proofs; shared closure template from finite.mm1."""
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
s=['import "bridge.mm0";', 'import "../library/finite.mm0";']; p=[line.replace('mm0','mm1') for line in s]

def df(name,args,prop):
    stmt=f'def {name} {args}: wff = $ {prop} $;'; p.append(stmt);s.append(stmt)

def th(name,args,goal,proof,pub=False):
    stmt=f'theorem {name} {args}: $ {goal} $';p.append(('pub ' if pub else '')+stmt+f" = (fresh '{proof});")
    if pub:s.append(stmt+';')

def calls(head,*xs):return '('+' '.join([head,*xs])+')'
def mp(thm, *args):
    for h in args:thm=calls('Lmpd',h,thm)
    return thm

def ctree(xs):
    if len(xs)==1:return xs[0]
    return (ctree(xs[:-1]),xs[-1])

def fmt(t):return t if isinstance(t,str) else '('+fmt(t[0])+' /\\ '+fmt(t[1])+')'
def proj(t,key):
    if t==key:return 'Lid'
    if isinstance(t,str):return None
    for i,k in enumerate(['anl','anr']):
        h=proj(t[i],key)
        if h:return k if h=='Lid' else calls('Lsyl',h,k)
    return None

def conj(proofs):return proofs[0] if len(proofs)==1 else calls('iand',conj(proofs[:-1]),proofs[-1])
def ex_intro(vs,pr='Lid'):
    for v in reversed(vs):pr=calls('Lsyl',calls('!! iex',v),pr)
    return pr

# Image records are genuine set-coded ordered pairs; no primitive data/fuel symbols.
df('mOneTag','(j .i: set)','E. i (zEmpty i /\\ zSucc i j)')
for lane,tag in [(0,'zEmpty'),(1,'mOneTag')]:
    df(f'mCfg{lane}', '(f r s .v .j: set)',f'E. v E. j ({tag} j /\\ zOp f r v /\\ zOp j v s)')

dSeed=['zEmpty z','zOp z z s']; dStep=['zOp k f s','zOp l t u','zSucc k l','zSucc f g','zSucc g t']
eSeed=['zEmpty z','mCfg0 z z s']; inc=['mCfg0 f r s','mCfg1 g v u','zSucc f g','zSucc r v'];jump=['mCfg1 f r s','mCfg0 g r u','zSucc f g']

def pred(name,args,vs,atoms):
    df(name,args,''.join(f'E. {v} ' for v in vs)+fmt(ctree(atoms)))
    publicargs=args.split(' .')[0].rstrip()+': set)'
    th(name+'I',publicargs+' {'+' '.join(vs)+': set}',fmt(ctree(atoms))+' -> '+name+' '+('s u' if args.startswith('(s u ') else 's'),ex_intro(vs))
pred('gDS','(s .z: set)',['z'],dSeed)
pred('gDR','(s u .k .f .l .g .t: set)',list('kflgt'),dStep)
pred('gES','(s .z: set)',['z'],eSeed)
pred('gEI','(s u .f .r .g .v: set)',list('frgv'),inc)
pred('gEJ','(s u .f .r .g: set)',list('frg'),jump)
df('gER','(s u: set)','gEI s u \\/ gEJ s u')

# Copy existing checked parametric proof shape with seed/edge predicate and fresh labels.
code=(HERE.parent/'library/finite.mm1').read_text(); start=code.index('def locallyInd'); end=code.index('theorem boundedBase')
base=code[start:end]; private=re.findall(r'(?:def|theorem) (\w+)',base)
for t in 'DE':
    sub={k:'g'+t+k for k in private}; sub.update(zEmpty='g'+t+'S',zSucc='g'+t+'R'); txt=re.sub(r'\b\w+\b',lambda m:sub.get(m.group(),m.group()),base);p.append(txt)
    for d in re.findall(r'^def [^;]+;',txt,re.M):s.append(d)
    for d in re.findall(r'pub theorem ([^;]+?) =\s*\(fresh',txt):s.append('theorem '+d+';')
df('zDouble','(k f .s: set)','E. s (zOp k f s /\\ gDfiniteNat s)')
for lane in (0,1):df('zExec'+str(lane),'(f r .s: set)',f'E. s (mCfg{lane} f r s /\\ gEfiniteNat s)')
df('zFast','(k .f: set)','E. f (zDouble k f /\\ zExec0 f k)')

def emit():
 for ext,b in [('mm0',s),('mm1',p)]:(HERE/f'uniform.{ext}').write_text('\n'.join(b)+'\n')

# Positive existential rules: instantiate by the actual bound witness (not a trusted Skolem constant).
for lane,tag in [(0,'zEmpty'),(1,'mOneTag')]:
    atoms=[f'{tag} j','zOp f r v','zOp j v s']; th(f'mCfg{lane}I','(f r s: set) {v j: set}',fmt(ctree(atoms))+f' -> mCfg{lane} f r s',ex_intro(['v','j']))

th('mOneTagI','{i: set} (j:set)','zEmpty i /\\ zSucc i j -> mOneTag j','iex')
th('mOneE','{j: set}','E. j mOneTag j','(!! eex i (mpi (!! successorExists j) @ !! eximd j @ syl6 (!! mOneTagI i) ian) (!! emptySet i))')
# Derive record existence by existentially eliminating explicit component tags and pairs.
for lane,tag in [(0,'zEmpty'),(1,'mOneTag')]:
    atoms=[f'{tag} j','zOp f r v','zOp j v s']; t=ctree(atoms)
    th(f'mCfg{lane}Have','(f r: set) {v j s: set}',fmt(t)+f' -> E. s mCfg{lane} f r s',calls('Lsyl',calls('!! iex','s'),f'mCfg{lane}I'))
    # h(tag, pair) -> exists s, eliminating pair existence using put directly on the existential.
    th(f'mCfg{lane}Have2','(f r: set) {v j s: set}',fmt(ctree(atoms[:2]))+f' -> E. s mCfg{lane} f r s',f'(mpi (! orderedPairExists j v s) @ !! eximd s @ exp mCfg{lane}I)')
    th(f'mCfg{lane}Exists','(f r: set) {s: set}',f'E. s mCfg{lane} f r s',f'(!! eex j (mpi (! orderedPairExists f r v) @ Lcom12 @ !! eex v @ Lcom12 @ exp (!! mCfg{lane}Have2 v j s)) (!! '+('emptySet j' if lane==0 else 'mOneE j')+'))')

# Helpers for the final application of schematic induction.
th('mSetMemEq','(i a b: set)','a =s b -> (i es. a <-> i es. b)','(ibid ax_9 (Lsyl ax_9 eqcom))')
th('mUpCong','(G:wff) (a b u c d v: set) (ha:$G -> a =s c$) (hb:$G -> b =s d$) (hu:$G -> u =s v$)', 'G -> (upair a b u <-> upair c d v)', '(!! aleqd i @ bieqd (Lsyl mSetMemEq hu) (oreqd (eqeq2d ha) (eqeq2d hb)))')
th('mOpCong','(G:wff) (a b u c d v: set) (ha:$G -> a =s c$) (hb:$G -> b =s d$) (hu:$G -> u =s v$)', 'G -> (zOp a b u <-> zOp c d v)', '(!! exeqd p @ !! exeqd q @ aneqd (aneqd (mUpCong ha ha eqidd) (mUpCong ha hb eqidd)) (mUpCong eqidd eqidd hu))')
# zOp's internal conjunction has a different associativity than raw syntax? Check against actual declaration.
for lane in (0,1):
 th(f'mCfg{lane}Eq','(G:wff) (f r g t u: set) (hf:$G -> f =s g$) (hr:$G -> r =s t$)',f'G -> (mCfg{lane} f r u <-> mCfg{lane} g t u)', '(!! exeqd v @ !! exeqd j @ aneq1d @ aneq2d @ mOpCong hf hr eqidd)')
th('mDoubleEq','(G:wff) (k f l g: set) (hk:$G -> k =s l$) (hf:$G -> f =s g$)', 'G -> (zDouble k f <-> zDouble l g)','(!! exeqd s @ aneq1d @ mOpCong hk hf eqidd)')
for lane in (0,1):th(f'mExec{lane}Eq','(G:wff) (k f l g: set) (hk:$G -> k =s l$) (hf:$G -> f =s g$)',f'G -> (zExec{lane} k f <-> zExec{lane} l g)', f'(!! exeqd s @ aneq1d @ mCfg{lane}Eq hk hf)')
th('mFastEq','(a b: set)','a =s b -> (zFast a <-> zFast b)','(!! exeqd f @ aneqd (mDoubleEq Lid eqidd) (mExec0Eq eqidd Lid))')
fc='def mFastClass {.x: set}: class = $ {x | zFast x} $;'; p.append(fc);s.append(fc)
th('mFastAt','(a: set)','a ec. mFastClass <-> zFast a','(!! mBeta x mFastEq)')

for name,params,atom,ex in [('Pair','a b','zOp a b s','orderedPairExists'),('Cfg0','a b','mCfg0 a b s','mCfg0Exists'),('Cfg1','a b','mCfg1 a b s','mCfg1Exists'),('Succ','a','zSucc a s','successorExists')]:
 th('use'+name,f'(G Q:wff) ({params}:set) {{s:set}} (h:$ G /\\ {atom} -> Q $)','G -> Q',f'(!! eex s (Lcom12 @ exp h) (! {ex} {params} s))')

for name,fact,atom,reach,vs in [('D','zDouble','zOp','gDfiniteNat','a b'),('E0','zExec0','mCfg0','gEfiniteNat','a b'),('E1','zExec1','mCfg1','gEfiniteNat','a b')]:
 payload=f'({atom} a b s /\\ {reach} s)'
 th('put'+name,'(a b:set) {s:set}',payload+' -> '+fact+' a b','iex')
 th('open'+name,f'(G Q:wff) (a b:set) {{s:set}} (d:$G -> {fact} a b$) (h:$ G /\\ {payload} -> Q $)','G -> Q','(Lmpd d @ Lcom12 @ !! eex s @ Lcom12 @ exp h)')

# Existential introduction for equality-correlated witnesses (D and E0 use the same fuel).
th('putFast','(k t:set)','(zDouble k t /\\ zExec0 t k) -> zFast k','(!! put f @ bi2d @ aneqd (mDoubleEq eqidd Lid) (mExec0Eq Lid eqidd))')
th('openFast','(G Q:wff) (k:set) {f:set} (d:$G -> zFast k$) (h:$G /\\ (zDouble k f /\\ zExec0 f k) -> Q$)','G -> Q','(Lmpd d @ Lcom12 @ !! eex f @ Lcom12 @ exp h)')

# Semi-naive proof emitter: project a named atom from an explicit conjunction;
# introduction/elimination for each record is a real MM0 theorem, not a host presumption.
def derived(t,name, target, read):
    atoms,apply=read
    return calls('Lsyl',apply,conj([proj(t,x) for x in atoms]))

for rel,tag,use,putname,atom,seed in [('gD','gDSI','usePair','putD','zOp z z s','zDouble'),('gE','gESI','useCfg0','putE0','mCfg0 z z s','zExec0')]:
 G=('zEmpty z',atom); have=calls('Lsyl',rel+'finiteZero',calls('Lsyl',tag,conj([proj(G,x) for x in G])))
 inner=calls('Lsyl',putname,conj([proj(G,atom),have]))
 th(seed+'Zero','{z:set}',f'zEmpty z -> {seed} z z',calls('!! '+use,'s',inner),True)

steps=[('D','D','zDouble','zDouble','zOp k f s','zOp l t u','gDRI',dStep,['zDouble k f','zSucc k l','zSucc f g','zSucc g t'],'k f l g t','gD','usePair','zDouble l t'),('E0','E1','zExec0','zExec1','mCfg0 f r s','mCfg1 g v u','gEII',inc,['zExec0 f r','zSucc f g','zSucc r v'],'f r g v','gE','useCfg1','zExec1 g v'),('E1','E0','zExec1','zExec0','mCfg1 f r s','mCfg0 g r u','gEJI',jump,['zExec1 f r','zSucc f g'],'f r g','gE','useCfg0','zExec0 g r')]
for old,new,fi,fo,x,y,ed,ats,hy,vs,gr,use,last in steps:
 G=ctree(hy); H=(G,(x,gr+'finiteNat s')); T=(H,y)
 edge=calls('Lsyl',ed,conj([proj(T,a) for a in ats]));
 if old!='D': edge=calls('Lsyl','orl' if old=='E0' else 'orr',edge)
 have=mp(calls('La1i',gr+'finiteStep'),proj(T,gr+'finiteNat s'),edge)
 inner=calls('Lsyl','put'+new,conj([proj(T,y),have]));proof=calls('!! open'+old,'s',proj(G,hy[0]),calls('!! '+use,'u',inner))
 th(fi+'Next','{'+vs+':set}',fmt(G)+' -> '+last,proof,True)

th('mFastZero','{z:set}','zEmpty z -> zFast z','(Lsyl putFast @ iand zDoubleZero zExec0Zero)')
G=('zFast k','zSucc k l');H=(G,('zDouble k f','zExec0 f k'));T=((H,'zSucc f g'),'zSucc g t')
hD=calls('Lsyl','zDoubleNext',conj([proj(T,x) for x in ['zDouble k f','zSucc k l','zSucc f g','zSucc g t']]))
hE1=calls('Lsyl','zExec0Next',conj([proj(T,x) for x in ['zExec0 f k','zSucc f g','zSucc k l']]))
hE=calls('Lsyl','zExec1Next',conj([hE1,proj(T,'zSucc g t')]))
pr=calls('Lsyl','putFast',conj([hD,hE]));pr=calls('!! useSucc','g',calls('!! useSucc','t',pr));pr=calls('!! openFast','f',proj(G,'zFast k'),pr)
th('mFastStep','{k l:set}',fmt(G)+' -> zFast l',pr)
th('mFastClosed','','zIndC mFastClass','(iani (!! ax_gen z @ Lsyl (bi2i mFastAt) mFastZero) (!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i mFastAt) @ Lsyl mFastStep @ iand (Lsyl (bi1i mFastAt) anl) anr))')
th('fastForward','{k f:set}','finiteNat k -> E. f (zDouble k f /\\ zExec0 f k)','(Lsyl (bi1i mFastAt) (! finiteInduction k mFastClass mFastClosed))',True)
emit()

