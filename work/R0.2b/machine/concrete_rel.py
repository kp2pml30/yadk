"""Attach a fixed-fuel set-graph fast-forward theorem by composing checked two-step summaries."""
from pathlib import Path
import argparse, os
from gen import Emit, HERE

ap=argparse.ArgumentParser();ap.add_argument('steps',type=int);ap.add_argument('out',type=Path);ap.add_argument('--by-induction',action='store_true');a=ap.parse_args(); n=a.steps
if n<0 or n%2:ap.error('even nonnegative fuel required')
d=a.out.resolve();d.mkdir(exist_ok=False)
s=[];p=[]
for name in [HERE/('generic' if a.by_induction else 'uniform'),HERE.parent/'library/unique']:
    s.append(f'import "{os.path.relpath(name,d)}.mm0";');p.append(s[-1].replace('.mm0','.mm1'))
def df(name,args,expr):
 l=f'def {name} {args}: wff = $ {expr} $;';s.append(l);p.append(l)
def th(name,args,expr,pf,pub=False):
 q=f'theorem {name} {args}: $ {expr} $';p.append(('pub ' if pub else '')+q+f" = (fresh '{pf});");
 if pub:s.append(q+';')
def app(x,*xs):return '('+' '.join([x,*xs])+')'
def mp(f,*hs):
 for h in hs:f=app('Lmpd',h,f)
 return f
def tree(xs):return xs[0] if len(xs)==1 else (tree(xs[:-1]),xs[-1])
def fmt(t):return t if isinstance(t,str) else '('+fmt(t[0])+' /\\ '+fmt(t[1])+')'
def proj(t,key):
 if t==key:return 'Lid'
 if isinstance(t,str):return None
 for i,k in enumerate(['anl','anr']):
  h=proj(t[i],key)
  if h:return k if h=='Lid' else app('Lsyl',h,k)
 return None
def conj(hs):return hs[0] if len(hs)==1 else app('iand',conj(hs[:-1]),hs[-1])

A=['k = K','f = F','finiteNat k','finiteNat f','zDouble k f','zExec0 f k']
full=A.copy()
if a.by_induction:A=A[:-1]
# Left-associated list, intentionally visible to both the public .mm0 and proof builder.
df('mAt','(K F:class) (.k .f:set)', 'E. k E. f '+fmt(tree(A)))
th('mAtI','(K F:class) {k f:set}',fmt(tree(A))+' -> mAt K F','(Lsyl (!! iex k) (!! iex f))')
th('openAt','(G Q:wff) (K F:class) {k f:set} (d:$G -> mAt K F$) (h:$G /\\ '+fmt(tree(A))+' -> Q$)','G -> Q','(Lmpd d @ Lcom12 @ !! eex k @ !! eex f @ Lcom12 @ exp h)')
G=('zEmpty k','zEmpty f');eq=mp('(La1i zEmptyUnique)','anl','anr'); hz=['(Lsyl mZeroBridge anl)','(Lsyl mZeroBridge anr)','(Lsyl finiteZero anl)','(Lsyl finiteZero anr)',mp(app('bi1d',app('mDoubleEq','eqidd',eq)),'(Lsyl zDoubleZero anl)'),mp(app('bi1d',app('mExec0Eq',eq,'eqidd')),'(Lsyl zExec0Zero anl)')]
th('mAtZero1','{k f:set}',fmt(G)+' -> mAt mz mz',app('Lsyl','mAtI',conj(hz[:len(A)])))
th('mAtZero','','mAt mz mz','(!! eex k (!! eex f (Lcom12 @ exp mAtZero1) (!! emptySet f)) (!! emptySet k))',True)
# Introduce 3 actual successor set witnesses; bridge their class terms to the specified numerals.
H=(((( 'mAt K F',tree(A)),'zSucc k l'),'zSucc f g'),'zSucc g t');get=lambda x:proj(H,x)
ns=lambda nat,edge:mp('(La1i finiteStep)',nat,edge)
se=lambda eq,edge:app('mEqTrd',app('Lsyl','mSuccBridge',edge),app('mSuccEqd',eq))
reg=se(get('k = K'),get('zSucc k l'));fuel=se(se(get('f = F'),get('zSucc f g')),get('zSucc g t'))
inc=None if a.by_induction else app('Lsyl','zExec0Next',conj([get(x) for x in ['zExec0 f k','zSucc f g','zSucc k l']]))
hz=[reg,fuel,ns(get('finiteNat k'),get('zSucc k l')),ns(ns(get('finiteNat f'),get('zSucc f g')),get('zSucc g t')), app('Lsyl','zDoubleNext',conj([get(x) for x in ['zDouble k f','zSucc k l','zSucc f g','zSucc g t']]))]
if not a.by_induction:hz.append(app('Lsyl','zExec1Next',conj([inc,get('zSucc g t')])))
pr=app('Lsyl','mAtI',conj(hz));pr=app('!! openAt','k f','Lid',app('!! useSucc','l',app('!! useSucc','g',app('!! useSucc','t',pr))))
th('mAtStep','(K F:class)','mAt K F -> mAt (ms K) (ms (ms F))',pr,True)
for k in range(max(1,n.bit_length())):
 l=f'def w{k} (a:class): class = $ '+('ms a' if not k else f'w{k-1} (w{k-1} a)')+' $;';p.append(l);s.append(l)
 if k>=1:
  th(f'atPow{k-1}','(K F:class)',f'mAt K F -> mAt (w{k-1} K) (w{k} F)', 'mAtStep' if k==1 else f'(rsyl atPow{k-2} atPow{k-2})')
e=Emit(n,d,True); pf='mAtZero'
for k in reversed(range((n//2).bit_length())):
 if n//2>>k&1:pf=app(f'atPow{k}',pf)
nums=f'({e.num(n//2)}) ({e.num(n)})'
if a.by_induction:
    th('closedDouble','',f'mAt {nums}',pf,True)
    df('mWithRun','(K F:class) (.k .f:set)','E. k E. f '+fmt(tree(full)))
    th('mFromInduction','(K F:class)','mAt K F -> mWithRun K F','(!! eximi k @ !! eximi f @ iand Lid (Lsyl fastForwardAny anr))')
    th('closedRelationalEndpoint','',f'mWithRun {nums}','(mFromInduction closedDouble)',True)
else:th('closedRelationalEndpoint','',f'mAt {nums}',pf,True)
for ext,buf in [('mm0',s),('mm1',p)]: (d/f'rel.{ext}').write_text('\n'.join(buf)+'\n')
