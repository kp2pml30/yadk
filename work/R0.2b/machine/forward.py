"""Show that every doubled fuel, not merely some witness, admits the claimed run."""
from pathlib import Path
import re
here=Path(__file__).resolve().parent
s=['import "uniform.mm0";','import "../pairs/injective.mm0";'];p=[x.replace('.mm0','.mm1') for x in s]
def df(n,args,rhs,sort='wff'):
 line=f'def {n} {args}: {sort} = $ {rhs} $;';s.append(line);p.append(line)
def th(n,args,goal,pr,pub=False):
 st=f'theorem {n} {args}: $ {goal} $';p.append(('pub ' if pub else '')+st+f" = (fresh '{pr});");
 if pub:s.append(st+';')
def app(f,*xs):return '('+' '.join([f,*xs])+')'
def mp(f,*hs):
 for h in hs:f=app('Lmpd',h,f)
 return f
def tree(xs):return xs[0] if len(xs)==1 else (tree(xs[:-1]),xs[-1])
def fmt(t):return t if isinstance(t,str) else '('+fmt(t[0])+' /\\ '+fmt(t[1])+')'
def pr(t,key):
 if t==key:return 'Lid'
 if isinstance(t,str):return None
 for i,k in enumerate(['anl','anr']):
  h=pr(t[i],key)
  if h:return k if h=='Lid' else app('Lsyl',h,k)
 return None
def conj(hs):return hs[0] if len(hs)==1 else app('iand',conj(hs[:-1]),hs[-1])

df('mDIClass','(P:class) (.z .a .b:set)','(A. z (gDS z -> z ec. P)) /\\ A. a A. b (a ec. P -> gDR a b -> b ec. P)')
th('mDIBase','(P:class) {z:set}','mDIClass P -> gDS z -> z ec. P','(Lsyl (!! eal z) anl)')
th('mDIStep','(P:class) {a b:set}','mDIClass P -> a ec. P -> gDR a b -> b ec. P','(Lsyl (!! eal b) @ Lsyl (!! eal a) anr)')
# This bounded separation argument is substituting this graph's seed and edge
# into exactly the checked finiteNat induction proof, not postulating a graph principle.
body=(here.parent/'library/finite.mm1').read_text().split('theorem boundedBase',1)[1]; body='theorem boundedBase'+body
sub={'boundedBase':'mDLimitBase','boundedStep':'mDLimitStep','boundedInd':'mDLimitClosed','localInduction':'mDLimitInd','finiteInduction':'mDInduction','zIndC':'mDIClass','zEmpty':'gDS','zSucc':'gDR','finInside':'gDfinInside','finiteNat':'gDfiniteNat','locallyInd':'gDlocallyInd','finLeast':'gDfinLeast','indCBase':'mDIBase','indCStep':'mDIStep'}
body=re.sub(r'\b\w+\b',lambda m:sub.get(m.group(),m.group()),body);p.append(body)
s.append('theorem mDInduction {n:set} (P:class): $ mDIClass P -> gDfiniteNat n -> n ec. P $;')
df('mInv','(s .k .f:set)','A. k A. f (zOp k f s -> zExec0 f k)');df('mInvC','{.s:set}','{s | mInv s}','class')
th('mInvAt','(s:set)','s ec. mInvC <-> mInv s','(!! mBeta x @ !! aleqd k @ !! aleqd f @ imeq1d @ mOpCong eqidd eqidd Lid)')

T=(('zEmpty z','zOp z z s'),'zOp k f s');h=mp('(La1i opInject)',pr(T,'zOp z z s'),pr(T,'zOp k f s'));he=app('mExec0Eq',app('anrd',h),app('anld',h));prf=mp(app('bi1d',he),app('Lsyl','zExec0Zero',pr(T,'zEmpty z')))
th('mInvRawBase','{z k f s:set}',fmt(T)+' -> zExec0 f k',prf)
th('mInvSeed','{s:set}','gDS s -> mInv s','(!! eex z @ !! iald k @ !! ialda f mInvRawBase)')

edges=['zOp k f s','zOp l t u','zSucc k l','zSucc f g','zSucc g t']; T=((tree(edges),'mInv s'),'zOp v h u');get=lambda x:pr(T,x)
hold=mp(app('Lsyl','(!! eal f)',app('Lsyl','(!! eal k)',get('mInv s'))),get('zOp k f s'))
inc=app('Lsyl','zExec0Next',conj([hold,get('zSucc f g'),get('zSucc k l')]));jump=app('Lsyl','zExec1Next',conj([inc,get('zSucc g t')]))
eq=mp('(La1i opInject)',get('zOp l t u'),get('zOp v h u')); he=app('mExec0Eq',app('anrd',eq),app('anld',eq));prf=mp(app('bi1d',he),jump)
th('mInvRawEdge','{s u k f l g t v h:set}',fmt(T)+' -> zExec0 h v',prf)
th('mInvEdge','{s u:set}','gDR s u -> mInv s -> mInv u','(!! eex k @ !! eex f @ !! eex l @ !! eex g @ !! eex t @ exp @ !! iald v @ !! ialda h mInvRawEdge)')
th('mInvClosed','','mDIClass mInvC','(iani (!! ax_gen z @ Lsyl (bi2i mInvAt) mInvSeed) (!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i mInvAt) @ Lmpd (Lsyl (bi1i mInvAt) anl) (Lsyl mInvEdge anr)))')
th('mInvReach','{s:set}','gDfiniteNat s -> mInv s','(Lsyl (bi1i mInvAt) (! mDInduction s mInvC mInvClosed))')
th('fastForwardAny','{k f:set}','zDouble k f -> zExec0 f k','(!! eex s @ Lmpd anl @ Lsyl (!! eal f) @ Lsyl (!! eal k) @ Lsyl mInvReach anr)',True)
for ext,buf in [('mm0',s),('mm1',p)]:(here/f'generic.{ext}').write_text('\n'.join(buf)+'\n')
