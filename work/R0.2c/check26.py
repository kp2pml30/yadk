import re
import subprocess
import sys
from pathlib import Path

D=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(D/'signature'))
from signature import BIN, PRIM, capture, name, parse
sys.path.insert(0,str(D.parent/'R0.2b'))
from verify import basis

INTERFACE = dict(zip('ax_1 ax_2 ax_3 ax_mp itru ax_gen ax_4 ax_5 ax_6 ax_7 ax_10 ax_11 ax_12 elab ax_8 peano1 peano2 peano5 theid the0 addeq muleq add0 addS mul0 mulS'.split(), 'pa1 pa2 pa3 paMP paTru paGen pa4 pa5 pAx6 pAx7 pa10 pa11 pAx12Raw pElab pAx8 pPeano1 pPeano2 pPeano5 pTheid pThe0 pAddEq pMulEq pAdd0 pAddS pMul0 pMulS'.split()))
NAMED = "do {\n  (def mvar-sort @ match-fn @ (mvar s _) s)\n  (def (named e) (refine e) (map (fn (v) (set! v @ dummy! (mvar-sort v))) (get-mvars)))\n};\n"
GUARDS = {'ax_6':'a','elab':'a','peano1':'a','peano2':'a b','theid':'a','add0':'a','addS':'a b','mul0':'a','mulS':'a b'}


def main():
    ds=capture(); key={v[1]: (PRIM[v[1]] if v[0]=='term' else name(v[1])) for v in ds}
    log=(D/'signature/capture.log').read_text(); axes=[parse(s) for s in re.findall(r'^info: (\(axiom .+\))$',log,re.M)]
    if {a[1] for a in axes}!=set(INTERFACE) or len(axes)!=26: raise ValueError('source axioms differ')
    def pp(e):
        if isinstance(e,str): return e
        f=key[e[0]]; cs=list(map(pp,e[1:]))
        if f=='wi': return '('+' -> '.join(cs)+')'
        if f=='wceq': return '('+' = '.join(cs)+')'
        if f=='wn': return '(~'+cs[0]+')'
        if f=='wtru': return 'T.'
        return '('+' '.join([f,*cs])+')' if cs else f
    defs=[]; pfs=[]
    for _,n,bs,hyps,val in axes:
        args=[]; proofargs=[]
        for b in bs:
            if len(b)==2: args.append('{'+b[0]+': set}')
            else: args.append('('+b[0]+': '+('wff' if b[1]=='wff' else 'class')+''.join(' '+v for v in b[2])+')')
        for b in bs:
            if b[1]=='nat' and len(b)==3: args.append('(g'+b[0]+': $ pNat '+b[0]+' $)')
        proofargs.extend('g'+k for k in GUARDS.get(n,'').split())
        for i,(_,h) in enumerate(hyps):
            args.append('(hyp'+str(i)+': $ '+pp(h)+' $)'); proofargs.append('hyp'+str(i))
        t='theorem I'+n+' '+' '.join(args)+': $ '+pp(val)+' $'; defs.append(t+';')
        tag=INTERFACE[n]; pf='('+ ' '.join([tag,*proofargs])+')' if proofargs else tag
        pfs.append('pub '+t+" = (named '"+pf+');')
    for ext,lines in [('mm0',defs),('mm1',pfs)]:
        imports=''.join(f'import "{k}.{ext}";\n' for k in ['signature/all','logic/ind','schema/schema','ops/recognition'])+(NAMED if ext=='mm1' else ''); (D/f'interpretation.{ext}').write_text(imports+'\n'+'\n'.join(lines)+'\n')
    # Uniform pNat guards are part of the interface, so only "Unused hypothesis" warnings are tolerated
    p=subprocess.run([BIN/'mm0-rs','compile','-s',D/'interpretation.mm1',D/'interpretation.mmb'],capture_output=True,text=True)
    out=re.sub(r'\x1b\[[0-9;]*m','',p.stdout+p.stderr); print(out)
    bad=[l for l in out.splitlines() if re.match(r'(warning|error)',l) and 'Unused hypothesis' not in l]
    if p.returncode or bad: raise SystemExit('compile failed: '+'; '.join(bad))
    subprocess.run([BIN/'mm0-rs','join',D/'interpretation.mm0',D/'interpretation.flat.mm0'],check=True)
    if basis((D.parent/'R0.2b/basis/set.mm0').read_text())!=basis((D/'interpretation.flat.mm0').read_text()): raise SystemExit('primitive/axiom list differs from set.mm0 minus ax_ac')
    with (D/'interpretation.flat.mm0').open('rb') as f: subprocess.run([BIN/'mm0-c',D/'interpretation.mmb'],stdin=f,check=True)


if __name__=='__main__': main()
