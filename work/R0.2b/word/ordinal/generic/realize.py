"""Turn arbitrary-representative arithmetic certificates into explicit witnesses."""
from pathlib import Path

HERE=Path(__file__).resolve().parent

def conj(parts): return '('+' /\\ '.join(parts)+')'

def joins(ps,cmd):
    result=ps[0]
    for p in ps[1:]:result=f'({cmd} {result} {p})'
    return result

def proj(i,n):
    if n==1:return 'Lid'
    if i==n-1:return 'anr'
    if n==2:return 'anl'
    return f'(anwl {proj(i,n-1)})'

def sources(lib):
    s=[f'import "{lib}.mm0";']; p=[f'import "{lib}.mm1";']; vs='abmqurt'; V=vs.upper(); names=' '.join(V)
    for op,rel in [('P','zPlus'),('T','zTimes')]:
        literals=[f'(zNat {x} /\\ {x} = {X})' for x,X in zip(vs,V)]
        facts=[f'{rel} a b t','zTimes m q u','zPlus u r t','r es. m'];goal=f'actual{op} {names}'
        stmt=f'def actual{op} ({names}: class) ('+' '.join('.'+x for x in vs)+': set): wff = $ '+' '.join('E. '+x for x in vs)+' ('+conj(literals)+' /\\ '+conj(facts)+') $;'
        s.append(stmt);p.append(stmt)
        inst='hc'
        for x in vs:inst=f'(!! eal {x} {inst})'
        tags=joins([f'(anrd {proj(i,len(vs))})' for i in range(len(vs))],'iand')
        proof=f'(iand Lid (Lsyl {inst} {tags}))'
        for x in reversed(vs):proof=f'(Lsyl (!! iex {x}) {proof})'
        for _ in vs[1:]:proof=f'(exp {proof})'
        stmt=f'theorem choose{op} ('+' '.join(V)+': class) {'+' '.join(vs)+f': set}} (hc: $ cert{op} {names} $): $ '+' -> '.join([*literals,goal])+" $ = '"+proof+';';p.append(stmt)
        proof='(!! choose'+op+' '+' '.join(vs)+' hc)'
        for x in vs:proof=f'(!! eex {x} {proof} h{x})'
        hs=' '.join(f'(h{x}: $ mNZ {x.upper()} $)' for x in vs)
        stmt=f'theorem materialize{op} ({names}: class) {hs} (hc: $ cert{op} {names} $): $ {goal} $';s.append(stmt+';');p.append('pub '+stmt+" = (fresh '"+proof+');')
    return s,p

if __name__=='__main__':
    for ext,ls in zip(['mm0','mm1'],sources('../../../mod-cert/certificate')):(HERE/f'realize.{ext}').write_text('\n'.join(ls)+'\n')
