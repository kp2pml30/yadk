import re
import subprocess
import sys
from pathlib import Path

D = Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'transport'))
from transport import parse

BIN = D.parents[2]/'tools/bin'
PRIM = dict(im='wi',not_='wn',tru='wtru',al='pAll',eq='wceq',ab='pAb',el='pEl',d0='mz',suc='ms',the='pThe',add='pAdd',mul='pMul')
PRIM['not'] = PRIM.pop('not_')


def capture():
    p = subprocess.run([BIN/'mm0-rs','compile','-W','-s',D/'dump.mm1',D/'source.mmb'],capture_output=True,text=True)
    text = re.sub(r'\x1b\[[0-9;]*m','',p.stdout+p.stderr)
    (D/'capture.log').write_text(text); p.check_returncode()
    rows = [parse(s) for s in re.findall(r'^info: (\((?:term|def) .+\))$',text,re.M)]
    if len({r[1] for r in rows}) != len(rows): raise ValueError('duplicate declaration')
    return rows


def name(s):
    return 'pa' + s[:1].upper() + s[1:]


def translate(ds):
    names = dict(PRIM); out=[]
    for kind,n,args,ret,*body in ds:
        if kind=='term':
            if n not in PRIM: raise ValueError(f'unknown primitive: {n}')
            continue
        vis,dummies,value = body
        if not value: raise ValueError(f'no body for {n}')
        new = name(n)
        if new in names.values(): new='pa_'+n
        variables = {a[0]:f'v{i}' for i,a in enumerate(args+dummies)}
        formals=[]
        for a in args:
            v=variables[a[0]]
            if len(a)==2:
                if a[1]!='nat': raise ValueError('unsupported bound sort')
                formals.append('{%s: set}'%v)
            else: formals.append('(%s: %s%s)'%(v, 'wff' if a[1]=='wff' else 'class',''.join(' '+variables[x] for x in a[2])))
        for a in dummies:
            if a[1]!='nat': raise ValueError('unsupported dummy sort')
            formals.append('{.%s: set}'%variables[a[0]])
        def expr(e):
            if isinstance(e,str): return variables[e]
            key=names[e[0]]; children=list(map(expr,e[1:]))
            if key in ('wi','wceq'): return '('+children[0]+{'wi':' -> ','wceq':' = '}[key]+children[1]+')'
            if key=='wn': return '(~'+children[0]+')'
            if key=='wtru': return 'T.'
            return '('+' '.join([key,*children])+')' if children else key
        typ={'wff':'wff','set':'class','nat':'class'}[ret[0]]+' mod'.replace(' mod','')+''.join(' '+variables[x] for x in ret[1]); rhs=expr(value)
        names[n]=new; out.append('def '+new+' '+' '.join(formals)+': '+typ+' = $ '+rhs+' $;')
    return '\n'.join(out)+'\n'


if __name__=='__main__':
    ds=capture(); text=translate(ds)
    for ext in ('mm0','mm1'):
        (D/f'all.{ext}').write_text(f'import "../ops/ops.{ext}";\nimport "../binders/binders.{ext}";\n'+text)
