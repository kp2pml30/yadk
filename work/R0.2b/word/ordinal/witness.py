"""Attach set-natural witnesses to the numerical endpoints, outside the timing."""
import argparse
import os
from pathlib import Path
from ordgen import HERE, bits, corpus, nest

def witness(d, op, pairs, width=64):
    bridge=os.path.relpath(HERE.parents[1]/'machine/bridge',d)
    s=[f'import "o.mm0";', f'import "{bridge}.mm0";']; p=[line.replace('mm0','mm1') for line in s]
    for i in range(2*width):
        pr='mNZSucc' if not i else f'(Lsyl nw{i-1} nw{i-1})'
        p.append(f"theorem nw{i} (x: class): $ mNZ x -> mNZ (w{i} x) $ = '{pr};")
    for k,(a,b) in enumerate(pairs):
        v=a+b if op=='add' else a*b; q,r=divmod(v,1<<width)
        for label,num in [('A',a),('B',b),('Q',q),('R',r),('Total',v)]:
            term=nest([f'w{i}' for i in bits(num)],'mz'); proof='mNZZero'
            for i in reversed(bits(num)): proof=f'(ax_mp {proof} nw{i})'
            line=f'theorem witness{label}{k}: $ mNZ ({term}) $'; s.append(line+';'); p.append('pub '+line+" = '"+proof+';')
    for ext,ls in [('mm0',s),('mm1',p)]: (d/f'nat.{ext}').write_text('\n'.join(ls)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('out',type=Path); ap.add_argument('op',choices=['add','mul']); ap.add_argument('count',type=int); ap.add_argument('family',nargs='?',default='dense',choices=['dense','minus1']); a=ap.parse_args(); witness(a.out,a.op,corpus(a.count,a.family))
