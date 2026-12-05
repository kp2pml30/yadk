"""Attach a checked set/natural existence witness to a generated machine endpoint."""
import argparse
import os
from pathlib import Path
from gen import Emit, HERE

p=argparse.ArgumentParser();p.add_argument('steps',type=int);p.add_argument('machine',type=Path);p.add_argument('out',type=Path);args=p.parse_args()
n=args.steps; src=args.machine.resolve(); d=args.out.resolve(); d.mkdir(exist_ok=False)
e=Emit(n,d,True); val=e.num((n+1)//2)
goal=(src/'m.mm0').read_text().rsplit('theorem endpoint : $ ',1)[1].split(' $;',1)[0]
for ext in ['mm0','mm1']:
    lines=[f'import "{os.path.relpath(src / ("m."+ext),d)}";',f'import "{os.path.relpath(HERE / ("bridge."+ext),d)}";']
    proof='mNZZero'
    if ext=='mm1':
        for k in range(((n+1)//2).bit_length()):
            base="'mNZSucc" if not k else f"'(rsyl (nw{k-1}) (nw{k-1}))"
            lines.append(f'theorem nw{k} (A: class): $ mNZ A -> mNZ (w{k} A) $ = {base};')
        for k in reversed(range(((n+1)//2).bit_length())):
            if ((n+1)//2) >> k & 1: proof=f'(nw{k} {proof})'
    statement=f'theorem concrete : $ ({goal}) /\\ mNZ ({val}) $'
    lines.append(statement+';' if ext=='mm0' else 'pub '+statement+f" = '(iani endpoint {proof});")
    (d/f'concrete.{ext}').write_text('\n'.join(lines)+'\n')
