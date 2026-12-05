"""Read mm0-rs's elaborated proof thunks, including substitutions and conversions."""
import re
import subprocess
from pathlib import Path

D = Path(__file__).resolve().parent
MM = D.parents[2] / 'tools/bin/mm0-rs'
PEANO = D.parents[2] / 'third-party/mm0/examples/peano.mm1'
RING = 'add02 add01 addS2 addS1 addSass add12 add11 add22 addcom addass addlass addrass add4 mul02 mul01 mulS2 mulS1 mulcom mul12 mul11 mul22 mul21 muladd addmul mulass mullass mulrass'.split()
BITS = 'b00 b10 b0mul21 b0mul22 b1mul21 sucb0 sucb1 addb00 addb01 addb10 addb11'.split()

def parse(text):
    frames = [[]]
    for t in re.findall(r'\(|\)|[^\s()]+', text):
        if t == '(':
            frames.append([])
        elif t == ')' and len(frames) > 1:
            n = frames.pop(); frames[-1].append(n)
        elif t == ')': raise ValueError(text[:100])
        else: frames[-1].append(t)
    if len(frames) != 1 or len(frames[0]) != 1: raise ValueError(text[:100])
    return frames[0][0]

def roots(node):
    if isinstance(node,list) and node:
        yield node[0]
        for n in node[1:]: yield from roots(n)

def source(names, src=PEANO, leaves=()):
    if not all(re.fullmatch(r'\w+', n) for n in [*names,*leaves]): raise ValueError('invalid symbol')
    driver = D / 'export.mm1'
    driver.write_text(f'import "{src}";\n' +
        'do { (def (emit n pf) (def d (get-decl n)) (display (->string (list n (nth 2 d) (nth 3 d) (nth 4 d) (if pf ((nth 6 d)) ())))))\n' +
        '(map (fn (n) (emit n #t)) \'(' + ' '.join(names) + '))\n' +
        '(map (fn (n) (emit n #f)) \'(' + ' '.join(leaves) + ')) };\n')
    run = subprocess.run([MM,'compile','-W','-s',driver,D/'export.mmb'],capture_output=True,text=True)
    raw = re.sub(r'\x1b\[[0-9;]*m','',run.stdout + run.stderr)
    (D/'export.log').write_text(raw)
    run.check_returncode()
    ds = [parse(m[1]) for m in re.finditer(r'^info: (\(.*\))$',raw,re.M)]
    ds = [d for d in ds if d and d[0] in (*names,*leaves)]
    if len(ds) != len(names)+len(leaves): raise ValueError('missing exported declarations')
    return {n: d for n,*d in ds}

if __name__ == '__main__':
    ds = source(RING + BITS)
    print(sorted({n for d in ds.values() for n in roots(d[3][1]) if isinstance(n,str)}))
