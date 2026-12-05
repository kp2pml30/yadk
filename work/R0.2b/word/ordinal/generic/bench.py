"""Generate, compile, verify and sample relational checksums in fresh processes."""
import csv
import statistics
import sys
import os
from pathlib import Path
import argparse
from checksum import HERE, corpus, num
sys.path.insert(0,str(HERE.parent))
from measure import run, BIN

def bench(name,final):
    stem=name.removeprefix('minus1-'); family='dense' if stem==name else 'minus1';op=stem[:3] if stem!='base' else 'add';n=int(stem[3:]) if stem!='base' else 0
    d=HERE/name;d.mkdir(exist_ok=True); rs=BIN/'mm0-rs';c=BIN/'mm0-c';base='final' if final else 'o';mmb=d/(base+'.mmb');flat=d/(base+'.flat.mm0')
    with (d/(base+'.tsv')).open('w',buffering=1) as raw:
        w=csv.writer(raw,delimiter='\t'); w.writerow(['phase','wall_ms','peak_KiB','exit'])
        def phase(tag,argv,inp=None,negative=False):
            r=run(d,base+'-'+tag,argv,inp,negative);w.writerow([tag,*r]);return r[0]
        phase('generate',[sys.executable,HERE/('wrap.py' if final else 'checksum.py'),d,op,str(n),family]);phase('join',[rs,'join',d/(base+'.mm0'),flat]);phase('compile',[rs,'compile','-W','-s',d/(base+'.mm1'),mmb]); times=[]
        for i in range(12):
            with flat.open('rb') as f: times.append(phase('warm' if i==0 else 'check',[c,mmb],f))
        with flat.open('rb') as f: phase('rss',['env','time','-v',c,mmb],f)
        if n:
            a,b=corpus(n,family)[-1]; r=(a*b if op=='mul' else a+b)%(1<<64)
            before,stmt=flat.read_text().rsplit('theorem ',1)
            if final:
                from wrap import operands, final_goal
                vs=operands(op,a,b); target=final_goal(op,vs); changed=final_goal(op,vs,wrong=True)
            else:
                target=num(r);changed='w0 ('+target+')'
            assert stmt.count(target)==1
            (d/(base+'.wrong.mm0')).write_text(before+'theorem '+stmt.replace(target,changed,1))
            with (d/(base+'.wrong.mm0')).open('rb') as f: phase('wrong',[c,mmb],f,True)
        print(name,base,mmb.stat().st_size,statistics.median(times[1:]),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--final',action='store_true');ap.add_argument('cases',nargs='+');a=ap.parse_args();os.environ['RUST_MIN_STACK']='67108864'
    for name in a.cases: bench(name,a.final)
