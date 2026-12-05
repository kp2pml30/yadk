"""Measure independent fresh processes and check residue mutations."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
BIN=HERE.parents[3]/'tools/bin'

def run(d, tag, argv, inp=None, negative=False):
    with (d/(tag+'.log')).open('ab') as log:
        start=time.monotonic_ns(); p=subprocess.Popen(argv,stdout=log,stderr=log,stdin=inp)
        _,s,ru=os.wait4(p.pid,0); ms=(time.monotonic_ns()-start)/1e6; p.returncode=os.waitstatus_to_exitcode(s)
    if (p.returncode==0)==negative: raise RuntimeError((d,tag,p.returncode))
    return ms,ru.ru_maxrss,p.returncode

def main():
    os.environ['RUST_MIN_STACK']='67108864'
    for name in sys.argv[1:]:
        stem=name.removeprefix('minus1-'); family='minus1' if stem!=name else 'dense'
        op=stem[:3] if stem!='base' else 'add'; n=int(stem[3:]) if stem!='base' else 0
        d=HERE/name; d.mkdir(exist_ok=True)
        with (d/'samples.tsv').open('w',buffering=1) as f:
            w=csv.writer(f,delimiter='\t'); w.writerow(['phase','ms','peak_KiB','exit'])
            def sample(tag,argv,inp=None,negative=False):
                r=run(d,tag,argv,inp,negative); w.writerow([tag,*r]); return r[0]
            sample('generate',[sys.executable,HERE/'ordgen.py',d,op,str(n),family])
            rs=BIN/'mm0-rs'; mmb=d/'o.mmb'
            sample('join',[rs,'join',d/'o.mm0',d/'flat.mm0']); sample('compile',[rs,'compile','-W','-s',d/'o.mm1',mmb])
            times=[]
            for k in range(12):
                with (d/'flat.mm0').open('rb') as inp: times.append(sample('warm' if not k else 'check',[BIN/'mm0-c',mmb],inp))
            if n:
                base,last=(d/'flat.mm0').read_text().rsplit(' = ',1); wrong=base+' = w0 ('+last.split(' $')[0]+') $;\n'
                (d/'wrong.mm0').write_text(wrong)
                with (d/'wrong.mm0').open('rb') as inp: sample('wrong',[BIN/'mm0-c',mmb],inp,True)
            print(name,mmb.stat().st_size,statistics.median(times[1:]),flush=True)

if __name__=='__main__':main()
