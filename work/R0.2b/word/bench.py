"""Measure the checker on full, stripped, closed 64-wire results."""
import csv
import random
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path
from circuit import emit
from word import HERE, corpus

TOOLS = HERE.parents[2] / 'tools/bin'
RS, C = TOOLS / 'mm0-rs', TOOLS / 'mm0-c'


def invoke(cmd, log, stdin=None, success=True):
    t=time.perf_counter_ns()
    with log.open('wb') as f:
        p=subprocess.run(cmd,input=stdin,stdout=f,stderr=f)
    elapsed=(time.perf_counter_ns()-t)/1e6
    if (p.returncode==0)!=success: raise RuntimeError(f'{p.returncode}: {log}')
    return elapsed,p.returncode


def main(out):
    out.mkdir(exist_ok=False)
    table={}; samples=[]; manifest=[]; controls=[]
    trials=[('empty','add',[])]+[(fam,op,corpus(fam,8)) for fam in ('dense','minus1') for op in ('add','mul')]
    for fam,op,pairs in trials:
        key=f'{fam}-{op}'; d=out/key; t=time.perf_counter_ns(); emit(d,op,pairs); gen=(time.perf_counter_ns()-t)/1e6
        source=d/'circuit.mm1'; spec=d/'circuit.mm0'; flat=d/'flat.mm0'; mmb=d/'circuit.mmb'
        tm,_=invoke([RS,'compile','-W','-s',source,mmb],d/'compile.log')
        invoke([RS,'join',spec,flat],d/'join.log'); content=flat.read_bytes()
        invoke([C,mmb],d/'warm.log',content)
        table[key]=(len(pairs),mmb.stat().st_size,tm,gen,mmb,content)
        print(f'Checked {key}: {mmb.stat().st_size} bytes',flush=True)
        for i,(a,b) in enumerate(pairs):
            value=(a+b if op=='add' else a*b) % (1<<64)
            manifest.append([key,i,*map(lambda v:f'{v:016x}',(a,b,value))])
        if pairs:
            # Change only output lane 0 of public endpoint 0, not the definition or proof.
            def wrong(s):
                return re.sub(r'(theorem wResult0: \$ \(+)(~?)(w0Out0\b)',lambda m:m[1]+('' if m[2] else '~')+m[3],s,count=1)
            wrong_spec=wrong(content.decode()); assert wrong_spec!=content.decode()
            _,code=invoke([C,mmb],d/'negative-check.log',wrong_spec.encode(),False)
            controls.append([key,'C-rejects-flipped-output',code]); (d/'wrong.flat.mm0').write_text(wrong_spec)
            if fam=='dense':
                sourcefile=source.read_text(); wrong_source=wrong(sourcefile); assert wrong_source!=sourcefile
                (d/'wrong.mm1').write_text(wrong_source)
                _,rc=invoke([RS,'compile','-W','-s',d/'wrong.mm1',d/'wrong.mmb'],d/'negative-compile.log',success=False)
                controls.append([key,'rs-rejects-flipped-goal-with-original-proof',rc])
    rng=random.Random(0x64)
    for rep in range(11):
        keys=list(table); rng.shuffle(keys)
        for key in keys:
            n,size,tm,gen,mmb,content=table[key]; elapsed,_=invoke([C,mmb],mmb.parent/f'check-{rep}.log',content)
            samples.append([key,rep,elapsed])
    def store(name,cols,rows):
        with (out/name).open('w') as f:
            w=csv.writer(f,delimiter='\t'); w.writerow(cols); w.writerows(rows)
    store('operands.tsv',['case','ix','a','b','result'],manifest)
    store('controls.tsv',['case','control','exit'],controls)
    store('check.tsv',['case','rep','ms'],samples)
    rows=[]
    for key,(n,size,compile_ms,gen_ms,_,_) in table.items():
        times=[t for k,_,t in samples if k==key]; rows.append([key,n,size,round(gen_ms,3),round(compile_ms,3),round(statistics.median(times),4),round(min(times),4),round(max(times),4)])
    store('summary.tsv',['case','n','stripped_B','gen_ms','compile_ms','median_C_ms','min_C_ms','max_C_ms'],rows)
    for row in rows: print(*row,sep='\t')


if __name__=='__main__': main(Path(sys.argv[1]))
