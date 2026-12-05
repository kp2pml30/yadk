"""Fresh-process compilation/checking and wrong-statement controls for generic and literal proofs."""
from pathlib import Path
from gen import HERE, Emit
from bench import BIN, sample
import collections
import csv
import shutil
import statistics
import subprocess
import sys

out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=False)
rows=[]
for name,src in [('existential',HERE/'uniform'),('every-fuel',HERE/'generic'),('direct',HERE/'rel-100b/rel'),('from-induction',HERE/'rel-ind-100b/rel')]:
    flat=out/(name+'.mm0');m=out/(name+'.mmb')
    with (out/(name+'.log')).open('wb') as log:
        subprocess.run([BIN/'mm0-rs','join',src.with_suffix('.mm0'),flat],stdout=log,stderr=log,check=True)
        for phase,n,cmd in [('compile',3,[BIN/'mm0-rs','compile','-W','-s',src.with_suffix('.mm1'),m]),('check',11,[BIN/'mm0-c',m])]:
            for i in range(n):
                with flat.open('rb') as f:status,ms,_=sample(cmd,log,f)
                if status:raise RuntimeError((name,phase,i,status))
                rows.append((name,phase,i,ms,None,m.stat().st_size,status))
            for i in range(3):
                rss=out/f'{name}-{phase}-{i}.rss'
                with flat.open('rb') as f:subprocess.run([shutil.which('time'),'-f','%M','-o',rss,*cmd],stdin=f,stdout=log,stderr=log,check=True)
                rows.append((name,phase+'-rss',i,None,int(rss.read_text()),m.stat().st_size,0))
        prefix,goal=flat.read_text().rsplit('theorem ',1)
        neg=[]
        if name in ('existential','every-fuel'):
            assert 'zExec0 f k' in goal;neg.append(('wrong-PC',goal.replace('zExec0 f k','zExec1 f k')))
        else:
            enc=Emit(10**11,out,True);r=enc.num(10**11//2);n=enc.num(10**11);true=f'({r}) ({n})';assert true in goal
            neg.extend([('wrong-register',goal.replace(true,f'({enc.num(10**11//2+1)}) ({n})')),('wrong-fuel',goal.replace(true,f'({r}) ({enc.num(10**11+1)})'))])
        for label,bad in neg:
            f=out/f'{name}-{label}.mm0';f.write_text(prefix+'theorem '+bad)
            with f.open('rb') as inp:status,ms,_=sample([BIN/'mm0-c',m],log,inp)
            assert status!=0;rows.append((name,label,0,ms,None,m.stat().st_size,status))
with (out/'raw.tsv').open('w') as f:
    wr=csv.writer(f,delimiter='\t');wr.writerow('case phase rep ms KiB bytes exit'.split());wr.writerows(rows)
with (out/'summary.tsv').open('w') as f:
    wr=csv.writer(f,delimiter='\t');wr.writerow('case bytes compile_median_ms compile_max_KiB check_median_ms check_max_KiB'.split())
    for name in dict.fromkeys(row[0] for row in rows):
        rr=[r for r in rows if r[0]==name];result=[name,rr[0][5]]
        for phase in ['compile','check']:
            result.extend([round(statistics.median(r[3] for r in rr if r[1]==phase),4),max(r[4] for r in rr if r[1]==phase+'-rss')]);
        wr.writerow(result);print(*result,sep='\t')
