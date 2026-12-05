"""Generate fresh machine artifacts and collect Linux per-process wall time and peak RSS."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BIN = HERE.parents[2] / 'tools/bin'


def sample(cmd, out, inp=None):
    start = time.monotonic_ns()
    p = subprocess.Popen(cmd, stdin=inp, stdout=out, stderr=out)
    _, status, ru = os.wait4(p.pid, 0)
    elapsed = (time.monotonic_ns() - start) / 1e6
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, round(elapsed, 4), ru.ru_maxrss


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out', type=Path)
    ap.add_argument('--reps', type=int, default=3)
    args = ap.parse_args(); p = args.out.resolve(); p.mkdir(exist_ok=False)
    with (p / 'raw.tsv').open('w', buffering=1) as f, (p/'commands.log').open('wb') as log:
        tab = csv.writer(f, delimiter='\t'); tab.writerow(['mode','N','phase','rep','wall_ms','peak_KiB','mmb_bytes','exit'])
        for mode in ['replay', 'fast']:
            for n in [0,1,5,10,100,1000,10000,20000] + ([10**11] if mode=='fast' else []):
                d = p/f'{mode}-{n}'
                def run(phase, idx, cmd, inp=None, positive=True):
                    log.write((' '.join(map(str,cmd)) + (' < '+inp.name if inp else '')+'\n').encode()); log.flush()
                    ret,ms,rss = sample(cmd,log,inp)
                    size = (d/'m.mmb').stat().st_size if (d/'m.mmb').exists() else ''
                    tab.writerow([mode,n,phase,idx,ms,rss,size,ret]); f.flush()
                    if (ret==0) != positive: raise RuntimeError((mode,n,phase,ret))
                run('gen',0,[sys.executable,HERE/'gen.py',str(n),d] + (['--fast'] if mode=='fast' else []))
                run('join',0,[BIN/'mm0-rs','join',d/'m.mm0',d/'flat.mm0'])
                for i in range(args.reps):
                    run('compile',i,[BIN/'mm0-rs','compile','-W','-s',d/'m.mm1',d/'m.mmb'])
                for i in range(11):
                    with (d/'flat.mm0').open('rb') as inp: run('check',i,[BIN/'mm0-c',d/'m.mmb'],inp)
                if n in (5,10**11):
                    src = (d/'flat.mm0').read_text(); prefix,goal = src.rsplit('theorem endpoint',1)
                    old,new = ('<-> ~T.', '<-> T.') if n%2 else ('<-> T.', '<-> ~T.')
                    assert old in goal
                    bad=d/'wrong.mm0'; bad.write_text(prefix+'theorem endpoint'+goal.replace(old,new,1))
                    with bad.open('rb') as inp: run('wrong-pc',0,[BIN/'mm0-c',d/'m.mmb'],inp,False)
                    # Corrupt just the live register clause, not the control condition.
                    from gen import Emit
                    h=Emit(n,d,mode=='fast'); old=h.num((n+1)//2); new=h.num((n+1)//2+1)
                    assert goal.count('= '+old)==2
                    bad=d/'wrong-register.mm0'; bad.write_text(prefix+'theorem endpoint'+goal.replace('= '+old,'= '+new))
                    with bad.open('rb') as inp: run('wrong-register',0,[BIN/'mm0-c',d/'m.mmb'],inp,False)
                print(mode,n,(d/'m.mmb').stat().st_size,flush=True)

if __name__=='__main__': main()
