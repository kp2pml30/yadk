"""Interleave existing PA numeric MMBs and ZF circuit MMBs without modifying them."""
from itertools import product
from pathlib import Path
from statistics import median
import random
import subprocess
import sys
import time
from bench import C
from word import HERE


def main(out):
    out.mkdir(exist_ok=False); pa=HERE.parents[1]/'R0.3/word'; cases={}
    for fam,op in [('empty','add'),*product(('dense','minus1'),('add','mul'))]:
        base=pa/(f'{fam}-{op}-bit-8' if fam!='empty' else 'control-add-bit-0'); zf=HERE/'final'/f'{fam}-{op}'
        cases[f'{fam}-{op}-PA']=(base.with_suffix('.mmb'),base.with_suffix('.mm0'))
        cases[f'{fam}-{op}-ZF']=(zf/'circuit.mmb',zf/'flat.mm0')
    rng=random.Random(264); samples={k:[] for k in cases}
    with (out/'samples.tsv').open('w') as raw:
        print('case\trep\tms',file=raw)
        for rep in range(-1,11):
            order=list(cases); rng.shuffle(order)
            for key in order:
                mmb,spec=cases[key]
                with spec.open('rb') as f:
                    t=time.perf_counter_ns(); subprocess.run([C,mmb],stdin=f,check=True); ms=(time.perf_counter_ns()-t)/1e6
                print(key,rep,ms,sep='\t',file=raw)
                if rep>=0: samples[key].append(ms)
    with (out/'summary.tsv').open('w') as f:
        print('case\tstripped_B\tmedian_C_ms',file=f)
        for k,(m,_) in cases.items(): print(k,m.stat().st_size,f'{median(samples[k]):.4f}',sep='\t',file=f)


if __name__=='__main__': main(Path(sys.argv[1]))
