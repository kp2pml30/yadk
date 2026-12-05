"""Combine prior wall samples with dedicated GNU time RSS samples (no Python fork floor)."""
import csv
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE.parents[2] / 'tools/bin'
path = Path(sys.argv[1]).resolve()
with (path / 'raw.tsv').open() as f:
    wall = list(csv.DictReader(f,delimiter='\t'))
with (path/'rss.tsv').open('x') as raw, (path/'resources.tsv').open('x') as out, (path/'rss.log').open('wb') as log:
    wr = csv.writer(raw,delimiter='\t'); ws = csv.writer(out,delimiter='\t')
    wr.writerow(['mode','N','phase','sample','KiB']); ws.writerow('mode N bytes compile_ms compile_peak_KiB check_ms check_peak_KiB'.split())
    for mode,n in dict.fromkeys((r['mode'],r['N']) for r in wall):
        d=path/f'{mode}-{n}'; m=d/'m.mmb'; row=[mode,n,m.stat().st_size]; times=[]
        for phase in ('compile','check'):
            subset=[r for r in wall if (r['mode'],r['N'],r['phase'])==(mode,n,phase)]
            row.append(f"{statistics.median(float(r['wall_ms']) for r in subset):.3f}")
            rss=[]
            for i in range(3):
                meter = d/f'{phase}-{i}.rss'
                cmd = [shutil.which('time'), '-f', '%M', '-o', meter]
                cmd += [BIN/'mm0-rs','compile','-W','-s',d/'m.mm1',d/'rss.mmb'] if phase=='compile' else [BIN/'mm0-c',m]
                with (d/'flat.mm0').open('rb') as inp:
                    subprocess.run(cmd,stdin=inp,stdout=log,stderr=log,check=True)
                val=int(meter.read_text()); rss.append(val); wr.writerow([mode,n,phase,i,val])
            row.append(max(rss))
        ws.writerow(row); out.flush(); print(*row,sep='\t',flush=True)
