"""Recheck retained R0.3 artifacts; keep timings separate from RSS samples."""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

WORK = Path(__file__).resolve().parent
PA = WORK.parent / 'R0.3'
TOOLS = WORK.parents[1] / 'tools/bin'


def cases():
    for n in (0, 10, 100, 1000, 10000, 20000):
        yield f'replay-{n}', PA / ('holdout' if n == 20000 else 'results') / str(n) / 'machine'
    yield 'fast', PA / 'fast/fast'
    for name in ['control-add-bit-0', *(f'{family}-{op}-{route}-8'
                 for family, alt in [('dense', 'limb'), ('minus1', 'num')]
                 for op in ['add', 'mul'] for route in ['bit', alt])]:
        yield name, PA / 'word' / name


def main(dest):
    dest.mkdir(exist_ok=False)
    samples = {}
    rng = random.Random(302)
    with (dest / 'samples.tsv').open('w') as out:
        rows = csv.writer(out, delimiter='\t')
        rows.writerow(['case', 'rep', 'bytes', 'check_ms', 'check_peak_KiB'])
        for rep in range(12):  # first round is a warmup
            batch = list(cases())
            rng.shuffle(batch)
            for name, stem in batch:
                cert = stem.with_suffix('.mmb')
                cmd = [TOOLS / 'mm0-c', cert]
                with stem.with_suffix('.mm0').open('rb') as spec:
                    start = time.perf_counter_ns()
                    subprocess.run(cmd, stdin=spec, check=True)
                    ms = (time.perf_counter_ns() - start) / 1e6
                    spec.seek(0)
                    peak = subprocess.run([shutil.which('time'), '-f', '%M', *cmd],
                                          stdin=spec, capture_output=True, check=True)
                    rss = int(peak.stderr.decode().strip())
                if rep:
                    samples.setdefault(name, []).append((ms, rss))
                    rows.writerow([name, rep, cert.stat().st_size, f'{ms:.6f}', rss])
    print('case\tbytes\tmedian_check_ms\tmedian_peak_KiB\tmax_peak_KiB')
    for name, stem in cases():
        ms, rss = zip(*samples[name])
        print(name, stem.with_suffix('.mmb').stat().st_size, f'{statistics.median(ms):.4f}',
              statistics.median(rss), max(rss), sep='\t')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
