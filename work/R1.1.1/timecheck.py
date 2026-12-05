"""Measure full fresh processes, including process start, with a monotonic clock."""
from pathlib import Path
from statistics import median
from subprocess import run
from time import perf_counter
import sys

build = Path(sys.argv[1])
rs, checker = '../../tools/bin/mm0-rs', '../../tools/bin/mm0-c'
t0 = perf_counter()
run([rs, 'compile', '-W', '-s', 'model.mm1', build / 'model.mmb'], check=True)
compile_seconds = perf_counter() - t0
run([rs, 'join', 'model.mm0', build / 'model.flat.mm0'], check=True)
times = []
for _ in range(11):
    with (build / 'model.flat.mm0').open('rb') as inp:
        t0 = perf_counter()
        run([checker, build / 'model.mmb'], stdin=inp, check=True)
        times.append(perf_counter() - t0)
print(f"stripped_bytes={(build / 'model.mmb').stat().st_size} "
      f"compile_seconds={compile_seconds:.3f} mm0_c_median_ms={1000 * median(times):.3f} (11 fresh processes)")
