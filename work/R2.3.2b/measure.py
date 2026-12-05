"""Compare the complete joined certificates on this host; never write the baseline."""
import re
import statistics
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BIN = ROOT / '../../tools/bin'
OUT = ROOT / 'build/metrics'
OUT.mkdir(parents=True, exist_ok=True)


def sources(entry):
    todo, seen = [entry], set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        for dep in re.findall(r'^import "([^"/]+\.mm1)";', f.read_text(), re.M):
            todo.append(f.with_name(dep))
    return '\n'.join(f.read_text().rstrip('\n') for f in sorted(seen)), len(seen)


for tag, entry, spec, stripped in [
    ('R2.3.2', ROOT / '../R2.3.2/yair/verified.mm1', ROOT / '../R2.3.2/build/verified.flat.mm0', ROOT / '../R2.3.2/build/verified.s.mmb'),
    ('R2.3.2b', ROOT / 'yair/verified.mm1', ROOT / 'build/verified.flat.mm0', ROOT / 'build/verified.s.mmb'),
]:
    normal = OUT / (tag + '.mmb')
    log = OUT / (tag + '.log')
    with log.open('wb') as out:
        start = time.perf_counter()
        subprocess.run(['time', '-f', '%M', '-o', OUT / (tag + '.rss'), BIN / 'mm0-rs', 'compile', '-W', entry, normal], stdout=out, stderr=out, check=True)
        compile_sec = time.perf_counter() - start
        runs = []
        with spec.open('rb') as interface:
            for _ in range(101):
                interface.seek(0)
                start = time.perf_counter()
                subprocess.run([BIN / 'mm0-c', stripped], stdin=interface, stdout=out, stderr=out, check=True)
                runs.append(1000 * (time.perf_counter() - start))
    text, count = sources(entry)
    print(f'{tag}: {count} modules, {len(text.splitlines())} MM1 lines, {len(re.findall(r"(?m)^\s*(?:pub )?theorem ", text))} theorems, '
          f'{len(spec.read_text().splitlines())} joined lines, {normal.stat().st_size} normal / {stripped.stat().st_size} stripped bytes, '
          f'{compile_sec:.3f}s compile, {(OUT / (tag + ".rss")).read_text().strip()} KiB max RSS, '
          f'{statistics.mean(runs[1:]):.3f} ms mean / {statistics.median(runs[1:]):.3f} ms median checker wall clock (100 fresh processes)')
