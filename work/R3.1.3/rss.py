"""rss.py LABEL LOG CMD...: run CMD (output to LOG, `-` to inherit); print wall time and peak RSS, exit with its status."""
import resource
import subprocess
import sys
import time

label, log, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
start = time.monotonic()
if log == '-':
    rc = subprocess.run(cmd).returncode
else:
    with open(log, 'w') as f:
        rc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT).returncode
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f'{label}: {time.monotonic() - start:.3f} s, peak RSS {rss} KiB', flush=True)
sys.exit(rc)
