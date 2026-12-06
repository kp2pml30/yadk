#!/usr/bin/env bash
# Memory-capped, serialized mc.sh run with an RSS timeline (wip/X3/logs/$TAG.rss: secs KiB last-log-line).
# Usage: TAG=name [TMO=s] [MC_CPU=n] [OVERLAY=..] wip/X3/mrun.sh x/main [mm0-rs args]
set -uo pipefail
cd "$(dirname "$0")/../.."
tag=${TAG:-run}
out=wip/X3/logs; mkdir -p "$out"
rss=$out/$tag.rss; log=$out/$tag.log
mlog=logs/last.$(basename "${OVERLAY:-main}").$(echo "$1" | tr / _).log
: > "$rss"
(
  t0=$(date +%s)
  while sleep 2; do
    for p in $(pgrep -u "$USER" -x mm0-rs); do
      [[ $(readlink /proc/$p/cwd) == "$PWD" ]] || continue
      echo "$(( $(date +%s) - t0 )) $(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null) $(tail -1 "$mlog" 2>/dev/null)" >> "$rss"
    done
  done
) &
sp=$!
flock build/xmain.lock systemd-run --user --scope -q -p MemoryMax=22G -p MemorySwapMax=0 \
  /run/current-system/sw/bin/time -f 'peak %M KiB, %e s' \
  env TMO="${TMO:-3000}" MC_CPU="${MC_CPU:-7}" ${MC:-./mc.sh} "$@" 2>&1 | tee "$log" | tail -15
kill $sp
sort -k2 -n "$rss" | tail -1 | sed 's/^/max rss sample: /'
