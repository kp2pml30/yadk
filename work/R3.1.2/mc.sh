#!/usr/bin/env bash
# usage: mc.sh PATH.mm1 -- strict compile on one CPU, log and .mmb under build/m/<dir>_<name>; fails on any diagnostic or panic
set -uo pipefail
cd "$(dirname "$0")"
f=$1; n=$(echo "${f%.mm1}" | tr / _); o=build/m; mkdir -p $o
s=$(date +%s)
# One CPU per compile (mm0-rs import race); a different one per name so parallel agents do not share CPU 0
cpu=${MC_CPU:-$(( $(cksum <<< "$n" | cut -d' ' -f1) % $(nproc) ))}
RUST_MIN_STACK=67108864 timeout 3000 taskset -c $cpu ../../tools/bin/mm0-rs compile -W "$f" $o/$n.mmb > $o/$n.raw 2>&1
rc=$?
grep -v '^elab' $o/$n.raw | sed 's/\x1b\[[0-9;]*m//g' > $o/$n.log
d=$(grep -c -E '^(error|warning)|panicked' $o/$n.log)
echo "$f rc=$rc $(( $(date +%s) - s ))s $d diag (log $o/$n.log)"
[[ $rc == 0 && $d == 0 ]]
