#!/usr/bin/env bash
# compile wip/S bk/src and show errors
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2
timeout 300 env OVERLAY=wip/S ./mc.sh bk/${1:-src} >/dev/null 2>&1
grep -v "^elab" build/last.S.${1:-src}.log | sed 's/\x1b\[[0-9;]*m//g' | grep -B2 -A14 "^error" | head -${2:-60}
tail -3 build/last.S.${1:-src}.log | sed 's/\x1b\[[0-9;]*m//g'
