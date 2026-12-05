#!/usr/bin/env bash
# compile P1 overlay, keep full log, show errors compactly
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2
timeout 1800 env OVERLAY=wip/P1 ./mc.sh bk/stepOp > wip/P1/notes/c.log 2>&1
tail -1 wip/P1/notes/c.log
sed 's/\x1b\[[0-9;]*m//g' build/last.P1.stepOp.log | grep -v "^elab" | grep -v "^ *[0-9]* |" | grep -v "^ *|$" | cut -c1-300 | head -${1:-80}
