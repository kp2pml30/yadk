#!/usr/bin/env bash
S=/home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2/wip/P0/P0s
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2
timeout 1800 env OVERLAY=wip/P0/P0s ./mc.sh bk/flow > $S/c1.txt 2>&1; rc=$?
command grep -v "^elab" build/last.P0s.flow.log | sed 's/\x1b\[[0-9;]*m//g' > $S/log.txt
echo "rc=$rc"; command grep -E "^(error|warning)" $S/log.txt | head -30; tail -1 $S/c1.txt
