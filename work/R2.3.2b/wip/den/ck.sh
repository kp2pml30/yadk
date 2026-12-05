#!/usr/bin/env bash
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b
../../tools/bin/mm0-rs compile -W wip/den/sumDen.mm1 build/den.mmb 2>&1 | sed 's/\x1b\[[0-9;]*m//g' > wip/den/log.txt
awk '/^error/{p=1} /^warning/{p=0} p' wip/den/log.txt | grep -v "^error: |-" | grep -B0 -A12 "sumDen.mm1" | head -${1:-60}
grep -c "^error: |-" wip/den/log.txt; grep "contains sorry" wip/den/log.txt | grep -o "theorem [a-zA-Z_0-9]*" | tr '\n' ' '; echo
