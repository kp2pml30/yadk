#!/usr/bin/env bash
# show diagnostics of the given file only
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R2.3.2b
f=$1
../../tools/bin/mm0-rs compile -W "$f" wip/tsem/out.mmb 2>&1 | sed 's/\x1b\[[0-9;]*m//g' > wip/tsem/log.txt
awk -v F="$(basename $f)" '/^(error|warning)/{if (blk!="" && keep) print blk; blk=$0; keep=0; next} {blk=blk "\n" $0; if (index($0,F":")>0) keep=1} END{if (keep) print blk}' wip/tsem/log.txt | grep -v "^ *|* *$" | head -${2:-60}
grep "ax/thm" wip/tsem/log.txt
