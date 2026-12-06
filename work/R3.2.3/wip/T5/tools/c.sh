#!/usr/bin/env bash
# compile a module with the T5 overlay; errors (warnings dropped) in wip/T5/tools/err.txt
cd /home/kp2pml30/work/personal/ya/yadk/work/R3.2.3
m=${1:-bk/stepOp}
MC_CPU=11 OVERLAY=wip/T5 TMO=${TMO:-1200} ./mc.sh $m > /dev/null 2>&1; rc=$?
grep -v "^elab" logs/last.T5.$(echo $m | tr / _).log | sed 's/\x1b\[[0-9;]*m//g' |
  awk '/^(error|warning)/{keep = ($0 ~ /^error/ || $0 ~ /sorry/)} keep' > wip/T5/tools/err.txt
head -c ${2:-4000} wip/T5/tools/err.txt
echo; echo "rc=$rc"
