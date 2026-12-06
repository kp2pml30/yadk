#!/usr/bin/env bash
# compile a module with the T4 overlay; errors (warnings dropped) in wip/T4/tools/errm.txt
cd /home/kp2pml30/work/personal/ya/yadk/work/R3.2.3
m=${1:-bk/stepOp}
MC_CPU=11 OVERLAY=wip/T4 TMO=${TMO:-1200} ./mc.sh $m > /dev/null 2>&1; rc=$?
grep -v "^elab" logs/last.T4.$(echo $m | tr / _).log | sed 's/\x1b\[[0-9;]*m//g' |
  awk '/^(error|warning)/{keep = ($0 ~ /^error/ || $0 ~ /sorry/)} keep' > wip/T4/tools/errm.txt
head -c ${2:-4000} wip/T4/tools/errm.txt
echo; echo "rc=$rc"
