#!/usr/bin/env bash
# compile a module with the S3 overlay, filtered errors in wip/S3/tools/err.txt
cd /home/kp2pml30/work/personal/ya/yadk/work/R3.2.3
m=${1:-bk/flow}
MC_CPU=13 OVERLAY=wip/S3 ./mc.sh $m > /dev/null 2>&1; rc=$?
grep -v "^elab" logs/last.S3.$(echo $m | tr / _).log | sed 's/\x1b\[[0-9;]*m//g' > wip/S3/tools/err.txt
head -c ${2:-4000} wip/S3/tools/err.txt
echo; echo "rc=$rc"
