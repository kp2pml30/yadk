#!/usr/bin/env bash
# show errors from last log, ANSI stripped
sed 's/\x1b\[[0-9;]*m//g' /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2/build/last.A.sem.log | grep -v '^elab' | grep -E -A${1:-12} '^error'
