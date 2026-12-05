#!/usr/bin/env bash
sed 's/\x1b\[[0-9;]*m//g' /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2/build/last.A.sem.log | grep -v '^elab' | grep -E '^error|terms do not match|^ *--> |^[0-9 ]+\|.*[^ |]' | grep -v '^ *[0-9]* *| *\^' | cut -c1-220
