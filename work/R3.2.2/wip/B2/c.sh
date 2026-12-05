#!/usr/bin/env bash
# compile a module of wip/B2 and print condensed errors
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2
OVERLAY=wip/B2 ./mc.sh "$1" 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -v '^\s*$' | grep -v '^\s*|\s*$' | head -${2:-40}
