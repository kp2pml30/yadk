#!/usr/bin/env bash
# Compile R3.2.3/<module> with the X2 overlay on CPU 9; print errors without colors
cd "$(dirname "$0")/../../.."
MC_CPU=9 OVERLAY=wip/X2 ./mc.sh "$@" > /dev/null 2>&1; rc=$?
log=logs/last.X2.$(echo "$1" | tr / _).log
sed 's/\x1b\[[0-9;]*m//g' "$log" | grep -v '^elab' | grep -A12 -E '^(error|warning)' | head -${LINES_OUT:-60}
sed 's/\x1b\[[0-9;]*m//g' "$log" | tail -1
exit $rc
