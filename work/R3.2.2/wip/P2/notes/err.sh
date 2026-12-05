#!/usr/bin/env bash
# show compile errors without code frames
cd "$(dirname "$0")/../../.."
OVERLAY=wip/P2 ./mc.sh bk/stepCtl > /dev/null 2>&1
sed 's/\x1b\[[0-9;]*m//g' build/last.P2.stepCtl.log | grep -v "^elab" | awk '/^ *[0-9]+ \|/ {next} /^ *\|/ {next} /^\.\.\./ {next} {print}' | head -${1:-80}
