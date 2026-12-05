#!/usr/bin/env bash
# compile one module strictly and show only errors and sorry warnings
f=$1; b=build/$(basename "$f" .mm1).mmb
taskset -c 0 timeout 600 ../../tools/bin/mm0-rs compile -W "$f" "$b" 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | awk '/^(error|warning: proof uses sorry|warning: theorem)/{p=1} /^warning: Unused/{p=0} p' | head -${2:-40}
taskset -c 0 timeout 600 ../../tools/bin/mm0-rs compile -W "$f" "$b" 2>&1 | tail -1
