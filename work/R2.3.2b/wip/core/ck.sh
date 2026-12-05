#!/usr/bin/env bash
f=$1; b=build/$(basename "$f" .mm1).mmb
../../../../tools/bin/mm0-rs compile -W "$f" "$b" 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -v '^elab' | head -${2:-60}
