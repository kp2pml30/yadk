#!/usr/bin/env bash
# regenerate and compile sum/image; errors to stdout
cd /home/kp2pml30/work/personal/ya/yadk/.local/work/R3.2.2
python3 -I wip/CI/gen/gen.py wip/CI/sum/image.mm1 || exit 1
timeout 300 env OVERLAY=wip/CI ./mc.sh sum/image > wip/CI/notes/c.log 2>&1
grep -v "= note\|^elab" build/last.CI.image.log | grep -A${1:-12} "error" | head -${2:-60}
tail -2 wip/CI/notes/c.log
