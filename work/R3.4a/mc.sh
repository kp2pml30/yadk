#!/usr/bin/env bash
# Dev helper: compile R3.4a/<module>.mm1 strictly in a private copy of the staged tree, pinned to one CPU (mm0-rs races)
# Usage: [OVERLAY=dir] [TMO=secs] ./mc.sh module [mm0-rs args]; OVERLAY's .mm1 files replace the shared R3.4a ones
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
L=../../.local/work/R3.4a
[[ -d $L/stage/R0.2b ]] || python3 -I stage.py "$L/stage"
mkdir -p "$L/dev" "$L/logs"
d=$(mktemp -d "$L/dev/mc.XXXXXX")
trap 'rm -rf -- "$d"' EXIT
cp -r "$L/stage/." "$d/"
mkdir -p "$d/R3.4a"; cp ./*.mm1 "$d/R3.4a/"
[[ -z ${OVERLAY:-} ]] || cp -r "$OVERLAY/." "$d/R3.4a/"
m=$1; shift
log=$L/logs/last.$(basename "${OVERLAY:-main}").$m.log
rc=0; timeout "${TMO:-900}" taskset -c "${MC_CPU:-0}" ../../tools/bin/mm0-rs compile -W "$@" "$d/R3.4a/$m.mm1" "$d/out.mmb" > "$log" 2>&1 || rc=$?
grep -v "^elab" "$log" | tail -40 || true
if grep -qi panic "$log"; then echo "PANIC in $m, log $log"; exit 1; fi
[[ $rc == 0 && -s $d/out.mmb ]] && echo "COMPILED $m" || { echo "FAILED $m (rc $rc), log $log"; exit 1; }
