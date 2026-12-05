#!/usr/bin/env bash
# Dev helper: compile R3.2.3/<path>.mm1 strictly in a private copy of the staged tree (pinned to one CPU, mm0-rs races).
# Usage: [OVERLAY=wip/X] [TMO=secs] ./mc.sh bk/src [mm0-rs args]; OVERLAY's a64/ bk/ x/ files replace the shared ones
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
[[ -d build/stage/R0.2b ]] || python3 -I stage.py build/stage
mkdir -p build logs
d=$(mktemp -d build/dev.XXXXXX)
trap 'rm -rf -- "$d"' EXIT
cp -r build/stage/. "$d/"
mkdir -p "$d/R3.2.3"; for x in a64 bk x; do [[ -d $x ]] && cp -r "$x" "$d/R3.2.3/"; done
[[ -f r323.mm1 ]] && cp r323.mm1 "$d/R3.2.3/"
[[ -z ${OVERLAY:-} ]] || cp -r "$OVERLAY/." "$d/R3.2.3/"
m=$1; shift
log=logs/last.$(basename "${OVERLAY:-main}").$(echo "$m" | tr / _).log
rc=0; timeout "${TMO:-900}" taskset -c "${MC_CPU:-0}" ../../tools/bin/mm0-rs compile -W "$@" "$d/R3.2.3/$m.mm1" "$d/out.mmb" > "$log" 2>&1 || rc=$?
grep -v "^elab" "$log" | tail -40 || true
if grep -qi panic "$log"; then echo "PANIC in $m, log $log"; exit 1; fi
[[ $rc == 0 && -s $d/out.mmb ]] && echo "COMPILED $m" || { echo "FAILED $m (rc $rc), log $log"; exit 1; }
