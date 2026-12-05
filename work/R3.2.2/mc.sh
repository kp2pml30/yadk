#!/usr/bin/env bash
# Dev helper: compile R3.2.2/<path>.mm1 strictly in a private copy of the staged tree.
# Usage: [OVERLAY=wip/X] ./mc.sh bk/src [mm0-rs args]; OVERLAY's a64/ bk/ sum/ files replace the shared ones in the copy
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
[[ -d build/stage/R0.2b ]] || python3 -I stage.py build/stage
mkdir -p build
d=$(mktemp -d build/dev.XXXXXX)
trap 'rm -rf -- "$d"' EXIT
cp -r build/stage/. "$d/"
mkdir -p "$d/R3.2.2"; for x in a64 bk sum; do [[ -d $x ]] && cp -r "$x" "$d/R3.2.2/"; done
[[ -z ${OVERLAY:-} ]] || cp -r "$OVERLAY/." "$d/R3.2.2/"
m=$1; shift
log=build/last.$(basename "${OVERLAY:-main}").$(basename "$m").log
rc=0; ../../tools/bin/mm0-rs compile -W "$@" "$d/R3.2.2/$m.mm1" "$d/out.mmb" > "$log" 2>&1 || rc=$?
grep -v "^elab" "$log" | tail -40 || true
[[ $rc == 0 && -s $d/out.mmb ]] && echo "COMPILED $m" || { echo "FAILED $m (rc $rc), log $log"; exit 1; }
