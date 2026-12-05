#!/usr/bin/env bash
# Dev helper: compile <module>.mm1 of ${LOWER:-lower} strictly in a private copy of the staged tree. Usage: [LOWER=dir] ./mc.sh module [mm0-rs args]
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
[[ -d build/stage ]] || python3 -I stage.py build/stage
d=$(mktemp -d build/dev.XXXXXX)
trap 'rm -rf -- "$d"' EXIT
cp -r build/stage/. "$d/"
mkdir -p "$d/R3.2.1"; mkdir -p "$d/R3.2.1/lower"; cp -r "${LOWER:-lower}/." "$d/R3.2.1/lower/"
m=$1; shift
rc=0; ../../tools/bin/mm0-rs compile -W "$@" "$d/R3.2.1/lower/$m.mm1" "$d/out.mmb" > "$d/log" 2>&1 || rc=$?
grep -v "^elab" "$d/log" | tail -40 || true; [[ $rc == 0 ]] || cp "$d/log" build/last-fail.log
[[ $rc == 0 && -s $d/out.mmb ]] && echo "COMPILED $m" || { echo "FAILED $m (rc $rc)"; exit 1; }
