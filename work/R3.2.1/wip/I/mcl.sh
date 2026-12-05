#!/usr/bin/env bash
# private variant of ../../mc.sh keeping the full log in wip/I/dev.log
set -euo pipefail
cd "$(dirname "$0")/../.."
export RUST_MIN_STACK=67108864
d=wip/I/dev; rm -rf "$d"; mkdir -p "$d"; cp -r build/stage/. "$d/"
mkdir -p "$d/R3.2.1/lower"; cp wip/I/*.mm1 "$d/R3.2.1/lower/"
rc=0; ../../tools/bin/mm0-rs compile -W "$d/R3.2.1/lower/$1.mm1" "$d/out.mmb" > wip/I/dev.log 2>&1 || rc=$?
grep -v "^elab" wip/I/dev.log > wip/I/dev.err || true
[[ $rc == 0 && -s $d/out.mmb ]] && echo "COMPILED $1" || echo "FAILED $1 (rc $rc)"
