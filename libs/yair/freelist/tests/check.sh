#!/usr/bin/env bash
# The free list as an ELF: 20 times 2000 random ranges are taken or put back
# Usage: check.sh [YA-ELAB]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -f -- "$dir"/run.yair "$dir"/run && rmdir -- "$dir"' EXIT
"$lisp" -I elab -I . frontend/myair/main.scm libs/yair/freelist/freelist.myair libs/yair/freelist/tests/run.myair >"$dir/run.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/run.yair" "$dir/run"
chmod +x "$dir/run"
got=0
limited "$dir/run" || got=$?
[[ $got == 0 ]] || { echo "freelist: check $got of run.myair is wrong" >&2; exit 1; }
echo 'freelist: 20 rounds of 2000 steps: OK'
