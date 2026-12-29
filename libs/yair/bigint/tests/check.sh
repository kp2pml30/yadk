#!/usr/bin/env bash
# The digits as an ELF: 3000 rounds of random numbers whose results check each other
# Usage: check.sh [YA-ELAB]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -f -- "$dir"/run.yair "$dir"/run && rmdir -- "$dir"' EXIT
"$lisp" -I elab -I . frontend/myair/main.scm libs/yair/bigint/tests/run.myair libs/yair/bigint/digits.myair >"$dir/run.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/run.yair" "$dir/run"
chmod +x "$dir/run"
got=0
limited "$dir/run" || got=$?
[[ $got == 0 ]] || { echo "digits: check $got of run.myair is wrong" >&2; exit 1; }
echo 'digits: 3000 rounds: OK'
