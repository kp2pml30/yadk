#!/usr/bin/env bash
# The digits as an ELF of the baseline compiler: 3000 rounds of random numbers whose results check each other
# Usage: check.sh [YA-ELAB [BASELINE]], where BASELINE is the compiler, else it is built
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }
baseline=${2:-$dir/baseline}
if [[ -z ${2:-} ]]; then
	expand "$dir/baseline.yair" libs/yair/yart/heap_v01/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair
	"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline"
	chmod +x "$baseline"
fi
expand "$dir/run.yair" libs/yair/bigint/tests/run.myair libs/yair/bigint/digits.myair
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/run.yair" none "$dir/records"
"$baseline" <"$dir/records" >"$dir/run"
chmod +x "$dir/run"
got=0
limited "$dir/run" || got=$?
[[ $got == 0 ]] || { echo "digits: check $got of run.myair is wrong" >&2; exit 1; }
echo 'digits: 3000 rounds: OK'
