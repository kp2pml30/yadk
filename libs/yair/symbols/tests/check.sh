#!/usr/bin/env bash
# Symbols as an ELF of the baseline compiler, with a collection for each 256 KiB: 2000 names, each made twice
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
expand "$dir/run.yair" libs/yair/symbols/tests/run.myair libs/yair/{hash/fnv1a,symbols/symbols}.myair
expand "$dir/heap.yair" libs/yair/yart/heap_v01/tests/often.myair libs/yair/yart/heap_v01/{classes,heap}.myair libs/yair/yart/pages/linux_amd64.myair
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/run.yair" "$dir/heap.yair" "$dir/records"
"$baseline" <"$dir/records" >"$dir/run"
chmod +x "$dir/run"
got=0
limited "$dir/run" || got=$?
[[ $got == 0 ]] || { echo "symbols: check $got of run.myair is wrong" >&2; exit 1; }
echo 'symbols: 2000 names twice: OK'
