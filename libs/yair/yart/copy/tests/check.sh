#!/usr/bin/env bash
# The copies as an ELF of the baseline compiler: 20,000 random ones, in raw memory, in an object and between the 2
# Usage: check.sh [YA-ELAB [BASELINE]], where BASELINE is the compiler, else it is built
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../../../.."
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
expand "$dir/run.yair" libs/yair/yart/copy/copy.myair libs/yair/yart/copy/tests/run.myair
expand "$dir/heap.yair" libs/yair/yart/heap_v01/tests/often.myair libs/yair/yart/heap_v01/{classes,heap}.myair libs/yair/yart/pages/linux_amd64.myair
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/run.yair" "$dir/heap.yair" "$dir/records"
"$baseline" <"$dir/records" >"$dir/run"
chmod +x "$dir/run"
got=0
limited "$dir/run" || got=$?
[[ $got == 0 ]] || { echo "copy: check $got of run.myair is wrong" >&2; exit 1; }
echo 'copy: 20,000 copies: OK'
