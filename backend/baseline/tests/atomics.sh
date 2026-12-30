#!/usr/bin/env bash
# The accesses of raw memory with an order, its updates and fences: atomics.myair as an ELF and as a module, by the records of each rank; and contended.myair as an ELF
# Usage: atomics.sh YA-ELAB COMPILER DIR. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 dir=$3/atomics
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, atomics: $*" >&2; exit 1; }
source elab/limited.sh
mkdir "$dir"
records() {
	"$lisp" -I elab -I . frontend/myair/main.scm "backend/baseline/tests/$1.myair" >"$dir/$1.yair"
	"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/$1.yair" none "$2"
}
records atomics "$dir/1"
records contended "$dir/contended.1"

# TO IN OUT: the records IN with the output TO
to() {
	{ head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$compiler" >"$3" 2>"$dir/err" ||
		fail "$(basename "$2") with the output $1 is refused: $(<"$dir/err")"
}
runs() { limited "$@" || fail "exit $? of $(basename "${*: -1}")"; }
to 2 "$dir/1" "$dir/low"
to 1 "$dir/1" "$dir/0"
to 0 "$dir/1" "$dir/elf"
chmod +x "$dir/elf"
runs "$dir/elf"
# the same ELF from the records of each rank
for records in low 0; do
	to 0 "$dir/$records" "$dir/again"
	cmp "$dir/elf" "$dir/again" || fail "another ELF from the records $records"
done
# a module of rank 1 has given all memory to its heap
to 3 "$dir/0" "$dir/wasm"
runs "$wasmtime" "$dir/wasm"
to 0 "$dir/contended.1" "$dir/contended"
chmod +x "$dir/contended"
runs timeout 60 "$dir/contended"
echo "baseline: atomic accesses, updates and fences as ELFs and a module: OK"
