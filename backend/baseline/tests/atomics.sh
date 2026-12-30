#!/usr/bin/env bash
# The accesses of raw memory with an order, its updates and fences: atomics.myair as an ELF, as a fast one and as a module, by the records of each rank
# Usage: atomics.sh YA-ELAB COMPILER DIR. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 dir=$3/atomics
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, atomics: $*" >&2; exit 1; }
source elab/limited.sh
mkdir "$dir"
"$lisp" -I elab -I . frontend/myair/main.scm backend/baseline/tests/atomics.myair >"$dir/atomics.yair"
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/atomics.yair" none "$dir/1"

# TO FAST IN OUT: the records IN with the output TO, and FAST as the flag for an ELF
to() {
	{ head -c 24 "$3"; printf '%b' "\\x0$1"; head -c 48 "$3" | tail -c 23; printf '%b' "\\x0$2"; tail -c +50 "$3"; } | "$compiler" >"$4" 2>"$dir/err" ||
		fail "$(basename "$3") with the output $1 is refused: $(<"$dir/err")"
}
runs() { limited "$@" || fail "exit $? of $(basename "${*: -1}")"; }
to 2 0 "$dir/1" "$dir/low"
to 1 0 "$dir/1" "$dir/0"
for fast in 0 1; do
	to 0 "$fast" "$dir/1" "$dir/elf-$fast"
	chmod +x "$dir/elf-$fast"
	runs "$dir/elf-$fast"
done
to 0 1 "$dir/0" "$dir/elf-by-0"
chmod +x "$dir/elf-by-0"
runs "$dir/elf-by-0"
# the same ELF from the records of each rank
for records in low 0; do
	to 0 0 "$dir/$records" "$dir/again"
	cmp "$dir/elf-0" "$dir/again" || fail "another ELF from the records $records"
done
# a module of rank 1 has given all memory to its heap
to 3 0 "$dir/0" "$dir/wasm"
runs "$wasmtime" "$dir/wasm"
echo "baseline: atomic accesses, updates and fences as ELFs and a module: OK"
