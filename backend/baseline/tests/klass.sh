#!/usr/bin/env bash
# Klasses, counts and the layout of objects without a collector: klass.myair, seal.myair, smallint.myair and the spans of M-YAIR as ELFs and as modules, by the records of each rank, and more
# Klasses than the image has room for
# Usage: klass.sh YA-ELAB COMPILER DIR. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 dir=$3/klass
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, klasses: $*" >&2; exit 1; }
source elab/limited.sh
mkdir "$dir"

# TO IN OUT: the records IN with the output TO
to() {
	{ head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$compiler" >"$3" 2>"$dir/err" || fail "$(basename "$2") with the output $1 is refused: $(<"$dir/err")"
	[[ $1 != 0 ]] || chmod +x "$3"
}
runs() { limited "$@" </dev/null || fail "exit $? of $(basename "${*: -1}")"; }
# NAME FILE: the program by all ways
program() {
	local name=$1 records
	"$lisp" -I elab -I . frontend/myair/main.scm "$2" >"$dir/$name.yair"
	"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/$name.yair" none "$dir/$name.1"
	to 0 "$dir/$name.1" "$dir/$name"
	runs "$dir/$name"
	to 3 "$dir/$name.1" "$dir/$name.wasm"
	runs "$wasmtime" "$dir/$name.wasm"
	# the same from the records of each rank
	to 2 "$dir/$name.1" "$dir/$name.low"
	to 1 "$dir/$name.1" "$dir/$name.0"
	for records in low 0; do
		to 0 "$dir/$name.$records" "$dir/again"
		cmp "$dir/$name" "$dir/again" || fail "another ELF of $name from the records $records"
	done
	to 3 "$dir/$name.low" "$dir/again.wasm"
	cmp "$dir/$name.wasm" "$dir/again.wasm" || fail "another module of $name from its records"
}
for name in klass seal smallint; do program $name backend/baseline/tests/$name.myair; done
program spans frontend/myair/tests/spans.myair
# in rank 0 it is too late for the marks of a module
if (to 3 "$dir/smallint.0" "$dir/again.wasm") 2>/dev/null; then fail "small integers of rank 0 are taken for a module"; fi
# a value with the highest name that is taken
mkdir "$dir/high"
"$lisp" -I . backend/baseline/tests/high-names.scm "$dir/high"
for f in "$dir"/high/*.1; do
	to 0 "$f" "$dir/high/elf"
	to 3 "$f" "$dir/high/wasm"
	for run in "$dir/high/elf" "$wasmtime $dir/high/wasm"; do
		got=0
		limited $run || got=$?
		((got == 7)) || fail "$(basename "$f"): exit $got of $run, not 7"
	done
done
# 700 pairs of counts, each twice, with more octets than slots
{
	printf '(dialect int)\n(dialect ref)\n(dialect linux_amd64)\n(block main () (jump new-0 ()))\n(block full () (linux_amd64_exit 3))\n'
	for ((i = 0; i < 1400; i++)); do
		r=$((i % 700 % 23)) b=$((i % 700 / 23 * 9 + 1))
		printf '(block new-%d () (ref-plain-new %d %d (made-%d ()) (full ())))\n' "$i" "$r" "$b" "$i"
		printf '(block made-%d ((o any))\n\t(unless (= (any-num-slots o) %d) (linux_amd64_exit 1))\n\t(unless (= (any-num-octets o) %d) (linux_amd64_exit 2))\n' "$i" "$r" "$b"
		printf '\t(any-write-octets 8 o %d 7)\n\t(unless (= (any-read-octets 8 o %d) 7) (linux_amd64_exit 4))\n\t(jump new-%d ()))\n' $((b - 1)) $((b - 1)) $((i + 1))
	done
	printf '(block new-1400 () (linux_amd64_exit 0))\n'
} >"$dir/many.myair"
program many "$dir/many.myair"
echo "baseline: Klasses, counts, layout, sealed objects and small integers as ELFs and modules, and 700 Klasses: OK"
