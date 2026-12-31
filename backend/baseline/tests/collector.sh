#!/usr/bin/env bash
# Programs with the collector of libs/yair/yart/heap_v01, as it is and with one that collects after each 256 KiB: objects of all counts beside names of all types, also until
# there is no memory left, Klasses, sealed objects, small integers, and the Lisp; as ELFs and as modules
# Usage: collector.sh YA-ELAB COMPILER DIR. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 dir=$3/collector
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, collector: $*" >&2; exit 1; }
source elab/limited.sh
mkdir "$dir"
tests=backend/baseline/tests yart=libs/yair/yart heap=libs/yair/yart/heap_v01
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }
for p in linux_amd64 wasip1; do cp $heap/$p.yair "$dir/$p.yair"; done
expand "$dir/linux_amd64-often.yair" $heap/tests/often.myair $heap/{classes,heap}.myair $yart/pages/linux_amd64.myair
expand "$dir/wasip1-often.yair" $heap/tests/wasip1-often.myair $heap/{classes,heap}.myair libs/yair/{freelist/freelist,yart/pages/wasip1}.myair
"$lisp" -I elab -I . $tests/kept.scm >"$dir/kept.myair"
for p in objects tight klass seal smallint; do expand "$dir/$p.yair" $tests/$p.myair; done
expand "$dir/kept.yair" "$dir/kept.myair"

# PROGRAM HEAP: the records as $dir/PROGRAM-HEAP
records() { "$lisp" -I elab -I . backend/baseline/tests/encode.scm "$dir/$1.yair" "$dir/$2.yair" "$dir/$1-$2"; }
to() { { head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$compiler" >"$3" 2>"$dir/err" || fail "$(basename "$2") with the output $1 is refused: $(<"$dir/err")"; }
# STATUS COMMAND ...
ends() {
	local got=0
	limited_to 1G 60 "${@:2}" || got=$?
	((got == $1)) || fail "$(basename "${*: -1}"): exit $got, not $1"
}
for h in linux_amd64 linux_amd64-often; do
	for p in objects kept klass seal smallint; do
		records $p $h
		to 0 "$dir/$p-$h" "$dir/$p"
		chmod +x "$dir/$p"
		# the same from the records of the lower ranks
		for rank in 1 2; do
			to $rank "$dir/$p-$h" "$dir/low"
			to 0 "$dir/low" "$dir/again"
			cmp "$dir/$p" "$dir/again" || fail "$p, $h: another ELF from records of rank $((rank - 1))"
		done
		[[ $p == kept ]] || ends 0 "$dir/$p" </dev/null
		[[ $p == klass ]] && continue
		got=0
		(ulimit -v 300000 && echo x | timeout 60 "$dir/$p") || got=$?
		((got == 3)) || fail "$p, $h, without memory: exit $got, not 3"
	done
done
for h in wasip1 wasip1-often; do
	for p in kept klass seal smallint; do
		records $p $h
		to 3 "$dir/$p-$h" "$dir/$p.wasm"
		if [[ $p == kept ]]; then ends 3 "$wasmtime" -W max-memory-size=100000000 "$dir/$p.wasm"; else ends 0 "$wasmtime" "$dir/$p.wasm" </dev/null; fi
	done
done
records tight linux_amd64
to 0 "$dir/tight-linux_amd64" "$dir/tight"
chmod +x "$dir/tight"
limited_to 32M 60 "$dir/tight" || fail "tight: exit $?"

programs=frontend/lisp/tests/programs
# NAME HEAP OUT [--wasm]
made() { YA_ELAB=$lisp BASELINE=$compiler HEAP=$dir/$2.yair backend/baseline/lisp.sh ${4:-} "$programs/$1.scm" "$3" 2>"$dir/err" || fail "$1: $(<"$dir/err")"; }
for name in eqv strings symbols; do
	made $name linux_amd64-often "$dir/$name"
	made $name wasip1-often "$dir/$name.wasm" --wasm
	limited_to 1G 60 "$dir/$name" | cmp - "$programs/$name.out" || fail "$name.scm: other output"
	limited_to 1G 60 "$wasmtime" "$dir/$name.wasm" | cmp - "$programs/$name.out" || fail "$name.scm as a module: other output"
done
made files linux_amd64-often "$dir/files"
mkdir "$dir/in"
: >"$dir/in/closed"
chmod 0 "$dir/in/closed"
(cd "$dir/in" && printf 'from stdin' | limited_to 1G 60 "$dir/files" 2>/dev/null) | cmp - $programs/files.out || fail "files.scm: other output"
for h in none "$dir/linux_amd64-often.yair"; do
	YA_ELAB=$lisp BASELINE=$compiler HEAP=$h backend/baseline/lisp.sh $tests/arithmetic.scm "$dir/arithmetic" 2>"$dir/err" || fail "arithmetic: $(<"$dir/err")"
	limited_to 1G 60 "$dir/arithmetic" >"$dir/arithmetic-$(basename "$h")" || fail "arithmetic.scm: exit $?"
done
cmp "$dir/arithmetic-none" "$dir/arithmetic-linux_amd64-often.yair" || fail "arithmetic.scm: other output than without a collector"
# about 18 GiB of objects
made garbage linux_amd64 "$dir/garbage"
[[ $(limited_to 64M 120 "$dir/garbage") == "all is what it was" ]] || fail "garbage.scm: exit $? or other output"
made garbage wasip1 "$dir/garbage.wasm" --wasm
[[ $(limited_to 256M 120 "$wasmtime" "$dir/garbage.wasm") == "all is what it was" ]] || fail "garbage.scm as a module: exit $? or other output"
echo "baseline: 6 programs with objects and 6 of the Lisp with the collector, as ELFs and modules: OK"
