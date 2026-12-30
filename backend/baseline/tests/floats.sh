#!/usr/bin/env bash
# The ops on floats, as ELFs and as modules, against WASM's own ops in a module that wasmtime runs: floats.myair with all pairs of hard values and COUNT random ones,
# and records with operands of all kinds
# Usage: floats.sh YA-ELAB COMPILER DIR COUNT SEED. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 dir=$3/floats count=$4 seed=$5
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, floats: $*" >&2; exit 1; }
source elab/limited.sh
tests=backend/baseline/tests
mkdir "$dir"
python3 $tests/floats.py make "$dir" "$count" "$seed"
"$lisp" -I elab -I . frontend/myair/main.scm $tests/floats.myair >"$dir/floats.yair"
"$lisp" -I elab -I . libs/yair/yart/heap/tests/records.scm "$dir/floats.yair" none "$dir/floats.1"
for name in pairs placed; do limited_to 1G 60 "$wasmtime" "$dir/floats.wat" <"$dir/$name.in" >"$dir/$name.want" || fail "$name: the reference ends with $?"; done

# TO IN OUT: the records IN with the output TO
to() { { head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$compiler" >"$3" 2>"$dir/err" || fail "$(basename "$2") with the output $1 is refused: $(<"$dir/err")"; }
# NAME COMMAND ...: what it says of DIR/NAME.in
says() {
	local at=()
	[[ $1 != placed ]] || at=("$dir/placed.at")
	limited_to 1G 60 "${@:2}" <"$dir/$1.in" >"$dir/out" || fail "$(basename "${*: -1}") ends with $?"
	python3 $tests/floats.py compare "$dir/$1".{in,want} "$dir/out" "${at[@]}" >"$dir/said" || fail "$(basename "${*: -1}")"
}
for p in floats.1 placed.1 placed.0; do
	name=placed
	[[ $p != floats.1 ]] || name=pairs
	to 0 "$dir/$p" "$dir/$p.elf"
	chmod +x "$dir/$p.elf"
	says $name "$dir/$p.elf"
	low=$dir/$p
	if [[ $p == *.1 ]]; then
		# the same ELF from the records of each rank
		for rank in 2 1; do
			low=$dir/$p.low
			to $rank "$dir/$p" "$low"
			to 0 "$low" "$dir/again"
			cmp "$dir/$p.elf" "$dir/again" || fail "$p: another ELF from records of rank $((rank - 1))"
		done
	fi
	# a module of rank 1 has given all memory to its heap
	to 3 "$low" "$dir/$p.wasm"
	says $name "$wasmtime" "$dir/$p.wasm"
	[[ $name == pairs ]] || { to 3 "$dir/$p" "$dir/$p.wasm"; says $name "$wasmtime" "$dir/$p.wasm"; }
	[[ $name != pairs ]] || pairs=$(<"$dir/said")
done
echo "baseline: ops on floats as WASM has them: $pairs; as records $(<"$dir/said"): OK"
