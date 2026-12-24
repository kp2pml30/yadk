#!/usr/bin/env bash
# The compiler compiles its own text to itself: DIR has TARGET.text, and amd64.elf or wasm.wasm that ya-lisp made of it, as self.sh
# leaves them. Prints the time and the peak memory of each run
# Usage: fixpoint.sh DIR [WASMTIME [TARGET ...]]
set -euo pipefail
dir=$1 wasmtime=${2:-wasmtime}
shift $(($# < 2 ? $# : 2))
(($#)) || set -- amd64 wasm
out=$(mktemp)
trap 'rm -f -- "$out"' EXIT
fail() { echo "fixpoint: $*" >&2; exit 1; }
for target; do
	case $target in
		amd64) compiler=$dir/amd64.elf run=("$compiler") ;;
		wasm) compiler=$dir/wasm.wasm run=("$wasmtime" "$compiler") ;;
		*) fail "no target $target" ;;
	esac
	peak=0 start=$SECONDS
	"${run[@]}" <"$dir/$target.text" >"$out" &
	pid=$!
	# an ended process has no VmHWM
	while now=$(grep VmHWM "/proc/$pid/status" 2>/dev/null); do
		peak=${now//[^0-9]/}
		sleep 0.2
	done
	wait "$pid" || fail "$target: exit $?"
	cmp "$compiler" "$out" || fail "$target: the compiler gives another one"
	echo "fixpoint: $target: OK, $(stat -c %s "$out") octets from $(stat -c %s "$dir/$target.text"), $((SECONDS - start)) s, $((peak / 1024)) MiB"
done
