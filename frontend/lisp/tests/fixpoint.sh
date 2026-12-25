#!/usr/bin/env bash
# The compiler compiles its own text to itself, on Linux amd64 and in wasmtime. ya-lisp makes TARGET.text, and of it the compiler
# amd64.elf or wasm.wasm (self.sh); that one compiles TARGET.text to TARGET.again. 1 round is enough: if both are the same octets,
# the compiler that a 2nd round would run, the one written by the compiler, is the file that has just run
# Not a part of ../check.sh: about 5 minutes and 4 GB for each target, after self.sh, which takes longer
# Usage: self.sh YA-ELAB DIR WASMTIME; fixpoint.sh DIR [WASMTIME [TARGET ...]]
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
dir=$1 wasmtime=${2:-wasmtime}
shift $(($# < 2 ? $# : 2))
(($#)) || set -- amd64 wasm
fail() { echo "fixpoint: $*" >&2; exit 1; }
for target; do
	text=$dir/$target.text again=$dir/$target.again
	case $target in
		amd64) compiler=$dir/amd64.elf run=("$compiler") host=$(uname -sr) ;;
		wasm) compiler=$dir/wasm.wasm run=("$wasmtime" "$compiler") host=$("$wasmtime" --version) ;;
		*) fail "no target $target" ;;
	esac
	[[ -s $text && -s $compiler ]] || fail "$target: no text or no compiler in $dir"
	peak=0 start=$SECONDS
	"${run[@]}" <"$text" >"$again" &
	pid=$!
	# an ended process has no VmHWM
	while now=$(grep VmHWM "/proc/$pid/status" 2>/dev/null); do
		peak=${now//[^0-9]/}
		sleep 0.2
	done
	wait "$pid" || fail "$target: exit $?"
	[[ -s $again ]] || fail "$target: the compiler wrote nothing"
	cmp "$compiler" "$again" || fail "$target: the compiler gives another one"
	sha256sum "$text" "$compiler" "$again"
	echo "fixpoint: $target: OK on $host, $(stat -c %s "$again") octets from $(stat -c %s "$text"), $((SECONDS - start)) s, $((peak / 1024)) MiB"
done
