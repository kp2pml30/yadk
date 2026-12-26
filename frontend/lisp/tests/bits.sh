#!/usr/bin/env bash
# Shifts, the ops of each bit, `bnot` and `expt` in the compiled Lisp, as ELF and as WASM: programs/bits.scm against Python, and errors
# Usage: bits.sh [YA-ELAB [WASMTIME [SEED [COUNT [BITS]]]]]
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}") seed=${3:-1} count=${4:-3000} bits=${5:-1200}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB WASMTIME YA_LISPC=$dir/none
fail() { echo "bits: $*" >&2; exit 1; }
# build NAME: $dir/NAME.scm as $dir/NAME.elf and $dir/NAME.wasm
build() {
	bash cmd/lispc.sh "$dir/$1.scm" "$dir/$1.elf" --target amd64 2>"$dir/err" || fail "$1: $(<"$dir/err")"
	bash cmd/lispc.sh "$dir/$1.scm" "$dir/$1.wasm" 2>"$dir/err" || fail "$1: $(<"$dir/err")"
	chmod +x "$dir/$1.elf"
}
# ends STATUS ERR NAME: with stdin from $dir/in and stdout into $dir/got
ends() {
	local got run
	for run in "$dir/$3.elf" "$WASMTIME $dir/$3.wasm"; do
		got=0
		timeout 600 $run <"$dir/in" >"$dir/got" 2>"$dir/err" || got=$?
		[[ $got == "$1" && $(<"$dir/err") == "$2" ]] || fail "$run: exit $got: $(head -c 300 "$dir/err")"
		cmp "$dir/want" "$dir/got" || fail "$run: other output"
	done
}
cp frontend/lisp/tests/programs/bits.scm "$dir"
build bits
python3 frontend/lisp/tests/bits.py "$seed" "$count" "$bits" "$dir/in" "$dir/want"
ends 0 '' bits
: >"$dir/want"
for line in '< 1 -1' '< 0 -1' '> 1 -1' '> -1 -536870912' '< 0 -536870913' '> 5 -4294967296' '> -99999999999 -99999999999999'; do
	echo "$line" >"$dir/in"
	ends 1 'error: wrong value' bits
done
# no memory for so many digits
for line in '< 1 4294967295' '< -1 4294967296' '< 99999999999 536870911999'; do
	echo "$line" >"$dir/in"
	ends 2 '' bits
done
echo 'p 2 -1' >"$dir/in"
ends 1 'error: expt: negative exponent' bits
echo "bits: $count lines of up to $bits bits, seed $seed, as ELF and as WASM: OK"
