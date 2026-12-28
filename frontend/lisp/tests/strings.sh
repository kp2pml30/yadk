#!/usr/bin/env bash
# Symbols made at run time, as ELF and as WASM, and with a collector that has little room, so that it runs inside of each operation;
# and what is refused
# Usage: strings.sh [YA-ELAB [WASMTIME]]
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}")
cd "$(dirname "$0")/../../.."
source elab/limited.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB WASMTIME YA_LISPC=$dir/none
fail() { echo "strings: $*" >&2; exit 1; }
# made FILE: $dir/elf and $dir/wasm; small FILE: $dir/small, whose collector has halves of 4 MiB and runs at each 2 KiB
made() {
	cmd/lispc.sh "$1" "$dir/elf" --target amd64 2>"$dir/err" || fail "$1: $(<"$dir/err")"
	cmd/lispc.sh "$1" "$dir/wasm" 2>"$dir/err" || fail "$1: $(<"$dir/err")"
}
small() {
	"$YA_ELAB" -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/{list,io}.scm "$1" >"$dir/core"
	"$YA_ELAB" -I elab -I . frontend/lisp/tests/core-elf.scm --room $((4 << 20)) 2048 "$dir/core" "$dir/small"
	chmod +x "$dir/small"
}
for name in symbols; do
	made "frontend/lisp/tests/programs/$name.scm"
	small "frontend/lisp/tests/programs/$name.scm"
	for run in "$dir/elf" "$WASMTIME $dir/wasm" "$dir/small"; do
		limited_to 1G 120 $run >"$dir/out" 2>"$dir/err" </dev/null || fail "$name: $run: exit $?, $(<"$dir/err")"
		cmp "frontend/lisp/tests/programs/$name.out" "$dir/out" || fail "$name: $run: other output"
	done
done
# refused EXPRESSION [MESSAGE]: it ends the program
count=0
refused() {
	local got run
	echo "(define main (do (print 1) (print (equal? 0 $1))))" >"$dir/refused.scm"
	made "$dir/refused.scm"
	for run in "$dir/elf" "$WASMTIME $dir/wasm"; do
		got=0
		limited $run >"$dir/out" 2>"$dir/err" </dev/null || got=$?
		[[ $got == 1 && $(<"$dir/out") == 1 && $(<"$dir/err") == "error: ${2:-wrong value}" ]] || fail "$1: $run: exit $got, $(<"$dir/out") $(<"$dir/err")"
	done
	count=$((count + 1))
}
for e in '(string->symbol 5)' "(string->symbol 'a)" '(string->symbol #u8(97))' '(symbol->string "a")' "(symbol->string '())" '(symbol->string 1)' '(symbol->string car)'; do
	refused "$e"
done
echo "strings: the programs as ELF, as WASM and with little room, and $count errors: OK"
