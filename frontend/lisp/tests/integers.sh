#!/usr/bin/env bash
# Integers of any size in the compiled Lisp, as ELF and as WASM: programs/integers.scm against Python, and integers as constants
# Usage: integers.sh [YA-ELAB [WASMTIME [SEED [COUNT [BITS]]]]]
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}") seed=${3:-1} count=${4:-1000} bits=${5:-1200}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB WASMTIME YA_LISPC=$dir/none
fail() { echo "integers: $*" >&2; exit 1; }
# ends WANT NAME: the program NAME writes just what is in WANT
ends() {
	timeout 600 "$dir/$2.elf" <"$dir/in" >"$dir/got" || fail "$2.elf: exit $?"
	cmp "$1" "$dir/got" || fail "$2.elf: other output"
	timeout 600 "$WASMTIME" "$dir/$2.wasm" <"$dir/in" >"$dir/got" || fail "$2.wasm: exit $?"
	cmp "$1" "$dir/got" || fail "$2.wasm: other output"
}
python3 frontend/lisp/tests/integers.py "$seed" "$count" "$bits" "$dir/in" "$dir/want" "$dir/constants.scm"
cp frontend/lisp/tests/programs/{integers,eqv}.scm "$dir"
for name in integers constants eqv; do
	bash cmd/lispc.sh "$dir/$name.scm" "$dir/$name.elf" --target amd64 2>"$dir/err" || fail "$name: $(<"$dir/err")"
	bash cmd/lispc.sh "$dir/$name.scm" "$dir/$name.wasm" 2>"$dir/err" || fail "$name: $(<"$dir/err")"
	chmod +x "$dir/$name.elf"
done
ends "$dir/want" integers
head -n 100 "$dir/in" >"$dir/some"
ends "$dir/some" constants
# `eq?`, `eqv?` and what compares with it
ends frontend/lisp/tests/programs/eqv.out eqv
# counts for `read`
bash cmd/lispc.sh frontend/lisp/tests/programs/counts.scm "$dir/counts.elf" --target amd64 2>"$dir/err" || fail "counts: $(<"$dir/err")"
bash cmd/lispc.sh frontend/lisp/tests/programs/counts.scm "$dir/counts.wasm" 2>"$dir/err" || fail "counts: $(<"$dir/err")"
for run in "$dir/counts.elf" "$WASMTIME $dir/counts.wasm"; do
	got=0
	out=$(echo -n abc | $run 2>"$dir/err") || got=$?
	[[ $got == 1 && $out == abc ]] || fail "counts: exit $got, $out, $(<"$dir/err")"
done
# made NAME HALF GROW: $dir/NAME-small.elf, whose collector has these KiB (core-elf.scm)
made() {
	"$YA_ELAB" -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/{list,io}.scm "$dir/$1.scm" >"$dir/core"
	"$YA_ELAB" -I elab -I . frontend/lisp/tests/core-elf.scm --room $(($2 * 1024)) $(($3 * 1024)) "$dir/core" "$dir/$1-small.elf"
	chmod +x "$dir/$1-small.elf"
}
# integers beyond what the collector takes in 1 step
made integers 1048576 16
python3 frontend/lisp/tests/integers.py "$seed" 6 400000 "$dir/in" "$dir/want" "$dir/unused"
timeout 600 "$dir/integers-small.elf" <"$dir/in" >"$dir/got" || fail "integers of 400,000 bits: exit $?"
cmp "$dir/want" "$dir/got" || fail "integers of 400,000 bits: other output"
# no memory for a product: the program gives up, and all before is right
cp frontend/lisp/tests/programs/squares.scm "$dir"
made squares 256 16
got=0
timeout 600 "$dir/squares-small.elf" >"$dir/got" 2>"$dir/err" || got=$?
[[ $got == 2 && ! -s $dir/err ]] || fail "squares: exit $got: $(<"$dir/err")"
python3 -c 'if True:
	import sys
	lines = open(sys.argv[1]).read().splitlines()
	assert len(lines) > 15, len(lines)
	for i, line in enumerate(lines):
		assert line == " ".join(str(pow(3, 2**i, p)) for p in (100000007, 2**64 - 59)), i' "$dir/got" || fail "squares: other output"
echo "integers: up to 400,000 bits with small steps of the collector, and no memory after $(wc -l <"$dir/got") squares: OK"
echo "integers: $count pairs of up to $bits bits, seed $seed, as ELF and as WASM: OK"
