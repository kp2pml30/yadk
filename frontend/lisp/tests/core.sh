#!/usr/bin/env bash
# Small core texts as ELFs, by core-elf.scm: the theorem lets an ELF give up with 2 at any time, so what they do is tested here
# Usage: core.sh [YA-ELAB]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "core: $*" >&2; exit 1; }
source elab/limited.sh
count=0
# ends STATUS OUT ERR TEXT: the ELF of TEXT ends with STATUS and writes just OUT and ERR, in the format of printf
ends() {
	local got=0
	printf '%s\n' "$4" >"$dir/core"
	"$lisp" -I elab -I . frontend/lisp/tests/core-elf.scm "$dir/core" "$dir/elf" || fail "$4 is not compiled"
	chmod +x "$dir/elf"
	limited "$dir/elf" >"$dir/out" 2>"$dir/err" </dev/null || got=$?
	[[ $got == "$1" ]] || fail "$4: exit $got, not $1"
	printf "$2" | cmp - "$dir/out" || fail "$4: other output"
	printf "$3" | cmp - "$dir/err" || fail "$4: other messages"
	count=$((count + 1))
}
ends 0 '' '' "(define main (typed (#quote pure) (#quote 0)))"
ends 0 'Hi\n' '' "(define main (typed (#quote op) (cons (#quote write) (cons (#quote #u8(72 105 10)) (#quote ())))))"
ends 1 '' 'error: wrong value\n' "(define main (car (#quote ())))"
ends 0 'AFGH' '' "(define main (typed (#quote op) (cons (#quote write) (cons (list->bytevector (cons (* (#quote 5) (#quote 13)) (cons (quotient (#quote -141) (#quote -2)) (cons (remainder (#quote 171) (#quote -100)) (cons (* (#quote -9) (#quote -8)) (#quote ())))))) (#quote ())))))"
# a product and a quotient that aren't small
ends 0 'A' '' "(define main (typed (#quote op) (cons (#quote write) (cons (list->bytevector (cons (quotient (* (#quote 32768) (#quote 1064960)) (#quote 536870912)) (#quote ()))) (#quote ())))))"
ends 0 'B' '' "(define main (typed (#quote op) (cons (#quote write) (cons (list->bytevector (cons (- (quotient (#quote -536870912) (#quote -1)) (#quote 536870846)) (#quote ()))) (#quote ())))))"
ends 1 '' 'error: wrong value\n' "(define main (typed (#quote pure) (quotient (#quote 1) (#quote 0))))"
# 1 write to a stream from a position on; stdin is not open to write here; a status
put() { echo "(typed (#quote op) (cons (#quote put) (cons (#quote $1) (cons (#quote $2) (cons (#quote $3) (#quote ()))))))"; }
ends 0 '' 'BC\n' "(define main $(put 2 1 '#u8(65 66 67 10)'))"
ends 0 'ABC\n' '' "(define main $(put 1 0 '#u8(65 66 67 10)'))"
ends 0 '' '' "(define main $(put 0 0 '#u8(65)'))"
ends 1 '' 'error: wrong value\n' "(define main $(put 3 0 '#u8(65)'))"
ends 1 '' 'error: wrong value\n' "(define main $(put 1 1 '#u8(65)'))"
for status in 0 1 3 125; do ends "$status" '' '' "(define main (typed (#quote op) (cons (#quote exit) (cons (#quote $status) (#quote ())))))"; done
for status in 2 126 256 -1; do ends 1 '' 'error: wrong value\n' "(define main (typed (#quote op) (cons (#quote exit) (cons (#quote $status) (#quote ())))))"; done
echo "core: $count texts as ELFs: OK"
