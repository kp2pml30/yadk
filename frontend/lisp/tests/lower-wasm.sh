#!/usr/bin/env bash
# The compiled Lisp as WASM in wasmtime: the bottom programs of backend/wasm/tests/hello.scm and those of lower-wasm.scm, whose ELFs
# lower.sh runs
# Usage: lower-wasm.sh [YA-ELAB [WASMTIME]]
set -euo pipefail
lisp=${1:-ya-elab} wasmtime=${2:-wasmtime}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "lower-wasm: $*" >&2; exit 1; }
source elab/limited.sh
"$lisp" -I elab -I . backend/wasm/tests/hello.scm "$dir"
chmod +x "$dir"/{arithmetic,wide}.elf
"$lisp" -I elab/tests -I elab -I . backend/wasm/tests/decode.scm "$dir"/*.wasm
"$lisp" -I elab -I . frontend/lisp/tests/lower-wasm.scm "$dir"
seq 40000 >"$dir/in"
# N STATUS: module N ends with STATUS, and leaves its output in $dir/out and $dir/err
ends() {
	local got=0
	limited_to 1G 60 "$wasmtime" "$dir/$1.wasm" <"$dir/in" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == "$2" ]] || fail "$1: exit $got, not $2: $(head -c 300 "$dir/err")"
}
as() { head -c "$1" /dev/zero | tr '\0' A; }
ends hello 0 && [[ $(<"$dir/out") == hello ]] || fail "hello: other output"
ends seven 7
ends copy 0 && cmp "$dir/in" "$dir/out"
for name in arithmetic wide; do
	ends "$name" 7
	got=0
	limited "$dir/$name.elf" || got=$?
	[[ $got == 7 ]] || fail "$name.elf: exit $got"
done
for op in divu remu divs32 divs64 rems32 rems64; do
	ends "$op-by-0" 134 && grep -q 'integer divide by zero' "$dir/err" || fail "$op-by-0: another trap"
done
for n in 32 64; do
	ends "divs$n-overflow" 134 && grep -q 'integer overflow' "$dir/err" || fail "divs$n-overflow: another trap"
done
# the last octet written to nearly 4 GiB; no memory for all of them
ends grow 7
ends too-much 2
got=0
limited_to 1G 2 "$wasmtime" "$dir/hang.wasm" || got=$?
[[ $got == 124 ]] || fail "hang: exit $got"
ends 0 0 && cmp "$dir/in" "$dir/out"
got=0
cat "$dir/in" | limited "$wasmtime" "$dir/copy.wasm" 2>"$dir/err" >/dev/full || got=$?
[[ $got == 1 ]] || fail "copy to a full disk: exit $got"
got=0
limited "$wasmtime" "$dir/0.wasm" <"$dir" >"$dir/out" 2>"$dir/err" || got=$?
[[ $got == 1 ]] || fail "0 reads a directory: exit $got"
ends 1 1 && [[ $(<"$dir/out") == A && $(<"$dir/err") == "error: no such thing" ]] || fail "1: other output"
ends 2 0 && [[ $(<"$dir/out") == "(000300000000000000" ]] || fail "2: other output"
# 21 is the first digit
ends 3 0 && [[ $(<"$dir/out") == -E47483648 ]] || fail "3: other output"
n=4
for size in 65536 65537 200000; do
	ends "$n" 0 && as "$size" | cmp - "$dir/out"
	n=$((n + 1))
done
echo "lower-wasm: $n programs of the Lisp and 16 of the bottom subset: OK"
