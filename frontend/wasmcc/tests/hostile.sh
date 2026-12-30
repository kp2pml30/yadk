#!/usr/bin/env bash
# Small modules that would be much work if a step weren't paid by the octets of the module: each has to be compiled in SECONDS of the processor, then its program has to end
# as it should
# Usage: hostile.sh PARTS [SECONDS], where PARTS has front, driver and baseline. With wasm-tools as WASM_TOOLS or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 3G "$@"
parts=$(realpath -- "$1") seconds=${2:-2}
tools=${WASM_TOOLS:-wasm-tools}
cd "$(dirname "$0")/../../.."
source frontend/wasmcc/build.sh
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "hostile: $*" >&2; exit 1; }
# TIMES TEXT
repeat() { awk -v n="$1" -v t="$2" 'BEGIN { for (i = 0; i < n; i++) printf "%s ", t }'; }
# NUMBER: in LEB128 of 4 octets, as escapes; and TIMES ESCAPES as octets
leb() { printf '\\x%02x\\x%02x\\x%02x\\x%02x' $(($1 & 127 | 128)) $(($1 >> 7 & 127 | 128)) $(($1 >> 14 & 127 | 128)) $(($1 >> 21)); }
octets() { printf '%b' "$(repeat "$1" "${2//\\/\\\\}" | tr -d ' ')"; }

# NAME STATUS TEXT: compiles dir/in.wasm and runs it; the status 1 with a reason for a refusal
expect() {
	local got=0
	(ulimit -t "$seconds" && compile_module "$parts/front" "$parts/driver" "$parts/baseline" "$dir/in.wasm" "$dir/out") 2>"$dir/said" || got=$?
	if ((got == 0)); then timeout 20 "$dir/out" >"$dir/said" 2>&1 || got=$?; fi
	((got == $2)) && [[ $(<"$dir/said") == *"$3" ]] || fail "$1: status $got, $(head -c 300 "$dir/said")"
	count=$((count + 1))
}
count=0
text() { "$tools" parse "$dir/in.wat" -o "$dir/in.wasm"; }

# calls with 1000 arguments where no code comes from them
{
	echo "(module (type \$t (func (param $(repeat 1000 i32)))) (table 1 funcref) (func (export \"run\") (unreachable)"
	repeat 2000000 '(call_indirect (type $t))'
	echo '))'
} >"$dir/in.wat"
text
expect "calls behind a jump" 134 "wasm trap: wasm \`unreachable\` instruction executed"
# which wasm-tools doesn't write
{ printf '\0asm\1\0\0\0\1%b\1\x60%b' "$(leb 1008)" "$(leb 1001)"; octets 1001 '\x7f'; printf '\0'; } >"$dir/in.wasm"
expect "a type with 1001 parameters" 1 "$(sed -n 's/^(define not-so-many [0-9]*) # //p' frontend/wasmcc/reasons.myair)"

# 100000 functions that say in 6 octets that they have 50000 locals
n=100000
{
	printf '\0asm\1\0\0\0\1\4\1\x60\0\0\3%b%b' "$(leb $((n + 4)))" "$(leb $n)"
	head -c $n /dev/zero
	printf '\7\7\1\3run\0\0\12%b%b' "$(leb $((7 * n + 4)))" "$(leb $n)"
	octets $n '\x06\x01\xd0\x86\x03\x7f\x0b'
} >"$dir/in.wasm"
expect "functions with many locals" 0 ""

# 10000 imports with 1000 parameters
{
	echo "(module (type \$t (func (param $(repeat 1000 i64))))"
	repeat 10000 '(import "a" "b" (func (type $t)))'
	echo '(func (export "run")))'
} >"$dir/in.wat"
text
expect "imports with many parameters" 1 "unknown import: a::b"

# more segments that don't fit than a block has names
{
	echo '(module (memory 1) (table 1 funcref) (func (export "run"))'
	repeat 5000 '(data (i32.const 65537) "") (elem (i32.const 2))'
	echo ')'
} >"$dir/in.wat"
text
expect "segments that don't fit" 134 "wasm trap: undefined element: out of bounds table access"
echo "hostile: $count modules are little work: OK"
