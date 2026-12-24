#!/usr/bin/env bash
# The compiler as a program of the Lisp (../self): its numbers (self-nat.scm), then for amd64 and for WASM what ya-lisp makes of its
# text, which compiles texts to the same octets as ya-lisp does
# Usage: self.sh [YA-ELAB [DIR [WASMTIME]]], where DIR keeps TARGET.text, amd64.elf and wasm.wasm
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
out=${2:-$dir} wasmtime=${3:-wasmtime}
fail() { echo "self: $*" >&2; exit 1; }
{
	echo '(import (owl toplevel))'
	# `eq?` of today is false for some equal integers of 30 bits
	echo '(define same-word? eq?)'
	echo '(define f (letrec ((eq? (lambda (a b) (if (integer? a) (if (integer? b) (= a b) #f) (same-word? a b))))'
	# each definition as a binding of `letrec`
	while IFS= read -r line; do
		line=${line//#quote/quote} line=${line//#lambda/lambda} line=${line//#if/if}
		printf '%s\n' "${line/#(define /(}"
	done <frontend/lisp/self/nat.core
	echo ') (lambda (name) (case name'
	grep -oE '^\(define [^ ]+' frontend/lisp/self/nat.core | while read -r _ name; do echo "(($name) $name)"; done
	echo '(else (error "self: not in nat.core:" name))))))'
	cat frontend/lisp/tests/self-nat.scm
} >"$dir/nat.scm"
"$lisp" -I elab -I . "$dir/nat.scm"

# made TARGET TEXT OUT: by ya-lisp; compiled TARGET: by the compiler, from stdin to stdout
made() {
	case $1 in
		amd64) "$lisp" -I elab -I . frontend/lisp/tests/core-elf.scm "$2" "$3" && chmod +x "$3" ;;
		wasm) "$lisp" -I elab -I . frontend/lisp/tests/lower-wasm.scm "$dir" "$2" && mv "$dir/0.wasm" "$3" ;;
	esac
}
compiled() {
	case $1 in
		amd64) "$out/amd64.elf" ;;
		wasm) "$wasmtime" "$out/wasm.wasm" ;;
	esac
}
echo '(define main (typed (#quote pure) (#quote 1)))' >"$dir/tiny"
{ cat frontend/lisp/self/nat.core "$dir/tiny"; } >"$dir/nat"
while read -r target program; do
	"$lisp" -I elab -I . frontend/lisp/self/main.scm "$target" "$out/$target.text"
	made "$target" "$out/$target.text" "$out/$program"
	for name in tiny nat; do
		made "$target" "$dir/$name" "$dir/want"
		compiled "$target" <"$dir/$name" >"$dir/got" || fail "$target, $name: exit $?"
		cmp "$dir/want" "$dir/got" || fail "$target, $name: not what ya-lisp gives"
	done
	got=0
	compiled "$target" <<<'(define main nothing)' >"$dir/got" 2>"$dir/err" || got=$?
	[[ $got == 1 && ! -s $dir/got && $(<"$dir/err") == "error: refused" ]] ||
		fail "$target, a name that is not there: exit $got: $(<"$dir/err")"
	echo "self: the compiler for $target, compiled for it: OK"
done <<<$'amd64 amd64.elf\nwasm wasm.wasm'
