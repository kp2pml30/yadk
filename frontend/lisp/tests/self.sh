#!/usr/bin/env bash
# The compiler as a program of the Lisp (../self): its numbers (self-nat.scm), then the ELF that ya-lisp makes of its text, which
# compiles texts to the same ELFs as ya-lisp does
# Usage: self.sh [YA-ELAB [DIR]], where DIR keeps compiler.text and compiler.elf
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
out=${2:-$dir}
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

elf() { "$lisp" -I elab -I . frontend/lisp/tests/core-elf.scm "$1" "$2"; }
"$lisp" -I elab -I . frontend/lisp/self/main.scm "$out/compiler.text"
elf "$out/compiler.text" "$out/compiler.elf"
chmod +x "$out/compiler.elf"
echo '(define main (typed (#quote pure) (#quote 1)))' >"$dir/tiny"
{ cat frontend/lisp/self/nat.core "$dir/tiny"; } >"$dir/nat"
for name in tiny nat; do
	elf "$dir/$name" "$dir/want"
	"$out/compiler.elf" <"$dir/$name" >"$dir/got" || fail "$name: exit $?"
	cmp "$dir/want" "$dir/got" || fail "$name: another ELF than that of ya-lisp"
done
got=0
"$out/compiler.elf" <<<'(define main nothing)' >"$dir/got" 2>"$dir/err" || got=$?
[[ $got == 1 && ! -s $dir/got && $(<"$dir/err") == "error: refused" ]] || fail "a name that is not there: exit $got: $(<"$dir/err")"
echo "self: the compiler as an ELF: OK"
