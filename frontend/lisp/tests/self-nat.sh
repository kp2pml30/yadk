#!/usr/bin/env bash
# The numbers of the compiler as a program of the Lisp, ../self/nat.core, run by ya-lisp against its own (self-nat.scm)
# Usage: self-nat.sh [YA-ELAB]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
program=$(mktemp)
trap 'rm -f -- "$program"' EXIT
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
} >"$program"
"$lisp" -I elab -I . "$program"
