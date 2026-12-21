#!/usr/bin/env bash
# Calls at the most arguments the compiler fits in byte registers, and the first count past them
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

too_many="error: Error in bytecode assembly:  '(\"an operand is not a byte, too many arguments or values in one procedure?\" *"

# check NAME STATUS STDERR-PATTERN PROGRAM: run PROGRAM as NAME.scm; nothing goes to stdout
check() {
	local name=$1 status=$2 pattern=$3 program=$4 err code=0
	printf '(import (owl toplevel))\n%s\n' "$program" >"$name.scm"
	"$lisp" "$name.scm" >"$name.out" 2>"$name.err" || code=$?
	err=$(<"$name.err")
	[[ $code == "$status" ]] || fail "$name: exit status $code, expected $status; stderr:" "$err"
	[[ ! -s $name.out ]] || fail "$name: wrote to stdout:" "$(<"$name.out")"
	# shellcheck disable=SC2053
	[[ $err == $pattern ]] || fail "$name: unexpected stderr:" "$err"
}

# N computed arguments to a procedure in a register
spread() {
	printf '(define (tally . xs) (length xs))\n(define (spread f x) (f %s))\n' "$(seq -f '(+ x %g)' -s ' ' 0 $(($1 - 1)))"
	printf '(define (main sys) (debug-print (spread tally 1)) 0)\n'
}
check call-249 0 249 "$(spread 249)"
check call-250 1 "$too_many" "$(spread 250)"

# N parameters passed on rotated, one cycle through all argument registers: its save takes the
# register past them, the last that fits a byte at 248
rotate() {
	printf '(define (g . xs) xs)\n(define (f %s) (g %s p0))\n' "$(seq -f 'p%g' -s ' ' 0 $(($1 - 1)))" "$(seq -f 'p%g' -s ' ' 1 $(($1 - 1)))"
	printf '(define (main sys) (let ((r (f %s))) (debug-print (list (length r) (car r) (list-ref r %d)))) 0)\n' "$(seq -s ' ' 0 $(($1 - 1)))" $(($1 - 1))
}
check rotate-248 0 '(248 1 0)' "$(rotate 248)"
check rotate-249 1 "$too_many" "$(rotate 249)"

# var-args stores the rest list in the register past the fixed ones: R[acc + 3]
check var-args-248 0 '(0 245 2 (246 247))' "(define (g $(seq -f 'a%g' -s ' ' 0 245) . rest) (list a0 a245 (length rest) rest))
(define (main sys) (debug-print (g $(seq -s ' ' 0 247))) 0)"
check var-args-249 1 "$too_many" "(define (g $(seq -f 'a%g' -s ' ' 0 246) . rest) rest)
(define (main sys) (debug-print (g $(seq -s ' ' 0 248))) 0)"

# the arity error copies the registers of all 248 arguments, and the error handler in R0 survives the call
check arity-248 1 "error: * was called with 248 instead of 1 arguments:"$'\n - 1\n*\n - 248' "(define (one x) x)
(define (main sys) (one $(seq -s ' ' 1 248)) 0)"
echo "many arguments OK"
