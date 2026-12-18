#!/usr/bin/env bash
# SX (work/SX/lisp): the unit tests, and programs whose refusal ends their load, at expansion and
# at the check
# Usage: sx.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sx
cd "$(dirname "$0")/../.."
mkdir -p "$s"

fail() {
	printf 'sx: %s\n' "$@" >&2
	exit 1
}

"$lisp" -I work ya-elab/tests/sx/unit.scm

# NAME KEY BODY: a program with BODY in its define-sx must fail to load, naming KEY
refused() {
	printf '(import (owl toplevel) (SX lisp sx) (SX lisp nat))\n(define-sx p (sx-nat)\n%s)\n(define (main sys) 0)\n' "$3" >"$s/$1.scm"
	code=0
	"$lisp" -I work "$s/$1.scm" >"$s/$1.log" 2>&1 || code=$?
	[[ $code != 0 ]] || fail "$1: loaded"
	grep -q "SX refused:" "$s/$1.log" && grep -q "$2" "$s/$1.log" || fail "$1: not refused for $2" "$(<"$s/$1.log")"
}
refused set set! '(define-fn (f (x Nat)) Nat (set! x 1))'
refused exhaustive non-exhaustive "(define-fn (f (x Nat)) Nat (match x ('Z x)))"
refused host non-sx-call '(define-fn (f (x Nat)) Nat (+ x 1))'
refused name duplicate '(define-fn (p (x Nat)) Nat x)'

# an accepted program loads and runs
printf '(import (owl toplevel) (SX lisp sx) (SX lisp nat))\n(define-sx p (sx-nat) (define-fn (f (x Nat)) Nat (nat-inc x)))\n(define (main sys) (if (equal? (f (quote (B1 Z))) (quote (B0 (B1 Z)))) 0 1))\n' >"$s/accepted.scm"
"$lisp" -I work "$s/accepted.scm" >"$s/accepted.log" 2>&1 || fail "accepted: exit $?" "$(<"$s/accepted.log")"
echo "sx: OK"
