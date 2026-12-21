#!/usr/bin/env bash
# SX (bootstrap/sx/lang): the unit tests, programs whose refusal ends their load, at expansion and at
# the check, and programs whose code does not depend on the scope they load in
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

"$lisp" -I work -I . elab/tests/sx/unit.scm

# NAME KEY PROGRAM: PROGRAM must fail to load, refused for KEY
refused-program() {
	printf '%s\n(define (main sys) 0)\n' "$3" >"$s/$1.scm"
	code=0
	"$lisp" -I work -I . "$s/$1.scm" >"$s/$1.log" 2>&1 || code=$?
	[[ $code != 0 ]] || fail "$1: loaded"
	grep -qE "SX refused:\"? '?\($2 " "$s/$1.log" || fail "$1: not refused for $2" "$(<"$s/$1.log")"
}

# NAME KEY BODY: a program with BODY in its define-sx must fail to load, refused for KEY
refused() {
	refused-program "$1" "$2" "$(printf '(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))\n(define-sx p (sx-nat)\n%s)' "$3")"
}
refused set set! '(define-fn (f (x Nat)) Nat (set! x 1))'
refused exhaustive non-exhaustive "(define-fn (f (x Nat)) Nat (match x ('Z x)))"
refused host non-sx-call '(define-fn (f (x Nat)) Nat (+ x 1))'
refused name duplicate '(define-fn (p (x Nat)) Nat x)'
refused canonical canonical '(define-fn (dbl (x Nat)) Nat `(B0 ,x))'
refused-program dep-function duplicate \
	"(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat)) (define-sx nat-inc (sx-nat) (define-fn (f (x Nat)) Nat x))"
refused-program dep-program duplicate \
	"(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat)) (define-sx sx-nat (sx-nat) (define-fn (f (x Nat)) Nat x))"
refused-program forged-dep dep \
	"(import (owl toplevel) (bootstrap sx lang sx)) (define q (list 'sx-program '() '() (list '(fn length () ((x U)) U () (var x) (define-fn (length (x U)) U x))) '())) (define-sx p (q) (define-type U (or 'U)))"

# NAME PROGRAM: PROGRAM loads and its main returns 0
accepted() {
	printf '%s\n' "$2" >"$s/$1.scm"
	"$lisp" -I work -I . "$s/$1.scm" >"$s/$1.log" 2>&1 || fail "$1: exit $?" "$(<"$s/$1.log")"
}
accepted accepted "(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
(define-sx p (sx-nat) (define-fn (f (x Nat)) Nat (nat-inc x)))
(define (main sys) (if (equal? (f '(B1 Z)) '(B0 (B1 Z))) 0 1))"
# a dep's function hidden by the host does not change the program
accepted dep-hidden "(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
(define (nat-inc x) 'Z)
(define-sx p (sx-nat) (define-fn (f (x Nat)) Nat (nat-inc x)))
(define (main sys) (if (equal? (f '(B1 Z)) '(B0 (B1 Z))) 0 1))"
# nor do host functions of the names the runtime of SX would use
accepted hygiene "(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
(define (eq? a b) #t)
(define (car x) 'B1)
(define (cdr x) '(Z))
(define (pair? x) #f)
(define (list . xs) 'Z)
(define (error . xs) 'Z)
(define (apply . xs) 'Z)
(define-sx p (sx-nat)
	(define-fn (f (x Nat)) Nat
		(match x ('Z 'Z) (('B0 n) (if (nat-eq n 1) \`(B1 ,n) 'Z)) (('B1 n) \`(B0 (B1 ,n))))))
(define (main sys) (if (and (equal? (f '(B0 (B1 Z))) '(B1 (B1 Z))) (equal? (f '(B1 Z)) '(B0 (B1 Z)))) 0 1))"
# the code is expanded where define-sx is used: host macros of the names of its variables, functions,
# temporaries and of ya-lisp's forms do not change it
accepted hygiene-macros "(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
(define-syntax if (syntax-rules () ((if . x) 'Z)))
(define-syntax let (syntax-rules () ((let . x) 'Z)))
(define-syntax and (syntax-rules () ((and . x) #f)))
(define-syntax n (syntax-rules () ((n . x) 'Z)))
(define-syntax f (syntax-rules () ((f . x) 'Z)))
(define-syntax nat-eq (syntax-rules () ((nat-eq . x) 'False)))
(define-syntax sx/m0 (syntax-rules () ((sx/m0 . x) 'Z)))
(define-syntax sx/k0 (syntax-rules () ((sx/k0 . x) 'Z)))
(define (cons a b) 'Z)
(define-sx p (sx-nat)
	(define-fn (f (x Nat)) Nat
		(match (nat-inc x)
			('Z 'Z)
			(('B0 n) (if (nat-eq n 1) \`(B1 ,n) (let ((m (nat-inc n))) m)))
			((or ('B1 'Z) ('B1 ('B0 _))) x)
			(('B1 n) \`(B0 (B1 ,n))))))
(define (main sys)
	(_branch 0 (equal? (f '(B1 Z)) '(B1 (B1 Z))) #f 1
		(_branch 0 (equal? (f '(B1 (B1 Z))) '(B1 (B1 Z))) #f 2
			(_branch 0 (equal? (f 'Z) 'Z) #f 3
				(_branch 0 (equal? (f '(B0 (B0 (B1 Z)))) '(B0 (B0 (B1 Z)))) #f 4 0)))))"
echo "sx: OK"
