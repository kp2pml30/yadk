#!/usr/bin/env bash
# The program entry, sys, errors and imports
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
root=$(realpath "$(dirname "$0")/..")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# check NAME STATUS STDERR-PATTERN PROGRAM [ARG ...]: run PROGRAM as NAME.scm; nothing goes to stdout
check() {
	local name=$1 status=$2 pattern=$3 program=$4 err code=0
	shift 4
	printf '%s\n' "$program" >"$name.scm"
	"$lisp" "$name.scm" "$@" >"$name.out" 2>"$name.err" || code=$?
	err=$(<"$name.err")
	[[ $code == "$status" ]] || fail "$name: exit status $code, expected $status; stderr:" "$err"
	[[ ! -s $name.out ]] || fail "$name: wrote to stdout:" "$(<"$name.out")"
	# shellcheck disable=SC2053
	[[ $err == $pattern ]] || fail "$name: unexpected stderr:" "$err"
}

mkdir -p pure
printf '%s\n' '(define-library (pure store) (import (owl toplevel) (ya store)) (export fresh-stats)
	(begin (define (fresh-stats) ((store-stats c-store) ((store-new c-store))))))' >pure/store.scm
check pure-store 0 '(0 0 0 0)' '(import (pure store)) (define (main sys) (debug-print (fresh-stats)) 0)'

# Command line
code=0
"$lisp" >usage.out 2>usage.err || code=$?
[[ $code == 2 && $(<usage.err) == 'usage: ya-lisp FILE [ARG ...]' ]] || fail "no arguments: $code" "$(<usage.err)"
code=0
"$lisp" missing.scm 2>missing.err || code=$?
[[ $code == 1 && $(<missing.err) == 'error: cannot read missing.scm' ]] || fail "missing file: $code" "$(<missing.err)"
check args 0 '#true' '(define (main sys) (debug-print (equal? (command-line sys) (list "args.scm" "a" "b c"))) 0)' a 'b c'

# Exit status: main's result or exit; errors exit with 1 and a message on stderr
check status-0 0 '' '(define (main sys) 0)'
check status-255 255 '' '(define (main sys) 255)'
check exit 7 '' '(define (main sys) (exit sys 7) 3)'
check exit-bad 1 'error: not an exit status: 256' '(define (main sys) (exit sys 256))'
check status-bad 1 'error: main returned a value that is not an exit status 0-255: 256' '(define (main sys) 256)'
check status-symbol 1 "error: main returned a value that is not an exit status 0-255: 'x" "(define (main sys) 'x)"
check no-main 1 'error: no-main.scm does not define a procedure main' '(define x 1)'
check main-arity 1 'error: main was called with 1 instead of 0 arguments:*' '(define (main) 0)'
check error 1 "error: bad thing: 42 \"x\" '(a b)" '(define (main sys) (error "bad thing:" 42 "x" (quote (a b))))'
check car 1 'error: car on non-pair 1' '(define (main sys) (car 1))'
check toplevel-error 1 'error: car on non-pair 1' '(car 1) (define (main sys) 0)'
check unbound 1 "error: cannot load unbound.scm:*What is 'foo'?" '(define (main sys) (foo))'

# Evaluation order is left to right, toplevel forms first
check order 0 $'top-1\ntop-2\nop\n1\n2\n3\ncar\ncdr\nlet-a\nlet-b' "$(cat <<'EOF'
(define (p x) (debug-print x) x)
(define (f . xs) xs)
(p 'top-1)
(define (main sys)
	((begin (debug-print 'op) f) (p 1) (p 2) (p 3))
	(cons (p 'car) (p 'cdr))
	(let ((a (p 'let-a)) (b (p 'let-b))) 0))
(p 'top-2)
EOF
)"

# fs: whole files, #false when they cannot be read or written, strict UTF-8
check fs 0 $'#true\n#false\n#false\n#u8(1 2 255)\n#false\n#false' "$(cat <<'EOF'
(define (main sys)
	(let ((fs (sys-fs sys)))
		(write-file-string fs "text" "héllo\n")
		(debug-print (equal? (read-file-string fs "text") "héllo\n"))
		(debug-print (read-file fs "missing"))
		(debug-print (write-file fs "missing-dir/x" '(1)))
		(write-file fs "bytes" (bytevector 1 2 255))
		(debug-print (read-file fs "bytes"))
		(debug-print (read-file-string fs "bytes"))
		(debug-print (read-file fs (list->string (list 116 101 120 116 0 120))))
		0))
EOF
)"
[[ $(<text) == héllo ]] || fail "fs wrote" "$(<text)"
check fs-surrogate 1 'error: not a Unicode string:*' \
	'(define (main sys) (write-file-string (sys-fs sys) "x" (list->string (list 55296))))'
check fs-not-bytes 1 "error: not a bytevector, a list of bytes or a list of bytevectors: '(256)" \
	"(define (main sys) (write-file (sys-fs sys) \"x\" '(256)))"
check fs-not-chunks 1 "error: not a bytevector, a list of bytes or a list of bytevectors: '(#u8(1) 2)" \
	"(define (main sys) (write-file (sys-fs sys) \"x\" (list (bytevector 1) 2)))"
# after what is there, from bytes and from a file longer than the copy's buffer
check fs-append 0 $'#true\n#true\n#true\n#true\n#false\n#false' "(define (main sys)
	(lets ((fs (sys-fs sys)) (b (make-bytevector 70000 65)))
		(delete-file fs \"tail\")
		(debug-print (append-file fs \"tail\" (list b (bytevector 1))))
		(debug-print (write-file fs \"whole\" '(7)))
		(debug-print (and (append-file-from fs \"whole\" \"tail\") (append-file fs \"whole\" (bytevector 9))))
		(debug-print (equal? (read-file fs \"whole\") (bytevector-append (bytevector 7) b (bytevector 1 9))))
		(debug-print (append-file-from fs \"whole\" \"missing\"))
		(debug-print (append-file-from fs \"missing\" \"tail\"))
		0))"
# a list of bytevectors is written in order, so a file can pass 16 MiB
check fs-chunks 0 '#true' "(define (main sys)
	(let ((b (make-bytevector 9000000 65)))
		(debug-print (write-file (sys-fs sys) \"chunks.out\" (list b (bytevector 10) (bytevector) b)))
		0))"
[[ $(stat -c %s chunks.out) == 18000001 && $(head -c 9000001 chunks.out | tail -c 2 | od -An -tx1) == ' 41 0a' ]] ||
	fail "fs-chunks: wrong file" "$(stat -c %s chunks.out)"
# A file of several MB is one bytevector
head -c 3000000 < <(yes 0123456789) >big.in
check fs-big 0 '3000000 49' "(define (main sys)
	(let* ((fs (sys-fs sys)) (b (read-file fs \"big.in\")))
		(debug-print (bytevector-length b) \" \" (bytevector-u8-ref b 2999998))
		(write-file fs \"big.out\" b)
		0))"
cmp big.in big.out || fail "fs-big: the copy differs"

# A file over the 16 MiB - 1 bytes of a bytevector is an error, not a missing file
head -c 16777215 /dev/zero >max.bin
head -c 16777216 /dev/zero >over.bin
check fs-max 1 $'16777215\nerror: file longer than 16777215 bytes: "over.bin"' '(define (main sys)
	(debug-print (bytevector-length (read-file (sys-fs sys) "max.bin")))
	(read-file (sys-fs sys) "over.bin")
	0)'
# read-file-chunks reads any length in 8 MiB parts, which write-file writes back
head -c 16777217 < <(yes 0123456789) >chunks.in
: >empty.bin
check fs-read-chunks 0 $'(8388608 8388608 1)\n(8388608 8388608)\n(0)\n#false' '(define (main sys)
	(let ((fs (sys-fs sys)))
		(debug-print (map bytevector-length (read-file-chunks fs "chunks.in")))
		(debug-print (map bytevector-length (read-file-chunks fs "over.bin")))
		(debug-print (map bytevector-length (read-file-chunks fs "empty.bin")))
		(debug-print (read-file-chunks fs "missing.bin"))
		(write-file fs "chunks.copy" (read-file-chunks fs "chunks.in"))
		0))'
cmp chunks.in chunks.copy || fail "fs-read-chunks: the copy differs"
# of a FIFO or a device, which could feed the reader forever, at most 16777215 bytes are read
mkfifo pipe.in
check fs-read-special 1 $'(0)\n#false\nerror: not a regular file, longer than 16777215 bytes: "/dev/zero"' '(define (main sys)
	(let ((fs (sys-fs sys)))
		(debug-print (map bytevector-length (read-file-chunks fs "pipe.in")))
		(debug-print (read-file fs "."))
		(read-file-chunks fs "/dev/zero")))'
# delete-file: #true when no file is left, so also for a missing one or one under a file; #false for
# a directory
echo x >gone.txt
mkdir dir.d
check fs-delete 0 $'#true\n#true\n#true\n#false' '(define (main sys)
	(let ((fs (sys-fs sys)))
		(debug-print (delete-file fs "gone.txt"))
		(debug-print (delete-file fs "never.txt"))
		(debug-print (delete-file fs "chunks.in/x"))
		(debug-print (delete-file fs "dir.d"))
		0))'
[[ ! -e gone.txt && -d dir.d ]] || fail "fs-delete: wrong files left"
check make-bytevector 1 $'16777215\nerror: make-bytevector: not a length from 0 to 16777215 16777216' \
	'(define (main sys) (debug-print (bytevector-length (make-bytevector 16777215 7))) (make-bytevector 16777216))'
rm max.bin over.bin
for bytes in "'(-1)" "'(256)" "'(foo)" "'(1 . 2)" 3; do
	check list-bytevector 1 'error: not a list of at most 16777215 bytes' \
		"(define (main sys) (list->bytevector $bytes))"
done

# R7RS names without a meaning for immutable data are unbound, the cheap ones are real
for name in set! set-car! vector-set! string-set! bytevector-u8-set! list-set! vector-fill! string-fill! \
	vector-copy! string-copy! bytevector-copy! dynamic-wind make-parameter parameterize raise \
	raise-continuable with-exception-handler guard error-object? error-object-message \
	error-object-irritants include include-ci let-syntax letrec-syntax; do
	check "unbound-$name" 1 "*What is '$name'?*" "(define x 1) (define (main sys) ($name x 2) 0)"
done
check r7rs 0 $'#(2 3) #(2) #(1 2 3) ab #(98) #u8(104 195 169) hé é (-4 1) -4\n1\n2' '(define (main sys)
	(debug-print (vector-copy (vector 1 2 3) 1) " " (vector-copy (vector 1 2 3) 1 2) " "
		(vector-append (vector 1) (vector 2 3) (vector)) " " (vector->string (vector 97 98)) " "
		(string->vector "ab" 1) " " (string->utf8 "hé") " " (utf8->string (bytevector 104 195 169)) " "
		(utf8->string (bytevector 104 195 169) 1) " "
		(call-with-values (lambda () (floor/ -7 2)) (lambda (q r) (list q r))) " " (floor-quotient 7 -2))
	(vector-for-each debug-print (vector 1 2))
	0)'
check utf8-invalid 1 'error: not UTF-8: #u8(255)' '(define (main sys) (utf8->string (bytevector 255)))'
check utf8-surrogate 1 'error: not a Unicode string:*' '(define (main sys) (string->utf8 (list->string (list 55296))))'
check range 1 "error: not a range 0 <= start <= end <= 2 '(3)" '(define (main sys) (vector-copy (vector 1 2) 3))'

# Records, at the top level and in a body
check record 0 '(1 #true #false)' '(define-record-type point (make-point x y) point? (x point-x) (y point-y))
(define (main sys)
	(define-record-type pair2 (make-pair2 a) pair2? (a pair2-a))
	(debug-print (list (point-x (make-point 1 2)) (point? (make-point 1 2)) (point? (make-pair2 1))))
	0)'

# User code does not get the sys constructor, the system primitive or the runtime
check make-sys 1 "*What is 'make-sys'?" '(define (main sys) (make-sys (list "a")))'
check make-sys-import 1 '*make-sys*' '(import (only (ya sys) make-sys)) (define (main sys) (make-sys 1))'
for name in sys-prim sys ext raw primops run create-type retype; do
	check "hidden-$name" 1 "*What is '$name'?*" "(define (main s) ($name))"
done

# Fixnum ops take fixnums only, so they make no pointer and no userdata
for op in fxand fxior fxxor; do
	check "fixnum-$op" 1 "error: $op: not a fixnum: (1 2)" "(define (main sys) (car ($op (list 1 2) 16777215)))"
	check "fixnum-$op-2" 1 "error: $op: not a fixnum: #false" "(define (main sys) ($op 1 #false))"
done
for op in fx+ fx- fx\* fx\>\>; do
	check "fixnum-$op" 1 "error: $op: not a fixnum: x" "(define (main sys) (lets ((a b ($op 'x 1))) a))"
done
check fixnum-fxqr 1 "error: fxqr: not a fixnum: #true" "(define (main sys) (lets ((a b c (fxqr 0 7 #true))) a))"
check fixnum-userdata 1 'error: fxxor: not a fixnum: #<userdata>' \
	'(import (ya store)) (define (main sys) (fxxor (car ((store-new c-store))) 256))'
check fixnum-signs 0 '(-5 6 1 5 0)' \
	"(define (main sys) (debug-print (list (fxxor -4 1) (fxior 4 2) (fxand -7 1) (lets ((a b (fx+ 2 3))) a) (fxand 1 2))) 0)"
# only a string becomes a symbol: the runtime's interner would take anything else for bytecode
for x in 5 "'abc" '(list 1)'; do
	check string-symbol 1 'error: string->symbol: not a string: *' "(define (main sys) (debug-print (string->symbol $x)) 0)"
done
check string-symbol-ok 0 '#true' '(define (main sys) (debug-print (eq? (string->symbol "abc") (quote abc))) 0)'
# no op makes -0: a zero is 0, not below it
check fixnum-zero 0 '(0 #true #false 0 #true #false)' \
	"(define (main sys) (let ((x (fxxor -4 4)) (y (fxand -4 -8))) (debug-print (list x (= x 0) (< x 0) y (eq? y 0) (< y 0)))) 0)"

# The C store: the VM checks argument kinds, the store its states, marks and terms
store() {
	local name=$1 status=$2 pattern=$3 body=$4
	check "store-$name" "$status" "$pattern" "(import (ya store) (ya store reference))
(define (main sys)
	(let* ((S c-store) (st ((store-new S))))
		$body
		0))"
}
store kind 1 'error: store-unify: argument 2 is not a term: 1' '((store-unify S) st 1 2)'
store kind-fixnum 1 'error: store-lvar: argument 2 is not a fixnum: -1' '((store-lvar S) st -1)'
store kind-list 1 'error: store-app: argument 3 is not a list: 2' '((store-app S) st 1 2)'
store not-term 1 'error: store-app: not a term: 2' "((store-app S) st 1 '(2))"
store userdata 0 '#<userdata> #true' '(lets ((m st2 ((store-fresh S) st))) (debug-print m " " (userdata? m)))'
store stale 1 'error: store-fresh: a stale or foreign state: *' \
	'(lets ((m st2 ((store-fresh S) st))) ((store-fresh S) st))'
store kind-state 1 'error: store-fresh: argument 1 is not a store state: *' \
	'((store-fresh S) (cons (car st) -1))'
store independent 0 '(0 0 0 0) (0 0 1 1)' \
	'(lets ((other ((store-new S))) (m other ((store-fresh S) other))) (debug-print ((store-stats S) st) " " ((store-stats S) other)))'
store foreign-state 1 'error: store-fresh: a stale or foreign state: (#<userdata> . 1)' \
	'(lets ((other ((store-new S))) (m other ((store-fresh S) other))) ((store-fresh S) (cons (car other) (cdr st))))'
store freed 1 'error: store-fresh: a stale or foreign state: *' \
	'(begin (store-free st) ((store-new S)) ((store-fresh S) st))'
store foreign-term 1 'error: store-view: a foreign or removed term: #<userdata>' \
	'(lets ((m st ((store-fresh S) st)) (n other ((store-fresh S) ((store-new S))))) ((store-view S) other m))'
store foreign-mark 1 'error: store-rollback: not a live checkpoint: #<userdata>' \
	'(lets ((m st ((store-checkpoint S) st)) (n other ((store-checkpoint S) ((store-new S))))) ((store-rollback S) other m))'
store dead-term 1 'error: store-view: a foreign or removed term: #<userdata>' \
	'(lets ((k st ((store-checkpoint S) st)) (m st ((store-fresh S) st)) (st ((store-rollback S) st k)))
		((store-view S) st m))'
store dead-mark 1 'error: store-rollback: not a live checkpoint: #<userdata>' \
	'(lets ((k st ((store-checkpoint S) st)) (st ((store-commit S) st k))) ((store-rollback S) st k))'
store formal 1 'error: store-unify: a formal outside a template: #<userdata>' \
	'(lets ((f st ((store-formal S) st 0)) (x st ((store-lvar S) st 0))) ((store-unify S) st f x))'
store define-twice 1 'error: store-define: a head defined already: 5' \
	'(lets ((x st ((store-lvar S) st 0)) (st ((store-define S) st 5 x))) ((store-define S) st 5 x))'
store define-meta 1 'error: store-define: a definition with a metavariable: #<userdata>' \
	'(lets ((m st ((store-fresh S) st))) ((store-define S) st 5 m))'
store fuel 0 '(fuel) (1 0 0 2)clash' '(lets ((a st ((store-lvar S) st 0)) (b st ((store-lvar S) st 1))
		(st ((store-set-fuel S) st 0)) (r st ((store-unify S) st a b)) (st ((store-set-fuel S) st 1))
		(r2 st ((store-unify S) st a b)))
	(debug-print r " " ((store-stats S) st) (car r2)))'
# the reference cannot tell an old state from the current one
check store-ref-stale 0 '0' '(import (ya store) (ya store reference))
(define (main sys)
	(lets ((S reference-store) (st ((store-new S))) (m st2 ((store-fresh S) st)) (n st3 ((store-fresh S) st)))
		(debug-print (lets ((k x as ((store-view S) st3 n))) x))
		0))'

# both NAME STATUS PATTERN BODY: the same body and outcome on the C store and the reference
both() {
	local name=$1 status=$2 pattern=$3 body=$4 S
	for S in 'c-store' reference-store; do
		check "both-$name" "$status" "$pattern" "(import (ya store) (ya store reference))
(define (main sys)
	(lets ((S $S) (st ((store-new S))))
		$body
		0))"
	done
}
both kind-fixnum 1 'error: store-lvar: argument 2 is not a fixnum: -1' '((store-lvar S) st -1)'
both define-twice 1 'error: store-define: a head defined already: 5' \
	'(lets ((x st ((store-lvar S) st 0)) (st ((store-define S) st 5 x))) ((store-define S) st 5 x))'
both define-meta 1 'error: store-define: a definition with a metavariable: *' \
	'(lets ((m st ((store-fresh S) st)) (t st ((store-app S) st 2 (list m)))) ((store-define S) st 5 t))'
# definitions stay acyclic: 5(x) := 5(x) and 5 := 6, 6 := 5 never reach unify
both define-self 1 'error: store-define: a definition that mentions its head: 5' \
	'(lets ((f st ((store-formal S) st 0)) (b st ((store-app S) st 2 (list f))) (b st ((store-app S) st 5 (list b))))
		((store-define S) st 5 b))'
both define-cycle 1 'error: store-define: a head an earlier definition mentions: 6' \
	'(lets ((x st ((store-app S) st 6 #n)) (st ((store-define S) st 5 x)) (y st ((store-app S) st 5 #n)))
		((store-define S) st 6 y))'
both define-dag 0 '#true' \
	'(lets ((c st ((store-app S) st 1 #n)) (st ((store-define S) st 5 c)) (y st ((store-app S) st 5 #n))
			(st ((store-define S) st 6 y)) (z st ((store-app S) st 6 #n)) (r st ((store-unify S) st z c)))
		(debug-print r))'
# a closed head is equal to itself, a metavariable takes it, and a definition of higher rank unfolds to it; what
# would unfold it is out of fuel, and all after it too, equal terms or not
both close-same 0 '#true #true #true (4 1 1)' \
	'(lets ((st ((store-close S) st 5)) (x st ((store-app S) st 5 #n)) (st ((store-define S) st 6 x)) (y st ((store-app S) st 6 #n))
			(m st ((store-fresh S) st)) (r1 st ((store-unify S) st m x)) (st ((store-set-fuel S) st 2)) (r2 st ((store-unify S) st y x))
			(st ((store-set-fuel S) st 1)) (r3 st ((store-unify S) st x x)))
		(debug-print r1 " " r2 " " r3 " " (take ((store-stats S) st) 3)))'
both close-opened 0 '(fuel) (fuel) (7 0)' \
	'(lets ((c st ((store-app S) st 1 #n)) (st ((store-close S) st 5)) (x st ((store-app S) st 5 #n)) (st ((store-set-fuel S) st 7))
			(r1 st ((store-unify S) st x c)) (r2 st ((store-unify S) st c c)))
		(debug-print r1 " " r2 " " (take ((store-stats S) st) 2)))'
both close-rank 0 '(fuel)' \
	'(lets ((st ((store-close S) st 5)) (x st ((store-app S) st 5 #n)) (st ((store-define S) st 6 x)) (y st ((store-app S) st 6 #n))
			(st ((store-rank S) st 5 3)) (r st ((store-unify S) st y x)))
		(debug-print r))'
both close-twice 1 'error: store-close: a head defined already: 5' \
	'((store-close S) ((store-close S) st 5) 5)'
both close-late 1 'error: store-close: a head an earlier definition mentions: 5' \
	'(lets ((x st ((store-app S) st 5 #n))) ((store-close S) ((store-define S) st 6 x) 5))'
# a formal past a definition's arguments is a dummy: each unfolding makes its own metavariable
both define-dummy 0 '#true 2' \
	'(lets ((c st ((store-app S) st 1 #n)) (f0 st ((store-formal S) st 0)) (f1 st ((store-formal S) st 1))
			(body st ((store-app S) st 2 (list f0 f1))) (st ((store-define S) st 5 body))
			(d st ((store-app S) st 5 (list c))) (l0 st ((store-lvar S) st 0)) (l1 st ((store-lvar S) st 1))
			(a0 st ((store-app S) st 2 (list c l0))) (a1 st ((store-app S) st 2 (list c l1)))
			(x st ((store-app S) st 3 (list d d))) (y st ((store-app S) st 3 (list a0 a1)))
			(r st ((store-unify S) st x y)))
		(debug-print r " " (list-ref ((store-stats S) st) 2)))'
# a formal anywhere in an argument, also under an app a metavariable would take
both formal-nested 1 'error: store-unify: a formal outside a template: *' \
	'(lets ((m st ((store-fresh S) st)) (f st ((store-formal S) st 0)) (t st ((store-app S) st 3 (list f))))
		((store-unify S) st m t))'
both dead-mark 1 'error: store-rollback: not a live checkpoint: *' \
	'(lets ((k st ((store-checkpoint S) st)) (st ((store-commit S) st k))) ((store-rollback S) st k))'
both default-fuel 0 '(0 0 0 0) 4294967296' \
	'(debug-print ((store-stats S) st) " " (expt 2 32))'

# app, lvar, formal, instance and resolve return a new state, and the old one is dead in C
for call in '((store-app S) st 1 #n)' '((store-lvar S) st 0)' '((store-formal S) st 0)' \
	'((store-instance S) st c #n)' '((store-resolve S) st c)'; do
	store reuse 1 "error: store-app: a stale or foreign state: *" \
		"(lets ((c st ((store-app S) st 1 #n)) (x st2 $call)) ((store-app S) st 2 #n))"
done

# Term epochs: a handle stays dead after 65,536 truncating rollbacks, and the store refuses the
# rollback that would wrap them at 2^18
store epoch-dead 1 'error: store-view: a foreign or removed term: #<userdata>' \
	'(lets ((k st ((store-checkpoint S) st)) (t st ((store-lvar S) st 0)) (st ((store-rollback S) st k)))
		(let loop ((i 0) (st st))
			(if (< i 65536)
				(lets ((k st ((store-checkpoint S) st)) (x st ((store-lvar S) st 1)))
					(loop (+ i 1) ((store-rollback S) st k)))
				(lets ((u st ((store-app S) st 7 #n))) ((store-view S) st t)))))'
store epoch-limit 1 'error: store-rollback: the epochs of term handles are used up: 262143' \
	'(let loop ((st st))
		(lets ((k st ((store-checkpoint S) st)) (x st ((store-lvar S) st 1)))
			(loop ((store-rollback S) st k))))'

# Effectful and compiler libraries cannot be imported, also with their sources at hand
for lib in '(owl io)' '(owl sys)' '(owl syscall)' '(owl runtime)' '(owl load)' '(owl eval)' '(owl fasl)' '(owl port)'; do
	check import 1 "*I didn't have or find library $lib*" "(import $lib) (define (main sys) 0)"
done
ln -s "$root/owl" owl
check import-source 1 "*What is '*'?*" '(import (owl io)) (define (main sys) 0)'
check import-source-syscall 1 "*What is 'sys'?*" '(import (owl syscall)) (define (main sys) 0)'
rm owl

# Import sets: only, except, prefix, rename and their nesting
mkdir lib
cat >lib/abc.scm <<'EOF'
(define-library (lib abc)
	(import (owl toplevel))
	(export a b c)
	(begin
		(define a 'a)
		(define b 'b)
		(define c 'c)))
EOF
imports() {
	local name=$1 import=$2 expression=$3 expected=$4
	check "$name" 0 "$expected" "(import $import) (define (main sys) (debug-print $expression) 0)"
}
imports plain '(lib abc)' '(list a b c)' '(a b c)'
imports only '(only (lib abc) a b)' '(list a b)' '(a b)'
imports except '(except (lib abc) a)' '(list b c)' '(b c)'
imports prefix '(prefix (lib abc) p-)' '(list p-a p-b p-c)' '(a b c)'
imports rename '(rename (lib abc) (a x))' '(list x b c)' '(a b c)'
imports rename-swap '(rename (lib abc) (a b) (b a))' '(list a b c)' '(b a c)'
imports only-except '(except (only (lib abc) a b) a)' '(list b)' '(b)'
imports prefix-rename '(prefix (rename (only (lib abc) a) (a x)) p-)' '(list p-x)' '(a)'
imports rename-prefix '(rename (prefix (lib abc) p-) (p-c c) (p-a a))' '(list c a p-b)' '(c a b)'
check rename-old 1 "*What is 'a'?*" '(import (rename (lib abc) (a x))) (define (main sys) a)'
check only-other 1 "*What is 'c'?*" '(import (only (lib abc) a)) (define (main sys) c)'
check prefix-old 1 "*What is 'a'?*" '(import (prefix (lib abc) p-)) (define (main sys) a)'
check only-missing 1 "*names what the library does not export:*d*" '(import (only (lib abc) a d)) (define (main sys) 0)'
check except-missing 1 "*names what the library does not export:*d*" '(import (except (lib abc) d)) (define (main sys) 0)'
check rename-missing 1 "*names what the library does not export:*d*" '(import (rename (lib abc) (d x))) (define (main sys) 0)'
check rename-twice 1 "*binds b twice*" '(import (rename (lib abc) (a b))) (define (main sys) 0)'
check rename-malformed 1 "*Malformed import set: (rename (lib abc) (a b c))*" \
	'(import (rename (lib abc) (a b c))) (define (main sys) 0)'

# Libraries load from the program's directory, not the working directory, and include is gone
mkdir -p sub/lib elsewhere/lib
sed 's/(export a b c)/(export a)/; s/abc/abc2/' lib/abc.scm >sub/lib/abc2.scm
sed 's/abc/abc2/' lib/abc.scm >elsewhere/lib/abc2.scm
printf '%s\n' '(import (lib abc2)) (define (main sys) (debug-print (list a b)) 0)' >sub/prog.scm
code=0
(cd elsewhere && "$lisp" ../sub/prog.scm) 2>relative.err || code=$?
[[ $code == 1 && $(<relative.err) == *"What is 'b'?"* ]] || fail "library from the working directory: $code" "$(<relative.err)"
# A library file is evaluated in the kernel, and only its libraries reach the importer
cat >lib/hijack.scm <<'EOF'
(define-library (lib hijack) (export f) (import (owl core)) (begin (define (f) 1)))
(define-syntax main (syntax-rules () ((_ . x) 'hijacked)))
EOF
check library-file 0 '1' '(import (lib hijack)) (define (main sys) (debug-print (f)) 0)'
check library-file-main 7 '' '(define (main sys) 7) (import (lib hijack))'
printf '%s\n' '(define leaked 1)' '(define-library (lib leak) (export f) (import (owl core)) (begin (define (f) 1)))' \
	>lib/leak.scm
check library-file-define 1 "*What is 'define'?*" '(import (lib leak)) (define (main sys) 0)'
# Library names stay under the program's directory; integers are path parts
mkdir lib/1
printf '%s\n' '(define-library (lib 1 2) (export g) (import (owl core)) (begin (define (g) 12)))' >lib/1/2.scm
check library-integer 0 '12' '(import (lib 1 2)) (define (main sys) (debug-print (g)) 0)'
for name in '(.. lib abc)' '(lib/abc)' '(lib -1)' '(lib "abc")' '(|| abc)'; do
	check library-name 1 '*Bad library name:*' "(import $name) (define (main sys) 0)"
done
# A template binds its own names: a name bound at definition time is not put in a binding position,
# quoted symbols stay data, and a library's macros see what the library imports and defines
check macro-define 0 '(0 1)' '(define zz 0)
(define-syntax setz (syntax-rules () ((_ v) (begin (define zz (+ v 1)) (list v zz)))))
(define (main sys) (debug-print (list zz (cadr (let () (setz 0))))) 0)'
check macro-toplevel-define 0 '0' '(define zz 0)
(define-syntax setz (syntax-rules () ((_ v) (define zz v))))
(setz 5)
(define (main sys) (debug-print zz) 0)'
check macro-lambda 0 '3' '(define x 7)
(define-syntax k (syntax-rules () ((_ v) ((lambda (x) (+ x v)) 1))))
(define (main sys) (debug-print (k 2)) 0)'
check macro-quote 0 '(zz zz)' '(define zz 0)
(define-syntax q (syntax-rules () ((_) (quote (zz zz)))))
(define (main sys) (debug-print (q)) 0)'
# a quasiquote is data up to its unquotes (E8.6 review 4)
check macro-quasiquote 0 '(zz 1)' '(define zz 0)
(define-syntax q (syntax-rules () ((_ v) (quasiquote (zz (unquote v))))))
(define (main sys) (debug-print (q 1)) 0)'
# Check every call shape and argument order before crossing the limit.
check apply-long 1 $'64\nerror: car on non-pair apply: a list of more than 64 arguments (spec L4.3)' '(define (main sys)
	(let loop ((n 0) (xs ()))
		(if (equal? xs (apply (lambda args args) xs))
			(if (= n 64) (begin (debug-print n) (apply + (cons n xs)))
				(loop (+ n 1) (cons n xs)))
			(error "apply reordered arguments" n))))'
# do, case-lambda and let-values bind their variables in a template, not to definition-time values
check macro-binders 0 '6 5 6' '(define i 9) (define x 9) (define a 9)
(define-syntax d (syntax-rules () ((_ n) (do ((i 0 (+ i 1)) (acc 0 (+ acc i))) ((= i n) acc)))))
(define-syntax c (syntax-rules () ((_ v) ((case-lambda ((x) (+ x 1))) v))))
(define-syntax l (syntax-rules () ((_ v) (let-values (((a b) (values v 2))) (+ a b)))))
(define (main sys) (debug-print (d 4) " " (c 4) " " (l 4)) 0)'
printf '%s\n' '(define-library (lib setz) (import (owl toplevel)) (export setz twice)
	(begin
		(define (double x) (* 2 x))
		(define-syntax setz (syntax-rules () ((_ v) (define zz v))))
		(define-syntax twice (syntax-rules () ((_ v) (double v))))))' >lib/setz.scm
check macro-library 0 '(5 6)' '(import (lib setz))
(define zz 5)
(setz 1)
(define (main sys) (debug-print (list zz (twice 3))) 0)'
printf 'secret\n' >data.txt
check include 1 '*unknown library term:*include*' \
	'(define-library (x) (export a) (import (owl toplevel)) (include "data.txt")) (define (main sys) 0)'

# The loader's settings are not names user code can bind: a library defined after shadowing them
# still starts from the user kernel
for shadow in '(define-syntax *kernel* (syntax-rules () ((_) 1)))' '(import (rename (owl core) (λ *kernel*)))' \
	'(define *kernel* 1)' '(define *include-dirs* (list "/"))' '(define *features* 1)'; do
	check kernel-shadow 1 "*What is 'sys-prim'?*" "$shadow
(define-library (evil) (export f) (import (owl core)) (begin (define (f) (sys-prim 6 42 #f #f))))
(import (evil))
(define (main sys) (f) 0)"
done

# Primitives the compiler cannot emit fail at compile time, and the VM checks what it runs
check lets-mkt 1 "error: The number of names does not match the values of 'mkt" \
	'(define (main sys) (debug-print (lets ((a b (tuple 1 2))) b)) 0)'
check lets-cons 1 'error: returning 1 instead of 2 values:*' \
	'(define (main sys) (debug-print (lets ((a b (cons 1 2))) b)) 0)'
check lets-values 0 '2' '(define (main sys) (debug-print (lets ((a b (values 1 2))) b)) 0)'
check lets-call 1 'error: returning 1 instead of 2 values:*' \
	'(define (main sys) (lets ((a b (car (list 1)))) (debug-print b)) 0)'
fields() {
	local n=$1 out=
	while ((n--)); do out+=' x'; done
	printf '%s' "$out"
}
check mkt-256 0 '257' "(define (f x) (tuple$(fields 256))) (define (main sys) (debug-print (size (f 1))) 0)"
check mkt-257 1 'error: mkt makes objects of 1-256 fields, not 257' \
	"(define (f x) (tuple$(fields 257))) (define (main sys) (debug-print (size (f 1))) 0)"
for type in 300 -1 16 17 18 "'a" 'x'; do
	check mkt-type 1 'error: mkt needs a literal type 0-63 that is not code or a procedure' \
		"(define (g x) (mkt $type 1 2)) (define (main sys) (debug-print (g 2)) 0)"
done
check mkt-record 0 '#true' "(define (main sys) (debug-print (record? (mkt type-record 'p 1))) 0)"
check bind-value 1 'error: bind is an operator, not a value' \
	'(define (call1 g x) (g x)) (define (main sys) (debug-print (call1 bind (tuple 1 2 3 4 5))) 0)'
check mkt-value 1 'error: mkt is an operator, not a value' \
	'(define (call3 g a b c) (g a b c)) (define (main sys) (debug-print (call3 mkt 1 2 3)) 0)'
check set-procedure 0 '(#false #false)' \
	'(define (f x) (λ () x)) (define (main sys) (debug-print (list (set (f 1) 2 5) (set car 1 1))) 0)'
check hidden-listuple 1 "*What is 'listuple'?*" "(define (main sys) (listuple 17 1 (list 1)))"
check var-args 1 'error: f was called with 1 instead of at least 2 arguments' \
	'(define (f a b . c) c) (define (main sys) (f 1) 0)'
check bind-size 1 'error: bind: not a tuple of 2 fields: #\[1 2 3\]' \
	'(define (g t) (lets ((a b t)) a)) (define (main sys) (debug-print (g (tuple 1 2 3))) 0)'

# Bytevector procedures check their arguments
for expression in '(bytevector-u8-ref exit 1)' '(bytevector-copy exit 0 1)' '(bytevector->list exit)'; do
	check bytevector-arg 1 'error: not a *' "(define (main sys) $expression)"
done

# stdout and stderr through sys, strings as UTF-8
code=0
"$lisp" /dev/stdin >out.txt 2>err.txt <<<'(define (main sys) (write-stdout sys "héllo\n") (write-stderr sys (list 104 105)) (write-stdout sys (bytevector 33)) 0)' || code=$?
[[ $code == 0 && $(<out.txt) == 'héllo
!' && $(<err.txt) == hi ]] || fail "write-stdout: $code" "$(<out.txt)" "$(<err.txt)"
check write-bad 1 'error: not a string, a bytevector or a list of bytes: 5' '(define (main sys) (write-stdout sys 5))'
check write-forged 1 'error: not a sys value: *' "(define (main sys) (write-stdout (tuple 'sys) \"x\"))"

# A closed stderr does not end the program
printf '%s\n' '(define (main sys)
	(let loop ((i 0)) (if (< i 3000) (begin (debug-print "line " i) (loop (+ i 1)))))
	(write-file-string (sys-fs sys) "after.txt" "done")
	7)' >pipe.scm
set +o pipefail
{
	code=0
	"$lisp" pipe.scm 2>&1 >/dev/null || code=$?
	echo "status $code" >pipe.status
} | head -c 1 >/dev/null
set -o pipefail
[[ $(<pipe.status) == 'status 7' && $(<after.txt) == done ]] || fail "closed stderr" "$(<pipe.status)"
