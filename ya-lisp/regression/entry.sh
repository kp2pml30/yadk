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
check fs-not-bytes 1 "error: not a bytevector or a list of bytes: '(256)" \
	"(define (main sys) (write-file (sys-fs sys) \"x\" '(256)))"
# A file of several MB is one bytevector
head -c 3000000 < <(yes 0123456789) >big.in
check fs-big 0 '3000000 49' "(define (main sys)
	(let* ((fs (sys-fs sys)) (b (read-file fs \"big.in\")))
		(debug-print (bytevector-length b) \" \" (bytevector-u8-ref b 2999998))
		(write-file fs \"big.out\" b)
		0))"
cmp big.in big.out || fail "fs-big: the copy differs"

# Records, at the top level and in a body
check record 0 '(1 #true #false)' '(define-record-type point (make-point x y) point? (x point-x) (y point-y))
(define (main sys)
	(define-record-type pair2 (make-pair2 a) pair2? (a pair2-a))
	(debug-print (list (point-x (make-point 1 2)) (point? (make-point 1 2)) (point? (make-pair2 1))))
	0)'

# sys cannot be forged: no constructor is reachable, and a lookalike is rejected
check make-sys 1 "*What is 'make-sys'?" '(define (main sys) (make-sys (list "a")))'
check make-sys-import 1 '*make-sys*' '(import (only (ya sys) make-sys)) (define (main sys) (make-sys 1))'
check forged 1 'error: not a sys value: *' \
	"(define (main sys) (command-line (mkt type-record (list 'sys) (list \"forged\"))))"
check forged-fs 1 'error: not an fs value: *' \
	"(define (main sys) (read-file (mkt type-record (list 'fs)) \"x\"))"
for name in sys-prim sys raw primops halt run set-ticker; do
	check "hidden-$name" 1 "*What is '$name'?*" "(define (main s) ($name))"
done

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

# No procedure takes apart or builds closures, code or raw data; tuples and records stay open
for expression in '(object->list exit)' '(tuple->list debug-print)' '(let ((t exit)) (lets ((a b t)) a))' \
	'(listuple type-bytecode 2 (list 1 2))' '(mkt type-proc exit)' '(bytevector-u8-ref exit 1)' \
	'(bytevector-copy exit 0 1)' '(bytevector->list exit)'; do
	check opener 1 'error: not a *' "(define (main sys) $expression)"
done
check opener-ref 0 '(#false #false)' '(define (main sys) (debug-print (list (ref exit 1) (set exit 1 1))) 0)'
for name in get-word-size create-type sys-prim raw; do
	check "dropped-$name" 1 "*What is '$name'?*" "(define (main s) ($name))"
done
# The compiler once knew mkt and bind as symbols, which anyone can make
for forge in "('__mkt__ type-bytecode 1 2)" "('__bind__ exit (λ (a b) a))" \
	'((string->symbol "__mkt__") type-bytecode 1 2)'; do
	check forge 1 'error: *' "(define (main sys) (debug-print $forge) 0)"
done
check open 0 '(#\[1 x\] (1 2) #\[1 2 3\] 2 (1 2 2 3) 1/2)' \
	"(define (main sys)
	(let ((t (tuple 1 2)) (p (cons 2 3)) (r (mkt type-record 'point 1 2)))
		(lets ((a b t) (c d p))
			(debug-print (list (set t 2 'x) (tuple->list t) (mkt type-tuple 1 2 3) (ref r 3) (list a b c d) (/ 1 2)))
			0)))"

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
