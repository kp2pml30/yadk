# The cases of sxc-cases through the baseline compiler, the lowering and the backend against ya-lisp: a program gives its input
# if each call has the value it has in ya-lisp, else exits with 1. Writes DIR/NAME.elf and prints `NAME EXIT` for
# elab/tests/sx-baseline.sh; `heap-K` and `stack-K` are 1 deep recursion with room for 2^K octets or slots
# Usage: ya-elab -I . -I elab/tests/sx THIS DIR

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (backend amd64-bootstrap image) (backend object lower) (frontend sx source read)
	(frontend sx source eval) (frontend sx baseline stack) (sxc-progs) (sxc-cases))

# the input of the compiler has no `sx-equal?`: the cases about it are left out, and a value is compared as a pattern
(define taken (filter (λ (c) (not (member (car c) '("equal" "equal-wide")))) cases))
(define (function f) (if (eq? f 'list-append) 'append-nats f))
(define (pattern v) (if (pair? v) (cons (list 'quote (car v)) (map pattern (cdr v))) (list 'quote v)))
(define (main-of name calls)
	(list 'define-fn (list (string->symbol (string-append "main-" name)) '(input (List Nat))) 'Out
		(foldr
			(λ (c more) (list 'match (cons (function (car c)) (map (λ (a) (list 'quote a)) (cadr c))) (list (pattern (caddr c)) more) '(_ 'err)))
			'(quasiquote (ok (unquote input))) calls)))
(define program
	(sx-checked (list sx-t-progs)
		(append
			(list '(define-type Out (or ('ok (List Nat)) 'err))
				'(define-fn (append-nats (a (List Nat)) (b (List Nat))) (List Nat) (list-append a b))
				(main-of "down" (down-calls 60)))
			(map (λ (c) (main-of (car c) (case-calls c))) taken))))

(define (word c) (list 'bConst (number->nat 64) (number->nat c)))
# the lowered blocks B with the constant TO for FROM
(define (with-constant b from to)
	(define f (word from))
	(define t (word to))
	(let walk ((b b)) (cond ((equal? b f) t) ((pair? b) (cons (walk (car b)) (walk (cdr b)))) (else b))))
(define arena (<< 1 40))
(define slots (<< 1 28))

(define (main sys)
	(define dir (cadr (command-line sys)))
	(define (made what x) (if (eq? x 'None) (error "sx-baseline: refused by " what) (cadr x)))
	(define (lowered name)
		(made "the lowering" (ol-program (made "the compiler" (sk-compile (sx-source-of program (string->symbol (string-append "main-" name))))))))
	(define (write name blocks want)
		(write-file (sys-fs sys) (string-append dir "/" name ".elf") (map nat->number (from-list (made "the backend" (ab-image blocks)))))
		(write-stdout sys (string-append name " " want "\n")))
	(define down (lowered "down"))
	(define (sweep name from base ks)
		(for-each
			(λ (k)
				(lets ((blocks (with-constant down from (+ base (<< 1 k)))))
					(if (equal? blocks down) (error "sx-baseline: no constant " from))
					(write (string-append name "-" (number->string k 10)) blocks "sweep")))
			ks))
	(for-each (λ (c) (write (car c) (lowered (car c)) (if (pair? (cdddr c)) (number->string (list-ref c 4) 10) "0"))) taken)
	# the stack takes 8 octets a slot
	(sweep "heap" arena (* 8 slots) (iota 6 2 17))
	(sweep "stack" slots 0 (iota 3 1 11))
	0)
