# The SX compiler as a program, untrusted: `r34-compile M Args B K` of the module in MODULE (an SX value of type
# `Module`, numerals for naturals), written to OUT. Checked of the main theorem's hypotheses: `K < 20`, `ws_w64 B`,
# `fg_stk` (ARGs typed as function 0's parameters), data octets; not checked: `ws_valid M`, `fg_room`
# Usage: ya-elab -I work -I . bootstrap/sx-compiler/src/top/main.scm MODULE OUT B K [ARG ...]
# Exit 0 written; 1 bad usage or input; 2 `r34-compile` gives `err` (the image's extent is past 2^31)

(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (bootstrap sx-compiler src top value) (bootstrap sx-compiler src top compile))

(define (fail sys code msg)
	(write-stderr sys (string-append "sx-cc: " msg "\n"))
	code)

(define (natural s) (let ((x (string->number s 10))) (and x (integer? x) (>= x 0) x)))

(define (seq-list s) (if (eq? s 'SNil) '() (cons (cadr s) (seq-list (caddr s)))))

(define (octets? s) (all (λ (x) (< (nat->number x) 256)) (seq-list s)))

# `fg_stk (ws_params (fe_fn M mz)) Args`: 1 argument per parameter, below 2^32 for `I32`, 2^64 for `I64`
(define (stack? m args)
	(let* ((fs (seq-list (cadr m))) (ps (if (null? fs) '() (seq-list (cadr (car fs))))))
		(and (= (length ps) (length args))
			(all (λ (x) x) (zip (λ (p a) (< a (if (eq? p 'I32) 4294967296 18446744073709551616))) ps args)))))

(define (to-seq l) (if (null? l) 'SNil (list 'SCons (number->nat (car l)) (to-seq (cdr l)))))

(define (from-list l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(let* ((args (cdr (command-line sys))) (nums (and (>= (length args) 4) (map natural (cddr args)))))
		(cond
			((or (not nums) (not (all (λ (x) x) nums)))
				(fail sys 1 "usage: main.scm MODULE OUT B K [ARG ...], B K ARG naturals"))
			# 2^K cells per table
			((>= (cadr nums) 20) (fail sys 1 "K must be below 20"))
			((>= (car nums) 18446744073709551616) (fail sys 1 "B must be below 2^64"))
			(else
				(let* ((text (read-file-string (sys-fs sys) (car args))) (m (and text (sx-read-value text))))
					(cond
						((not text) (fail sys 1 (string-append "cannot read " (car args))))
						((not (and m (sx-value-of? sx-top-compile 'Module m)))
							(fail sys 1 (string-append (car args) ": not 1 SX value of type Module")))
						((not (octets? (cadddr m))) (fail sys 1 (string-append (car args) ": a data entry past 255")))
						((not (stack? m (cddr nums)))
							(fail sys 1 "ARG must be 1 per parameter of function 0, of its type"))
						(else
							(let ((r (r34-compile m (to-seq (cddr nums)) (number->nat (car nums)) (number->nat (cadr nums)))))
								(if (eq? r 'err)
									(fail sys 2 "err: the image does not fit below 2^31")
									(let ((img (from-list (cadr r))))
										(if (write-file (sys-fs sys) (cadr args) img)
											0
											(fail sys 1 (string-append "cannot write " (cadr args))))))))))))))
