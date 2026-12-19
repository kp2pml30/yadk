# The SX compiler as a program, untrusted: `r34-compile M Args B K` of the module in MODULE (an SX value of type
# `Module`, numerals for naturals), written to OUT.
# Usage: ya-elab -I work work/SX/cc/top/main.scm MODULE OUT B K [ARG ...]
# Exit 0 written; 1 bad usage or input; 2 `r34-compile` gives `err` (the image's extent is past 2^31)

(import (owl toplevel) (ya sys) (SX lisp sx) (SX cc top value) (SX cc top compile))

(define (fail sys code msg)
	(write-stderr sys (string-append "sx-cc: " msg "\n"))
	code)

(define (natural s) (let ((x (string->number s 10))) (and x (integer? x) (>= x 0) x)))

(define (octets? s) (or (eq? s 'SNil) (and (< (nat->number (cadr s)) 256) (octets? (caddr s)))))

(define (to-seq l) (if (null? l) 'SNil (list 'SCons (number->nat (car l)) (to-seq (cdr l)))))

(define (from-list l)
	(let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(let* ((args (cdr (command-line sys))) (nums (and (>= (length args) 4) (map natural (cddr args)))))
		(cond
			((or (not nums) (not (all (λ (x) x) nums)))
				(fail sys 1 "usage: main.scm MODULE OUT B K [ARG ...], B K ARG naturals"))
			# a hypothesis of the main theorem; 2^K cells per table
			((>= (cadr nums) 20) (fail sys 1 "K must be below 20"))
			(else
				(let* ((text (read-file-string (sys-fs sys) (car args))) (m (and text (sx-read-value text))))
					(cond
						((not text) (fail sys 1 (string-append "cannot read " (car args))))
						((not (and m (sx-value-of? sx-top-compile 'Module m)))
							(fail sys 1 (string-append (car args) ": not 1 SX value of type Module")))
						((not (octets? (caddr (cdr m)))) (fail sys 1 (string-append (car args) ": a data entry past 255")))
						(else
							(let ((r (r34-compile m (to-seq (cddr nums)) (number->nat (car nums)) (number->nat (cadr nums)))))
								(if (eq? r 'err)
									(fail sys 2 "err: the image does not fit below 2^31")
									(let ((img (from-list (cadr r))))
										(if (write-file (sys-fs sys) (cadr args) img)
											0
											(fail sys 1 (string-append "cannot write " (cadr args))))))))))))))
