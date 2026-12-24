# What the compiler for TARGET gives for the core text TEXT, by ya-lisp
# Usage: compile.scm TARGET TEXT OUT
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend lisp self target) (only (frontend lisp push text) lps-text)
	(only (frontend lisp lower lower) lz-lower) (only (backend collector lower) cg-program) (only (frontend lisp tests runtime) nats runtime))

(define (made what x) (if (eq? x 'None) (error "compile: refused by" what) (cadr x)))
(define (octets l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (target (string->symbol (car args))) (text (read-file fs (cadr args))))
		(if (not text) (error "compile: cannot read" (cadr args)))
		(lets ((blocks (made "the pushing" (lps-text (nats (bytevector->list text)))))
				(low (made "the pass" (lz-lower (target-runtime target (runtime fs)) blocks)))
				(bottom (made "the collector" (cg-program (target-room target) low))))
			(if (write-file fs (caddr args) (octets (made "the backend" ((caddr (target-backend target)) bottom)))) 0
				(error "compile: cannot write" (caddr args))))))
