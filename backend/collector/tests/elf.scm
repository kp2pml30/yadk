# A program as an ELF with the collector, from a text of YAIR or, for the kind `lisp`, the core text of a Lisp program
# Usage: elf.scm yair|lisp HALF GROW SHIFT TEXT ELF, for `room` of ../lower.scm
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend yair text program) yr-program)
	(only (frontend yair text check) yk-program) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (frontend lisp tests runtime) nats runtime) (only (backend collector lower) cg-program) (only (backend amd64-baseline image) bl-image)
	(only (backend amd64-bootstrap select) ab-code-end))

(define (made what x) (if (eq? x 'None) (error "elf: refused by" what) (cadr x)))
(define (octets l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
(define (yair text)
	(let ((p (yr-program (made "the reader" (rd-text text)))))
		(if (not (eq? (car p) 'yIs)) (error "elf: refused:" p))
		(let ((c (yk-program (cadr p)))) (if (not (eq? c 'ykOk)) (error "elf: a type:" c)))
		(cadr p)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (rest (drop args 4)) (text (nats (bytevector->list (read-file fs (car rest)))))
			(room (cons 'room (cons (ab-code-end) (map (λ (s) (number->nat (string->number s 10))) (take (cdr args) 3)))))
			(low (if (equal? (car args) "lisp") (made "the pass" (lz-lower (runtime fs) (made "the pushing" (lps-text text)))) (yair text))))
		(write-file fs (cadr rest) (octets (made "the backend" (bl-image (made "the collector" (cg-program room low))))))
		0))
