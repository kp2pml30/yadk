# The core text CORE as an ELF, through the pushing, ../lower/lower.scm, the lowering of objects and the backend. Runs from a tree that
# has frontend/lisp/lower
# Usage: core-elf.scm CORE ELF
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program) (only (backend amd64-baseline image) bl-image) (only (frontend lisp tests runtime) nats runtime))

(define (made what x) (if (eq? x 'None) (error "core-elf: refused by" what) (cadr x)))
(define (octets l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (text (read-file fs (car args))))
		(if (not text) (error "core-elf: cannot read" (car args)))
		(lets ((blocks (made "the pushing" (lps-text (nats (bytevector->list text)))))
				(low (made "the pass" (lz-lower (runtime fs) blocks))))
			(write-file fs (cadr args) (octets (made "the backend" (bl-image (made "the lowering of objects" (ol-program low))))))
			0)))
