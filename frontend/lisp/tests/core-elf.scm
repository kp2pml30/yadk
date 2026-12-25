# The core text CORE as an ELF, through the pushing, ../lower/lower.scm, the lowering of objects and the backend. With --collector the
# lowering is the one with a collector, as in lcc_amd64Collected of ../compiler. Runs from a tree that has frontend/lisp/lower
# Usage: core-elf.scm [--collector] CORE ELF
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program) (only (backend collector lower) cg-program) (only (backend amd64-baseline image) bl-image)
	(only (backend amd64-bootstrap select) ab-code-end) (only (frontend lisp tests runtime) nats runtime))

(define (made what x) (if (eq? x 'None) (error "core-elf: refused by" what) (cadr x)))
(define (octets l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
# cgc_amd64 of backend/collector/proof/settings.scm
(define room `(room ,(ab-code-end) ,@(map number->nat '(#x1000000000 #x4000000 1))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (collector? (equal? (car args) "--collector")) (args (if collector? (cdr args) args))
			(fs (sys-fs sys)) (text (read-file fs (car args))))
		(if (not text) (error "core-elf: cannot read" (car args)))
		(lets ((blocks (made "the pushing" (lps-text (nats (bytevector->list text)))))
				(low (made "the pass" (lz-lower (runtime fs) blocks)))
				(bottom (made "the lowering of objects" (if collector? (cg-program room low) (ol-program low)))))
			(if (write-file fs (cadr args) (octets (made "the backend" (bl-image bottom)))) 0 (error "core-elf: cannot write" (cadr args))))))
