# The core text CORE as an ELF, through the pushing, ../lower/lower.scm, the lowering of objects and the backend. With --collector the
# lowering is the one with a collector, as in lcc_amd64Collected of ../compiler; with --room its halves have HALF octets, and GROW more
# or twice what is in use are taken before the next collection. Runs from a tree that has frontend/lisp/lower
# Usage: core-elf.scm [--collector | --room HALF GROW] CORE ELF
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend lisp push text) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program) (only (backend collector lower) cg-program) (only (backend amd64-baseline image) bl-image)
	(only (backend amd64-bootstrap select) ab-code-end) (only (frontend lisp tests runtime) nats runtime))

(define (made what x) (if (eq? x 'None) (error "core-elf: refused by" what) (cadr x)))
(define (octets l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (nat->number (cadr l)) out)))))
# cgc_amd64 of backend/collector/proof/settings.scm
(define (room half grow) `(room ,(ab-code-end) ,@(map number->nat (list half grow 1))))
# (ROOM . OTHERS), ROOM is #f without a collector
(define (with-room args)
	(cond
		((equal? (car args) "--collector") (cons (room #x1000000000 #x4000000) (cdr args)))
		((equal? (car args) "--room") (cons (room (string->number (cadr args)) (string->number (caddr args))) (cdddr args)))
		(else (cons #f args))))

(define (main sys)
	(lets ((asked (with-room (cdr (command-line sys)))) (room (car asked)) (args (cdr asked)) (fs (sys-fs sys)) (text (read-file fs (car args))))
		(if (not text) (error "core-elf: cannot read" (car args)))
		(lets ((blocks (made "the pushing" (lps-text (nats (bytevector->list text)))))
				(low (made "the pass" (lz-lower (runtime fs) blocks)))
				(bottom (made "the lowering of objects" (if room (cg-program room low) (ol-program low)))))
			(if (write-file fs (cadr args) (octets (made "the backend" (bl-image bottom)))) 0 (error "core-elf: cannot write" (cadr args))))))
