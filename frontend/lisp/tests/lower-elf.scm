# The programs `elves` of programs.scm as ELFs: DIR/N.elf, through ../lower/lower.scm, the lowering of objects and the backend
# Usage: lower-elf.scm DIR
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (only (frontend lisp push push) lps-text) (only (frontend lisp lower lower) lz-lower)
	(only (backend object lower) ol-program) (only (backend amd64-bootstrap image) ab-image) (only (frontend lisp tests runtime) nats runtime)
	(only (frontend lisp tests programs) elves))

(define (main sys)
	(let ((dir (cadr (command-line sys))) (fs (sys-fs sys)))
		(define (made what x) (if (eq? x 'None) (error "lower-elf: refused by" what) (cadr x)))
		(define run (runtime fs))
		(for-each
			(λ (c)
				(let* ((n (car c)) (source (cdr c)) (blocks (made "the pushing" (lps-text (nats (string->bytes source))))) (low (made "the pass" (lz-lower run blocks)))
						(elf (made "the backend" (ab-image (made "the lowering of objects" (ol-program low))))))
					(let loop ((l elf) (out '()))
						(if (eq? l 'Nil) (write-file fs (str dir "/" n ".elf") (reverse out)) (loop (caddr l) (cons (nat->number (cadr l)) out))))))
			(zip cons (iota 0 1 (length elves)) elves))
		0))
