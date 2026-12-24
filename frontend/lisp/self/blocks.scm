# How many blocks the collector makes of the core text TEXT for TARGET, and the most that it takes, which has to do with the 1st number
# of its room
# Usage: blocks.scm TARGET TEXT
(import (owl toplevel) (ya sys) (bootstrap sx lang sx) (frontend lisp self target) (only (frontend lisp push text) lps-text)
	(only (frontend lisp lower lower) lz-lower) (only (backend collector lower) cg-program) (only (frontend lisp tests runtime) nats runtime))

(define (made what x) (if (eq? x 'None) (error "blocks: refused by" what) (cadr x)))
(define (len l) (let loop ((l l) (n 0)) (if (eq? l 'Nil) n (loop (caddr l) (+ n 1)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (target (string->symbol (car args))) (room (target-room target))
			(blocks (made "the pushing" (lps-text (nats (bytevector->list (read-file fs (cadr args)))))))
			(low (made "the pass" (lz-lower (target-runtime target (runtime fs)) blocks)))
			(all (len (made "the collector" (cg-program room low)))))
		(if (write-stdout sys
				(string->bytes (str (car args) ": " (len blocks) " blocks of the pushing, " (len low) " of the pass, " all " of the collector, which takes up to "
					(- (nat->number (cadr room)) 10) "\n")))
			0 1)))
