# The YAIR texts FILE ... are the same datums when they come out of the expander
# Usage: unchanged.scm FILE ...
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of strip)
	(only (frontend myair print) print-blocks))

(define (main sys)
	(define (blocks f text) (filter (λ (d) (eq? (car d) 'block)) (map strip (read-datums f (string->bytes text)))))
	(for-each
		(λ (f)
			(lets ((text (read-file-string (sys-fs sys) f)) (out (print-blocks (blocks-of (expand-program (read-datums f (string->bytes text)))))))
				(let loop ((a (blocks f text)) (b (blocks f out)))
					(cond
						((and (null? a) (null? b)) #t)
						((or (null? a) (null? b)) (error (str "unchanged: not as many blocks in " f)))
						((equal? (car a) (car b)) (loop (cdr a) (cdr b)))
						(else (error (str "unchanged: " f ": " (car a) " becomes " (car b))))))))
		(cdr (command-line sys)))
	0)
