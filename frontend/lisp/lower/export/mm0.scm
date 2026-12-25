# ya-elab -I . -I elab frontend/lisp/lower/export/mm0.scm [--write]: each export unit's .mm0 against the one the export prints,
# or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend lisp lower lower) lisp-lower) (only (frontend lisp lower run) lisp-run)
	(only (frontend lisp lower run-wasip1) lisp-run-wasip1))

(define units
	(list (list "frontend/lisp/lower/export/lower.mm0" (list lisp-lower "s_" '())) (list "frontend/lisp/lower/export/run.mm0" (list lisp-run "s_" '()))
		(list "frontend/lisp/lower/export/run-wasip1.mm0" (list lisp-run-wasip1 "s_" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "lisp-lower export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
