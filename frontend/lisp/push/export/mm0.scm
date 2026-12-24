# ya-elab -I . -I elab frontend/lisp/push/export/mm0.scm [--write]: each export unit's .mm0 against the one the export prints,
# or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend lisp push datum) lisp-datum) (only (frontend lisp push read) lisp-read)
	(only (frontend lisp push push) lisp-push) (only (frontend lisp push text) lisp-text))

(define units
	(list (list "frontend/lisp/push/export/datum.mm0" (list lisp-datum "" '())) (list "frontend/lisp/push/export/read.mm0" (list lisp-read "" '()))
		(list "frontend/lisp/push/export/push.mm0" (list lisp-push "" '())) (list "frontend/lisp/push/export/text.mm0" (list lisp-text "" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "lisp-push export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
