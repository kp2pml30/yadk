# ya-elab -I . -I elab frontend/sx/baseline/export/mm0.scm [--write]: each export unit's .mm0 against the one the export
# prints, or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend sx baseline io) sx-baseline-io)
	(only (frontend sx baseline stack-io) sx-baseline-stack-io) (only (frontend sx baseline stack) sx-stack))

(define units
	(let ((io (list (cons sx-baseline-io "k_"))))
		(list (list "frontend/sx/baseline/export/io.mm0" (list sx-baseline-io "k_" '()))
			(list "frontend/sx/baseline/export/stack-io.mm0" (list sx-baseline-stack-io "" io))
			(list "frontend/sx/baseline/export/stack.mm0" (list sx-stack "" io)))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-baseline export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
