# ya-elab -I . -I elab frontend/sx/text/export/mm0.scm [--write]: each export unit's .mm0 against the one the export prints,
# or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend sx text datum) sx-datum) (only (frontend sx text read) sx-text-read)
	(only (frontend sx source syntax) sx-source) (only (frontend sx text program) sx-text-program))

(define units
	(list (list "frontend/sx/text/export/datum.mm0" (list sx-datum "" '())) (list "frontend/sx/text/export/read.mm0" (list sx-text-read "" '()))
		(list "frontend/sx/text/export/source.mm0" (list sx-source "" '()))
		(list "frontend/sx/text/export/program.mm0" (list sx-text-program "" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-text export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
