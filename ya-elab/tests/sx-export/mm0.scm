# ya-elab -I work ya-elab/tests/sx-export/mm0.scm [--write]: each unit's .mm0 against the one the
# export prints, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX export test prog) sx-export-test))

(define units
	(list
		(list "work/SX/export/test/own.mm0" sx-export-test)
		(list "work/SX/export/test/reuse.mm0" sx-export-test)))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-export mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
