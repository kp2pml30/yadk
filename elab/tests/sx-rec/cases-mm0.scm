# ya-elab -I work -I . -I elab elab/tests/sx-rec/cases-mm0.scm [--write]: the case-equation units' .mm0 against
# the statements their generators make, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx rec print)
	(only (bootstrap sx-compiler rec cases-test) rec-cases-test))

(define units (list (list "bootstrap/sx-compiler/rec/cases-test.mm0" rec-cases-test)))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-rec cases mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (rec-unit-mm0 sys (car (car us)) (cadr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the generators\n")) (loop (cdr us) (+ bad 1)))))))))
