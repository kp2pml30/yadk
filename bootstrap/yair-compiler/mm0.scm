# ya-elab -I . -I elab bootstrap/yair-compiler/mm0.scm [--write]: each export unit's .mm0 against the one the export prints,
# or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend yair text program) sx-yair-program)
	(only (frontend yair text check) sx-yair-check) (only (bootstrap yair-compiler main) sx-yair-compiler))

(define units
	(list (list "frontend/yair/text/export/program.mm0" (list sx-yair-program "" '()))
		(list "frontend/yair/text/export/check.mm0" (list sx-yair-check "" '()))
		(list "bootstrap/yair-compiler/export.mm0" (list sx-yair-compiler "" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "yair export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
