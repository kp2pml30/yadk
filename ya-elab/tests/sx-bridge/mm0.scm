# ya-elab -I work -I ya-elab ya-elab/tests/sx-bridge/mm0.scm [--write]: the bridge's export units' .mm0 against
# the export, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX bridge nat prog) sx-cc-base-nat))

(define units (list (list "work/SX/bridge/nat/base.mm0" (list sx-cc-base-nat))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-bridge mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
