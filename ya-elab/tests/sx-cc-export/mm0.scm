# ya-elab -I work -I ya-elab ya-elab/tests/sx-cc-export/mm0.scm [--write]: each export unit of the SX compiler
# (work/SX/cc/export) against the .mm0 the export prints, or written
(import (owl toplevel) (ya sys)
	(SX export mm0)
	(only (SX cc export slice) sx-cc-slice)
	(only (SX lisp nat) sx-nat)
	(only (SX cc base) sx-cc-base)
	(only (SX cc yair) sx-cc-yair))

# (PATH EXPORT ...), an EXPORT the arguments of sx-export
(define units
	(list
		(list "work/SX/cc/export/nat.mm0" (sx-cc-slice sx-nat))
		(list "work/SX/cc/export/base.mm0" (sx-cc-slice sx-cc-base))
		(list "work/SX/cc/export/yair.mm0" (sx-cc-slice sx-cc-yair "c_"))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "sx-cc-export mm0: " (number->string (length units) 10) " units, " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
