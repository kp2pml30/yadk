# ya-elab -I . -I elab elab/tests/sx-export/mm0.scm [--write]: each unit's .mm0 against the
# one the export prints, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx export mm0)
	(only (bootstrap sx export test prog) sx-export-test)
	(only (bootstrap sx export test prefixed) sx-export-prefixed)
	(only (bootstrap sx export test sized) sx-export-sized)
	(only (model yair refboot) sx-yair-refboot) (only (frontend sx core) sx-fs-core) (only (frontend sx refboot) sx-fs-refboot)
	(only (bootstrap arena refboot) sx-ar-refboot) (only (bootstrap sx-compiler src sx main) sx-top-main)
	(only (frontend sx baseline io) sx-baseline-io) (only (bootstrap sx-compiler src sx verified) sx-top-verified))

# (PATH EXPORT ...), an EXPORT the arguments of sx-export; a unit after those it imports, but for those that the mm0.scm of
# backend/amd64-bootstrap/proof/export, backend/object/proof/export, frontend/sx/text/export and frontend/sx/baseline/export write
(define units
	(list
		(list "bootstrap/sx/export/test/own.mm0" (list sx-export-test))
		(list "bootstrap/sx/export/test/reuse.mm0" (list sx-export-test))
		(list "bootstrap/sx/export/test/prefixed.mm0" (list sx-export-prefixed "c_"))
		(list "bootstrap/sx/export/test/sized.mm0" (list sx-export-sized))
		(list "bootstrap/sx-compiler/export/sx/refboot.mm0" (list sx-yair-refboot))
		(list "bootstrap/sx-compiler/export/sx/core.mm0" (list sx-fs-core))
		(list "bootstrap/sx-compiler/export/sx/front.mm0" (list sx-fs-refboot))
		(list "bootstrap/sx-compiler/export/sx/arena.mm0" (list sx-ar-refboot))
		(list "bootstrap/sx-compiler/export/sx/main.mm0" (list sx-top-main))
		(list "bootstrap/sx-compiler/export/sx/verified.mm0" (list sx-top-verified "" (list (cons sx-baseline-io "k_"))))))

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
