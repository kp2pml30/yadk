# ya-elab -I . -I elab backend/amd64-bootstrap/proof/export/mm0.scm [--write]: each export unit's .mm0 against the one
# the export prints, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx export mm0)
	(only (model yair bottom syntax) sx-yair-bottom)
	(only (backend amd64-bootstrap ins) sx-ab-ins)
	(only (backend amd64-bootstrap select) sx-ab-select)
	(only (backend amd64-bootstrap image) sx-ab-image)
	(only (backend amd64-bootstrap proof sites) sx-ab-sites))

(define units
	(list
		(list "backend/amd64-bootstrap/proof/export/syntax.mm0" (list sx-yair-bottom "" '()))
		(list "backend/amd64-bootstrap/proof/export/ins.mm0" (list sx-ab-ins "" '()))
		(list "backend/amd64-bootstrap/proof/export/select.mm0" (list sx-ab-select "" '()))
		(list "backend/amd64-bootstrap/proof/export/image.mm0" (list sx-ab-image "" '()))
		(list "backend/amd64-bootstrap/proof/export/sites.mm0" (list sx-ab-sites "" '()))))

(define (main sys)
	(let ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys)))
		(let loop ((us units) (bad 0))
			(if (null? us)
				(begin (write-stdout sys (string-append "amd64-bootstrap export mm0: " (number->string bad 10) " differ\n")) (if (= bad 0) 0 1))
				(let ((text (sx-export-mm0 sys (car (car us)) (cdr (car us)))))
					(cond
						((not text) (loop (cdr us) (+ bad 1)))
						(write? (write-file-string fs (car (car us)) text) (loop (cdr us) bad))
						((equal? text (read-file-string fs (car (car us)))) (loop (cdr us) bad))
						(else (write-stderr sys (string-append (car (car us)) ": differs from the export\n")) (loop (cdr us) (+ bad 1)))))))))
