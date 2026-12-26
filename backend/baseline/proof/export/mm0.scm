# ya-elab -I . -I elab backend/baseline/proof/export/mm0.scm [--write]: the .mm0 of format.scm against the one the export prints, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx export mm0)
	(only (backend baseline format) sx-bl-format))

(define path "backend/baseline/proof/export/format.mm0")

(define (main sys)
	(let ((fs (sys-fs sys)) (text (sx-export-mm0 sys path (list (list sx-bl-format "" '())))))
		(cond
			((not text) 1)
			((member "--write" (cdr (command-line sys))) (write-file-string fs path text) 0)
			((equal? text (read-file-string fs path)) 0)
			(else (write-stderr sys (string-append path ": differs from the export\n")) 1))))
