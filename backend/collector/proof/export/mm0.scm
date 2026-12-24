# ya-elab -I . -I elab backend/collector/proof/export/mm0.scm [--write]: the .mm0 of the export unit against the one the export
# prints, or written
(import (owl toplevel) (ya sys)
	(bootstrap sx export mm0)
	(only (backend collector lower) sx-collector-lower))

(define file "backend/collector/proof/export/lower.mm0")

(define (main sys)
	(let* ((write? (member "--write" (cdr (command-line sys)))) (fs (sys-fs sys))
			(text (sx-export-mm0 sys file (list (list sx-collector-lower "" '())))))
		(cond
			((not text) 1)
			(write? (write-file-string fs file text) 0)
			((equal? text (read-file-string fs file)) 0)
			(else (write-stderr sys (string-append file ": differs from the export\n")) 1))))
