# ya-elab -I . -I elab frontend/lisp/lower/export/mm0.scm [--write]: the export unit's .mm0 against the one the export prints,
# or written
(import (owl toplevel) (ya sys) (bootstrap sx export mm0) (only (frontend lisp lower lower) lisp-lower))

(define file "frontend/lisp/lower/export/lower.mm0")

(define (main sys)
	(let ((fs (sys-fs sys)) (text (sx-export-mm0 sys file (list (list lisp-lower "s_" '())))))
		(cond
			((not text) 1)
			((member "--write" (cdr (command-line sys))) (write-file-string fs file text) 0)
			((equal? text (read-file-string fs file)) 0)
			(else (write-stderr sys (string-append file ": differs from the export\n")) 1))))
