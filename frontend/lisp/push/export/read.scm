# The export of the reader of datums: lisp-read
(define-library (frontend lisp push export read)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp push read) lisp-read)
		(prefix (only (frontend lisp push export datum) F) frontend/lisp/push/export/datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/export/read"))
		(import-unit F frontend/lisp/push/export/datum:F)
		(generate F (sx-export lisp-read "" '()))))
