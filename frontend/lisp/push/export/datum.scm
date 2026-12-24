# The export of the data of the pushing: lisp-datum
(define-library (frontend lisp push export datum)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp push datum) lisp-datum)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/export/datum"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export lisp-datum "" '()))))
