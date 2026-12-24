# The export of the pushing: lisp-push
(define-library (frontend lisp push export push)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp push push) lisp-push)
		(prefix (only (frontend lisp push export datum) F) frontend/lisp/push/export/datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/export/push"))
		(import-unit F frontend/lisp/push/export/datum:F)
		(generate F (sx-export lisp-push "" '()))))
