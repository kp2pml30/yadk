# The export of the reader with the pushing behind it: lisp-text
(define-library (frontend lisp push export text)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp push text) lisp-text)
		(prefix (only (frontend lisp push export read) F) frontend/lisp/push/export/read:)
		(prefix (only (frontend lisp push export push) F) frontend/lisp/push/export/push:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/export/text"))
		(import-unit F frontend/lisp/push/export/read:F)
		(import-unit F frontend/lisp/push/export/push:F)
		(generate F (sx-export lisp-text "" '()))))
