# The export of the runtime as data: lisp-run
(define-library (frontend lisp lower export run)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp lower run) lisp-run)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/export/run"))
		(import-unit F backend/object/proof/export/syntax:F)
		(generate F (sx-export lisp-run "s_" '()))))
