# The export of the runtime with the calls of WASIp1 as data: lisp-run-wasip1
(define-library (frontend lisp lower export run-wasip1)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend lisp lower run-wasip1) lisp-run-wasip1)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/export/run-wasip1"))
		(import-unit F backend/object/proof/export/syntax:F)
		(generate F (sx-export lisp-run-wasip1 "s_" '()))))
