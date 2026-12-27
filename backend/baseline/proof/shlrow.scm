# The row `shl`, by shlrows.scm
(define-library (backend baseline proof shlrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof shlrows) add-shl)
		(prefix (only (backend baseline proof shlrows) F) backend/baseline/proof/shlrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shlrow"))
		(import-unit F backend/baseline/proof/shlrows:F)
		(define F (add-shl F "Shl" "shl"))
))
