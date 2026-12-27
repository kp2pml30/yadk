# The row `lshr`, by shlrows.scm
(define-library (backend baseline proof lshrrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof shlrows) add-shl)
		(prefix (only (backend baseline proof shlrows) F) backend/baseline/proof/shlrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lshrrow"))
		(import-unit F backend/baseline/proof/shlrows:F)
		(define F (add-shl F "Lshr" "lshr"))
))
