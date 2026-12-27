# The row `divide-signed` for `divs`, by idivrows.scm
(define-library (backend baseline proof divsrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof idivrows) add-idiv)
		(prefix (only (backend baseline proof idivrows) F) backend/baseline/proof/idivrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/divsrow"))
		(import-unit F backend/baseline/proof/idivrows:F)
		(define F (add-idiv F "Divs" "divs"))
))
