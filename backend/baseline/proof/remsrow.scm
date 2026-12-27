# The row `divide-signed` for `rems`, by idivrows.scm
(define-library (backend baseline proof remsrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof idivrows) add-idiv)
		(prefix (only (backend baseline proof idivrows) F) backend/baseline/proof/idivrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/remsrow"))
		(import-unit F backend/baseline/proof/idivrows:F)
		(define F (add-idiv F "Rems" "rems"))
))
