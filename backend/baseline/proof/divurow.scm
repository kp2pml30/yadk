# The row `divide` for `divu`, by divrows.scm
(define-library (backend baseline proof divurow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof divrows) add-divide)
		(prefix (only (backend baseline proof divrows) F) backend/baseline/proof/divrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/divurow"))
		(import-unit F backend/baseline/proof/divrows:F)
		(define F (add-divide F "Divu" "divu"))
))
