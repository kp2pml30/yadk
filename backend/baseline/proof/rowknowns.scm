# The lift of `new` for a type that is known
(define-library (backend baseline proof rowknowns)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof rowlifts) with-cases)
		(prefix (only (backend baseline proof rowlifts) F) backend/baseline/proof/rowlifts:)
		(prefix (only (backend baseline proof newrow) F) backend/baseline/proof/newrow:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rowknowns"))
		(import-unit F backend/baseline/proof/rowlifts:F)
		(import-unit F backend/baseline/proof/newrow:F)
		(define F (with-cases F '("NewKnown")))
	))
