# The lifts of both cases of `new`
(define-library (backend baseline proof rownews)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof rowlifts) with-cases)
		(prefix (only (backend baseline proof rowlifts) F) backend/baseline/proof/rowlifts:)
		(prefix (only (backend baseline proof newrow) F) backend/baseline/proof/newrow:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rownews"))
		(import-unit F backend/baseline/proof/rowlifts:F)
		(import-unit F backend/baseline/proof/newrow:F)
		(define F (with-cases F '("NewKnown" "New")))
	))
