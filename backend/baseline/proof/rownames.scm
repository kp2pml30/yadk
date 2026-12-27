# The lifts of the cases of rank 1 whose rows name a value and read no memory
(define-library (backend baseline proof rownames)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof rowlifts) with-cases)
		(prefix (only (backend baseline proof rowlifts) F) backend/baseline/proof/rowlifts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rownames"))
		(import-unit F backend/baseline/proof/rowlifts:F)
		(define F (with-cases F '("AnyObject" "AnyWord" "Const" "Empty" "Addr" "One" "Two" "Three")))
	))
