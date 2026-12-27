# The lifts of the cases of rank 1 whose rows name nothing: what only does, writes or goes on
(define-library (backend baseline proof rowputs)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof rowlifts) with-cases)
		(prefix (only (backend baseline proof rowlifts) F) backend/baseline/proof/rowlifts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rowputs"))
		(import-unit F backend/baseline/proof/rowlifts:F)
		(define F (with-cases F '("Do" "Forget" "Store" "PutStart" "Put" "Jump" "JumpIndirect")))
	))
