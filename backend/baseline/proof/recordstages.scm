# The ways through the check of the stage for the ops from 83 on, which only rank 2 has
(define-library (backend baseline proof recordstages)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof recordchecks) rank-ways)
		(prefix (only (backend baseline proof recordranks) F) backend/baseline/proof/recordranks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/recordstages"))
		(import-unit F backend/baseline/proof/recordranks:F)
		(define F (fold (λ (F w) (apply way (cons F w))) F (drop rank-ways 5)))
))
