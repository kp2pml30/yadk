# The ways of the rows `add` and `sub`
(define-library (backend baseline proof sumwalks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof aluwalks) add-ways sum-ways)
		(prefix (only (backend baseline proof aluwalks) F) backend/baseline/proof/aluwalks:))
	(export F add-row-ways sub-row-ways)
	(begin
		(define F (unit "backend/baseline/proof/sumwalks"))
		(import-unit F backend/baseline/proof/aluwalks:F)
		(define add-row-ways (sum-ways "sink-add" 0))
		(define sub-row-ways (sum-ways "sink-sub" 5))
		(define F (add-ways (add-ways F add-row-ways) sub-row-ways))
))
