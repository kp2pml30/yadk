# The ways of the row `trunc`
(define-library (backend baseline proof truncwalks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof aluwalks) add-ways trunc-ways)
		(prefix (only (backend baseline proof aluwalks) F) backend/baseline/proof/aluwalks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/truncwalks"))
		(import-unit F backend/baseline/proof/aluwalks:F)
		(define F (add-ways F trunc-ways))
))
