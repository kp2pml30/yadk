# The ways of the rows `and` and `or`
(define-library (backend baseline proof bitwalks)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof aluwalks) add-ways bits-ways)
		(prefix (only (backend baseline proof aluwalks) F) backend/baseline/proof/aluwalks:))
	(export F and-row-ways or-row-ways)
	(begin
		(define F (unit "backend/baseline/proof/bitwalks"))
		(import-unit F backend/baseline/proof/aluwalks:F)
		(define and-row-ways (bits-ways "sink-and" 4))
		(define or-row-ways (bits-ways "sink-or" 1))
		(define F (add-ways (add-ways F and-row-ways) or-row-ways))
))
