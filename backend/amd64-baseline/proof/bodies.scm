# What the step takes from the induction over a body
(define-library (backend amd64-baseline proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-baseline proof file) F) backend/amd64-baseline/proof/file:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/bodies"))
		(import-unit F backend/amd64-baseline/proof/file:F)
		(def F abl_bodiesOk ((V B L Ls class) (dummy j set)) wff #"A. j (sx_isBTerm j -> abl_bodyOk (x_len V) V B L Ls j)")))
