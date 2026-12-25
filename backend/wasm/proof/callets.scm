# The induction over a body at a let of an op that calls
(define-library (backend wasm proof callets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend wasm proof calling) F) backend/wasm/proof/calling:)
		(prefix (only (backend wasm proof grows) F) backend/wasm/proof/grows:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/callets"))
		(import-unit F backend/wasm/proof/calling:F)
		(import-unit F backend/wasm/proof/grows:F)
		(theorem F pub bwd_letCall ((M P F X O J class)) #"bwd_ofImage M P F /\ bwd_calls O -> bwd_bodyOk M P F J -> bwd_bodyOk M P F (sx_bLet X O J)"
			'(Lmpd anr (eord (exp (a1d (Lsyl bwd_letIo (iand (Lsyl anl anl) anr)))) (exp (Lsyl bwd_letGrow (iand (Lsyl anl anl) anr))))))
	))
