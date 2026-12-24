# The end of the block `return`, on Linux
(define-library (frontend lisp lower proof endings)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp lower proof returns) F) frontend/lisp/lower/proof/returns:)
		(prefix (only (frontend lisp lower proof ended) F) frontend/lisp/lower/proof/ended:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/endings"))
		(import-unit F frontend/lisp/lower/proof/returns:F)
		(import-unit F frontend/lisp/lower/proof/ended:F)
		(theorem F pub lz_linuxEnds ((Q O W U I P Y C L class))
			#"lz_hasRuntime P /\ lz_codesOf C -> lz_endTurns U I (lz_callStep lz_linuxCalls (ll_step Q O W)) P Y C L"
			(foldr (λ (n p) `(!! iald ,n ,p)) '(exp (!! iald g lz_endsAt)) '(h m z k x v)))))
