# The end of the block `return`, on a platform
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
		(theorem F pub lz_hostEndTurns ((Q O W U I P Y C L E0 class))
			#"(lz_hasRuntime P /\ lz_hasEnds E0) /\ lz_codesOf C -> lz_endTurns U I (lz_callStep E0 (ll_step Q O W)) P Y C L"
			(foldr (λ (n p) `(!! iald ,n ,p)) '(exp (!! iald g lz_endsAt)) '(h m z k x v)))))
