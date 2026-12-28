# ya-prove backend/baseline/tests/gather.scm backend/baseline/proof/openstate.mm0
(define-library (backend baseline tests gather)
	(import (owl toplevel)
		(core file)
		(logic zf gather)
		(prefix (only (backend baseline proof openstate) F) backend/baseline/proof/openstate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/tests/gather"))
		(import-unit F backend/baseline/proof/openstate:F)
		(tactic F gather gather)

		(theorem F blm_areaAfterStore
			((S M N Q V B K class) (hB "xSet B") (hK "xSet K") (oldArea "blm_area M B K"))
			#"blm_same S M N /\ blm_sub S Q -> blm_area (blm_put N Q V) B K"
			(proof
				(sameAfterStore #"blm_same S M N /\ blm_sub S Q -> blm_same S M (blm_put N Q V)" blm_samePut)
				(Lsyl (! blm_sameArea S M _ _ _ hB hK) (by gather))))))
