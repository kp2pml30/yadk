# ya-prove backend/baseline/tests/collect.scm backend/baseline/proof/openstate.mm0
(define-library (backend baseline tests collect)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(logic zf collect)
		(prefix (only (backend baseline proof openstate) F) backend/baseline/proof/openstate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/tests/collect"))
		(import-unit F backend/baseline/proof/openstate:F)

		# The final area fixes the stored memory, but not the agreement set S
		# or original memory M. Pin those once; the inner store inherits them.
		(define area-after-stores
			`(Lsyl (blm_sameArea hB hK)
				(iand (Lsyl (! blm_samePut S M)
					(iand (Lsyl blm_samePut ,collect) ,collect))
					,collect)))
		(theorem F blm_areaAfterStores ((S M N Q V R W B K class) (hB "xSet B") (hK "xSet K"))
			#"(blm_same S M N /\ blm_area M B K) /\ (blm_sub S Q /\ blm_sub S R) -> blm_area (blm_put (blm_put N Q V) R W) B K"
			area-after-stores)
		(theorem F blm_areaAfterStoresAll ((S M N Q V R W B K class) (bound x set) (hB "xSet B") (hK "xSet K"))
			#"A. x ((blm_sub S R /\ x e. S) /\ (blm_area M B K /\ (blm_sub S Q /\ blm_same S M N))) -> A. x blm_area (blm_put (blm_put N Q V) R W) B K"
			(with-dummies () `(!! alimi x ,area-after-stores)))))
