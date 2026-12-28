# ya-prove backend/baseline/tests/disjunction.scm backend/baseline/proof/openstate.mm0
(define-library (backend baseline tests disjunction)
	(import (owl toplevel)
		(core file)
		(logic zf collect)
		(logic zf gather)
		(prefix (only (backend baseline proof openstate) F) backend/baseline/proof/openstate:))
	(export F)
	(begin
		(define F (unit "backend/baseline/tests/disjunction"))
		(import-unit F backend/baseline/proof/openstate:F)
		(tactic F gather gather)

		(theorem F blm_sameEitherPermission
			((S M N Q V class))
			#"blm_same S M N /\ ((blm_sub S Q /\ pNat Q) \/ (pNat Q /\ blm_sub S Q)) -> blm_same S M (blm_put N Q V)"
			`(Lsyl blm_samePut ,collect-or))

		# Both branches need the agreement established by the first store.
		(theorem F blm_sameTwoPermissions
			((S M N U W Q V class))
			#"(blm_same S M N /\ blm_sub S U) /\ ((blm_sub S Q /\ pNat Q) \/ (pNat U /\ blm_sub S Q)) -> blm_same S M (blm_put (blm_put N U W) Q V)"
			(proof
				(sameAfterFirst
					#"(blm_same S M N /\ blm_sub S U) /\ ((blm_sub S Q /\ pNat Q) \/ (pNat U /\ blm_sub S Q)) -> blm_same S M (blm_put N U W)"
					(Lsyl blm_samePut (by gather)))
				(Lsyl blm_samePut (by gather or))))))
