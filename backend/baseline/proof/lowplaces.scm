# An item of rank 0 may be at each place that rank 2 allows: it's no record, and no part of one
(define-library (backend baseline proof lowplaces)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(prefix (only (frontend lisp lower proof names) F) frontend/lisp/lower/proof/names:)
		(prefix (only (backend baseline proof several) F) backend/baseline/proof/several:)
		(prefix (only (backend baseline proof lisps) F) backend/baseline/proof/lisps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lowplaces"))
		(import-unit F frontend/lisp/lower/proof/names:F)
		(import-unit F backend/baseline/proof/several:F)
		(import-unit F backend/baseline/proof/lisps:F)
		(define V 'xSetS)
		(theorem F bpl_lowOps ((I class)) #"pNat I /\ paLT I blc_up -> paLT I blc_op_program /\ paLT I blc_op_fill" (proof (by lia :cert (((0 1)) ((0 1))))))
		(define ops `(Lsyl bpl_lowOps (iand (Lsyl lzUnderNat (iand (La1i ,(bkM-nat (offset "blc_up"))) (Lsyl lzUnderNext anr))) anr)))
		(theorem F bpl_recordC ((F G class)) "F = G -> (blr_isRecord F <-> blr_isRecord G)" (proof (by congr)))
		(theorem F bpl_partC ((F G class)) "F = G -> (blr_isPart F <-> blr_isPart G)" (proof (by congr)))
		(theorem F bpl_lowNoRecord ((F class) (bound i r set)) "blt_isLow F -> ~ blr_isRecord F"
			(named `(Lsyl (!! eex i (!! eex r (mpbird (noteqd (Lsyl bpl_recordC anl)) (Lsyl (blr_noRecord ,V ,V) ,(fst ops))))) (!! blr_lowOut i r))))
		(theorem F bpl_lowNoPart ((F class) (bound i r set)) "blt_isLow F -> ~ blr_isPart F"
			(named `(Lsyl (!! eex i (!! eex r (mpbird (noteqd (Lsyl bpl_partC anl)) (Lsyl (blr_noPart ,V ,V) ,(snd ops))))) (!! blr_lowOut i r))))
		(define (never not-it) `(exp (sylc absurd (Lsyl ,not-it (Lsyl anl anl)) anr)))
		(theorem F pub blr_pushesLowLisp ((A class)) "blr_pushesLow A (blr_lispPlaces A)"
			(named `(!! ax_gen f (iand blr_lowBare (!! iald p (exp
				(mpbird (La1i (ax_mp (iani ,V ,V) blr_lispPlacesIs)) (iand (iand (orld anl) ,(never '(!! bpl_lowNoRecord i r))) ,(never '(!! bpl_lowNoPart i r))))))))))
	))
