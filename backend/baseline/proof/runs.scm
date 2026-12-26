# For walk.scm: a word past a run of stores on its base
(define-library (backend baseline proof runs)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof spans) F) backend/baseline/proof/spans:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/runs"))
		(import-unit F backend/baseline/proof/spans:F)
		(define same '(La1i mEqId))

		# --A word on the base of a run of stores, behind them or before them
		(define (run-clear lemma) `(iand (Lsyl blm_withinNat (iand (iand anl (La1i hC)) anr)) (mpbird ,(congr 'congr_blm_clear 'anr same) (Lsyl ,lemma anl))))
		(theorem F blr_runOver ((B Q C W V class) (hC "pNat C") (hW "pNat W") (hL "~ paLT C W")) #"pNat B /\ Q = pAdd B C -> pNat Q /\ blm_clear Q (blm_span V (pAdd B W))"
			(run-clear '(blm_clearOver hC hW hL)))
		(theorem F blr_runUnder ((B Q C E V W class) (hC "pNat C") (hV "pNat V") (hE "pAdd C u8 = E") (hL "~ paLT V E")) #"pNat B /\ Q = pAdd B C -> pNat Q /\ blm_clear Q (blm_span (pAdd B V) W)"
			(run-clear '(blm_clearBelow hC hV hE hL)))
	))
