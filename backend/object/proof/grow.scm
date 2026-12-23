# More objects than there were
(define-library (backend object proof grow)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof zeros) F) backend/object/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/grow"))
		(import-unit F backend/object/proof/zeros:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_more ((A C class) (dummy o v set)) wff #"A. o A. v (pr o v e. A -> pr o v e. C)")
		(theorem F obl_moreAt ((A C class) (bound o v set)) #"obl_more A C -> pr o v e. A -> pr o v e. C" '(Lsyl (!! eal v) (!! eal o)))
		(theorem F pub obl_valMore ((L A C V W class)) #"obl_more A C -> obl_val L A V W -> obl_val L C V W"
			(named '(eord (eord (exp (orld (orld anr)))
				(exp (orld (orrd (imp (!! eximd o (!! eximd w (anim1d (exp (iand anrl (sylc obl_moreAt anl anrr))))))))))) (exp (orrd anr)))))
		(theorem F pub obl_namesMore ((L A C G N class)) #"obl_more A C -> obl_names L A G N -> obl_names L C G N"
			'(exp (!! iald x (!! iald v (exp (Lmpd (Lmpd anr (Lsyl (!! eal v) (Lsyl (!! eal x) anlr)))
				(!! eximd w (anim1d (Lsyl obl_valMore anll)))))))))
		(theorem F pub obl_bodyMore ((W L A C V R B S D class)) #"obl_more A C -> obl_body W L A V R B S D -> obl_body W L C V R B S D"
			`(exp (iand (Lsyl anl anr) (iand
				(!! iald i (!! iald x (!! iald q (exp (exp (exp (Lmpd
					,(mps '(!! obl_slotsAt i x q y) (pth (up 3) 'anr 'anr 'anl) (at 3 1) (at 3 2) 'anr)
					(!! eximd y (anim1d (Lsyl obl_valMore ,(pth (up 3) 'anl)))))))))))
				(Lsyl anr (Lsyl anr anr))))))
		(theorem F obl_someAt ((A class) (v i set) (bound u set)) #"pr v i e. A -> E. u pr v u e. A"
			(put-names '() `((u ,V)) (λ (lf eq) (lf '(wcel (pr v u) A) 'Lid))))
		(theorem F pub obl_moreSet((A class) (v w set) (bound u set)) #"~ E. u pr v u e. A -> obl_more A (yb_set A v w)"
			`(!! iald o (!! iald i (exp (mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand
				(mtd anl (exp (Lsyl (!! obl_someAt u) (sylc xElL (Lsyl xEq1 anr) anlr)))) anr)))))))))
