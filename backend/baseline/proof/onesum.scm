# Where each item has 1 cost, a list of them has 1 sum
(define-library (backend baseline proof onesum)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (frontend sx text terms) el-ex leaf)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(prefix (only (backend baseline proof bodyruns) F) backend/baseline/proof/bodyruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/onesum"))
		(import-unit F backend/baseline/proof/bodyruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		(define (once-text f v w) (str "(pr " f " " v #" e. C /\ pr " f " " w " e. C) -> " v " = " w))
		(def F bli_once ((C class) (dummy f v w set)) wff (str "A. f A. v A. w (" (once-text "f" "v" "w") ")"))
		(define F (at-terms F "bli_onceAt" '(C) '() "bli_once C" '(f v w) '() once-text))
		# what the induction says of a member
		(define (alone-text r n m) (str "(P = pr " r " " n #" /\ blt_sum C " r " " m ") -> " m " = " n))
		(def F local bli_sole ((C P class) (dummy r n m set)) wff (str "A. r A. n A. m (" (alone-text "r" "n" "m") ")"))
		(def F local bli_alone ((C P class)) wff "bli_once C -> bli_sole C P")
		(theorem F bli_aloneSet ((C P class) (bound r n m set)) (str "(bli_once C -> A. r A. n A. m (" (alone-text "r" "n" "m") ")) -> bli_alone C P") (named 'Lid))
		(theorem F bli_aloneOnce ((C P class)) #"bli_alone C P /\ bli_once C -> bli_sole C P" (named '(Lmpd anr (Lsyl Lid anl))))
		(define F (at-terms F "bli_soleAt" '(C P) '() "bli_sole C P" '(r n m) '() alone-text))
		(theorem F bli_aloneC ((C P Q class)) "P = Q -> (bli_alone C P <-> bli_alone C Q)" (proof (by congr)))
		(define alones "{p | bli_alone C p}")
		(theorem F bli_aloneMem ((C R class) (i set) (bound z p set)) (str "A. z (z es. i -> z ec. " alones #") /\ R e. i -> bli_alone C R")
			(named `(Lsyl (!! sx_abE p v bli_aloneC) (!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(on 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr)))))))))

		# --Nothing has the sum 0
		(theorem F bli_sumNil ((C M class) (bound f r v w y i z set) (hM "xSet M")) "blt_sum C mz M -> M = mz"
			(let ((back `(opsSym ,(on 'anl 'anl 'anr))))
				(named `(Lmpd (Lsyl (ax_mp bli_sumMono (!! sx_indInv y i z)) Lid) (!! opsElim y (impd (exp (!! opsElim i (exp (Lmpd (Lsyl (bi1i blt_sumAt) ,(on 'anr 'anr)) (eord
					(exp ,(snd `(xInjD ,(num 0) hM ,(num 0) ,(num 0) (mEqTrd ,back anr))))
					,(elim '(f r v w) `(exp (sylc absurd (La1i (xPairNe xSetS)) (opsSym ,(fst `(xInjD ,(num 0) hM (xSetP xSetS xSetS) blm_addSet (mEqTrd ,back ,(on 'anr 'anr)))))))))))))))))))

		# --The 2 rows
		(theorem F bli_sumListC ((C R T N class)) "R = T -> (blt_sum C R N <-> blt_sum C T N)" (proof (by congr)))
		(define claim #"(y = pr r n /\ blt_sum C r m)")
		(theorem F bli_aloneNone ((C class) (y r n m set) (bound f1 r1 v1 w1 y1 i1 z1 set)) (str "y = pr mz mz /\\ " claim " -> m = n")
			(let ((is `(xInjD xSetS xSetS ,(num 0) ,(num 0) (mEqTrd (opsSym ,(on 'anr 'anl)) anl))))
				(named `(mEqTrd (Lsyl (!! bli_sumNil f1 r1 v1 w1 y1 i1 z1 xSetS) (mpbid (Lsyl bli_sumListC ,(fst is)) ,(on 'anr 'anr))) (opsSym ,(snd is))))))
		(define row #"((pr s w e. i /\ pr f v e. C) /\ (pNat v /\ pNat w))")
		(theorem F bli_aloneMore ((C class) (i y f s v w r n m set) (bound z p v1 w1 set))
			(str "((A. z (z es. i -> z ec. " alones #") /\ bli_once C) /\ (" row #" /\ y = pr (pr f s) (pAdd v w))) /\ " claim " -> m = n")
			(let* ((given (on 'anl 'anl)) (parts (on 'anl 'anr 'anl)) (is `(xInjD xSetS xSetS (xSetP xSetS xSetS) blm_addSet (mEqTrd (opsSym ,(on 'anr 'anl)) ,(on 'anl 'anr 'anr))))
					(in (λ (p) `(Lsyl ,p anl))) (sum (λ steps (apply on (append '(anr anl) steps))))
					(first `(Lmpd (iand ,(sum 'anl 'anr) ,(in (pth parts 'anl 'anr))) (Lsyl (bli_onceAt xSetS xSetS xSetS) ,(in (snd given)))))
					(others `(Lmpd (iand ,same ,(sum 'anl 'anl)) (Lsyl (bli_soleAt xSetS xSetS xSetS) (Lsyl bli_aloneOnce (iand (Lsyl (!! bli_aloneMem z p) (iand ,(in (fst given)) ,(in (pth parts 'anl 'anl)))) ,(in (snd given))))))))
				(named `(Lmpd (Lsyl (!! bli_sumOff v1 w1 xSetS xSetS xSetS) (mpbid (Lsyl bli_sumListC ,(fst is)) ,(on 'anr 'anr))) ,(elim '(v1 w1) `(exp
					(mEqTrd ,(on 'anr 'anr) (mEqTrd ,(congr 'congr_pAdd first others) (opsSym ,(in (snd is)))))))))))
		(theorem F bli_aloneRow ((C class) (i y set) (bound z p set)) (str "blt_sumRow C i y -> A. z (z es. i -> z ec. " alones ") -> y ec. " alones)
			(let ((by (λ (body) `(Lsyl (!! bli_aloneSet r n m) (exp ,(all-in '(r n m) `(exp ,body)))))))
				(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI p v2 bli_aloneC)) (Lmpd anl (eord
					(exp ,(by `(Lsyl (!! bli_aloneNone f1 r1 v1 w1 y1 i1 z1) (iand ,(on 'anl 'anl 'anr) anr))))
					,(elim '(f s v w) `(exp ,(by `(Lsyl (!! bli_aloneMore z p v1 w1) (iand (iand (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anl 'anr)) ,(on 'anl 'anl 'anr)) anr)))))))))))))
		(define F (add-closed F 'bli_sumOnce '((C R N M class) (dummies i y z p v set) (hR "xSet R") (hN "xSet N") (hM "xSet M")) #"bli_once C /\ (blt_sum C R N /\ blt_sum C R M) -> M = N"
			`(Lmpd (iand ,same ,(on 'anr 'anr)) (Lsyl (bli_soleAt hR hN hM) (Lsyl bli_aloneOnce (iand
				(Lsyl (!! sx_abE p v bli_aloneC) (Lsyl (!! sx_indInd2 i y z (Lcom12 (Lsyl (!! bli_aloneRow z p) (bi1i blt_sumAt)))) ,(on 'anr 'anl))) anl))))))

		# --Nor do they cost 2 things, where `W` has 1 cost for the blocks that haven't started
		(define F (add-closed F 'bli_costsOnce '((C W U R N M class) (dummies s f t g set) (hU "xSet U") (hR "xSet R"))
			#"(bli_once C /\ bli_once W) /\ (blt_costs C W U R N /\ blt_costs C W U R M) -> M = N"
			`(Lmpd (Lsyl (!! bli_costsOut s f) ,(on 'anr 'anl)) ,(elim '(s f) `(exp (Lmpd (Lsyl (!! bli_costsOut t g) ,(pth (up 1) 'anr 'anr)) ,(elim '(t g) `(exp
				(mEqTrd ,(pth (at 2 2) 'anr 'anr) (mEqTrd ,(congr 'congr_pAdd
						`(Lsyl (bli_sumOnce hR ,S ,S) (iand ,(pth (up 2) 'anl 'anl) (iand ,(pth (at 2 1) 'anl 'anl) ,(pth (at 2 2) 'anl 'anl))))
						`(Lmpd (iand ,(pth (at 2 2) 'anl 'anr) ,(pth (at 2 1) 'anl 'anr)) (Lsyl (bli_onceAt hU ,S ,S) ,(pth (up 2) 'anl 'anr))))
					(opsSym ,(pth (at 2 1) 'anr 'anr))))))))))))
))
