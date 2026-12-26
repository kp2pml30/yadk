# What an item takes of the room for the items to come, and that the rest is enough for the others
(define-library (backend baseline proof payoffs)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(only (backend baseline proof common) offset)
		(prefix (only (backend baseline proof branched) F) backend/baseline/proof/branched:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/payoffs"))
		(import-unit F backend/baseline/proof/branched:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))

		# --What `blt_sum` says of a list with a first item
		(theorem F bli_member ((R T class) (j set) (bound z t set)) #"A. z (z es. j -> sx_ind R z) /\ T e. j -> sx_ind R T"
			`(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr) (mpbid (Lsyl sx_indCong ,(on 'anr 'anl)) (sylc (!! sx_allAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))
		(theorem F bli_sumMono ((C class)) "sx_mono (blt_sumRule C)"
			(named `(!! ax_gen i (!! ax_gen j (!! iald y (exp (Lsyl (bi2i blt_sumAt) (Lmpd (Lsyl (bi1i blt_sumAt) anr) (Lsyl
				(orimd (La1i Lid) (!! eximd f (!! eximd r (!! eximd v (!! eximd w (anim1d (anim1d (anim1d (!! blt_inMore z)))))))))
				anl)))))))))
		(theorem F bli_sumC ((C F G R S class) (v w set)) #"R = S /\ F = G -> (blt_sum C R w /\ pr F v e. C <-> blt_sum C S w /\ pr G v e. C)" (proof (by congr)))
		(theorem F pub bli_sumOff ((C F R N class) (bound v w set) (hF "xSet F") (hR "xSet R") (hN "xSet N"))
			#"blt_sum C (pr F R) N -> E. v E. w (((blt_sum C R w /\ pr F v e. C) /\ (pNat v /\ pNat w)) /\ N = pAdd v w)"
			(let* ((is `(opsSym ,(on 'anl 'anl 'anr))) (now `(mEqTrd ,is anr)) (then `(mEqTrd (opsSym ,(on 'anl 'anl 'anr)) ,(on 'anr 'anr)))
					(whole `(xInjD (xSetP hF hR) hN (xSetP xSetS xSetS) blm_addSet ,then)) (parts `(xInjD hF hR xSetS xSetS ,(fst whole))))
				(named `(Lmpd (Lsyl (ax_mp bli_sumMono (!! sx_indInv y i z)) Lid) (!! opsElim y (impd (exp (!! opsElim i (exp
					(Lmpd (Lsyl (bi1i blt_sumAt) ,(on 'anr 'anr)) (eord
						(exp (sylc absurd (La1i (xPairNe hF)) ,(fst `(xInjD (xSetP hF hR) hN ,(num 0) ,(num 0) ,now))))
						(!! opsElim f (!! opsElim r (!! eximd v (!! eximd w (exp (iand
							(iand (mpbird (Lsyl bli_sumC (iand ,(snd parts) ,(fst parts)))
									(iand (Lsyl (!! bli_member z t) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl 'anl 'anl))) ,(on 'anr 'anl 'anl 'anr)))
								,(on 'anr 'anl 'anr))
							,(snd whole))))))))))))))))))

		# --What the first item may take
		(def F bli_most ((C F J class) (dummy z set)) wff "A. z (pr F z e. C -> ~ paLT z J)")
		(theorem F bli_mostAt ((C F J class) (bound z set)) #"bli_most C F J /\ pr F z e. C -> ~ paLT z J" (named '(Lmpd anr (Lsyl (!! eal z) anl))))
		(define paid #"~ paLT Q (pAdd (pAdd V W) K)")
		(theorem F bli_payLe ((V W K Q J class)) (str #"((pNat V /\ pNat W) /\ (pNat K /\ (pNat Q /\ pNat J))) /\ (" paid #" /\ ~ paLT V J) -> paLT J (ms Q)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bli_payRest ((V W K Q J X class)) (str #"(((pNat V /\ pNat W) /\ (pNat K /\ (pNat Q /\ pNat J))) /\ pNat X) /\ (pAdd J X = Q /\ (" paid #" /\ ~ paLT V J)) -> ~ paLT X (pAdd W K)")
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F bli_payLess ((V W K Q class)) (str #"((pNat V /\ pNat W) /\ (pNat K /\ pNat Q)) /\ " paid " -> ~ paLT Q (pAdd W K)") (proof (by lia :cert ((0 1)))))
		(theorem F bli_leftIs ((A B J class)) #"(pNat A /\ pNat B) /\ (pNat J /\ pAdd (ms A) J = ms B) -> pAdd A J = B" (proof (by lia :cert ((0 1)))))
		(theorem F bli_left ((A B class) (bound i j set)) #"paLT A (ms B) /\ (pNat A /\ pNat B) -> E. i (pNat i /\ pAdd A i = B)"
			`(Lmpd anl (!! opsElim j (exp ,(put-names '() `((i ,V)) (λ (lf eq) (lf '(and (pNat i) (= (pAdd A i) B))
				'(iand (Lsyl indNatCv anrl) (Lsyl bli_leftIs (iand (Lsyl anr anl) (iand (Lsyl indNatCv anrl) anrr)))))))))))
		# in the context of what is given, of the sum n and of its parts v and w: PROOF has it that v and w with K are at most Q
		(define (split proof)
			`(Lmpd ,(on 'anl 'anl) (!! opsElim n (exp (Lmpd (Lsyl (!! bli_sumOff v w hF hR xSetS) ,(on 'anr 'anl 'anr)) ,(elim '(v w) `(exp ,proof)))))))
		(define nats (on 'anr 'anl 'anr))
		(define enough `(mpbid (noteqd ,(congr 'congr_paLT '(La1i mEqId) '(Lsyl Taddeq1 anrr))) ,(on 'anl 'anr 'anr)))
		(theorem F bli_paysLess ((C K F R Q class) (bound n v w set) (hF "xSet F") (hR "xSet R")) #"blr_pays C K (pr F R) Q /\ (pNat K /\ pNat Q) -> blr_pays C K R Q"
			(named `(Lmpd anl (!! opsElim n (exp (Lmpd (Lsyl (!! bli_sumOff v w hF hR xSetS) ,(on 'anr 'anl 'anr)) ,(elim '(v w) `(exp ,(ex '(w)
				`(iand (iand (Lsyl anr ,nats) ,(on 'anr 'anl 'anl 'anl)) (Lsyl bli_payLess (iand (iand ,nats ,(on 'anl 'anl 'anr)) ,enough))))))))))))
		(theorem F bli_paysOff ((C K F R Q J class) (bound x n v w z i j set) (hF "xSet F") (hR "xSet R"))
			#"(blr_pays C K (pr F R) Q /\ (pNat K /\ pNat Q)) /\ (pNat J /\ bli_most C F J) -> E. x ((pNat x /\ pAdd J x = Q) /\ blr_pays C K R x)"
			(let* ((all-nats `(iand ,nats (iand ,(on 'anl 'anl 'anl 'anr 'anl) (iand ,(on 'anl 'anl 'anl 'anr 'anr) ,(on 'anl 'anl 'anr 'anl)))))
					(both `(iand ,enough (Lsyl (!! bli_mostAt v) (iand ,(on 'anl 'anl 'anr 'anr) ,(on 'anr 'anl 'anl 'anr))))))
				(named (split `(Lmpd (Lsyl (!! bli_left x j) (iand (Lsyl bli_payLe (iand ,all-nats ,both)) (iand ,(on 'anl 'anl 'anr 'anl) ,(on 'anl 'anl 'anl 'anr 'anr))))
					(!! eximd x (exp (iand anr ,(ex '(w) `(iand (iand (Lsyl (Lsyl anr ,nats) anl) (Lsyl ,(on 'anr 'anl 'anl 'anl) anl))
						(Lsyl bli_payRest (iand (iand (Lsyl ,all-nats anl) ,(on 'anr 'anl)) (iand ,(on 'anr 'anr) (Lsyl ,both anl))))))))))))))

		# --All 3 kinds
		(define g (λ steps (apply on (append '(anl anl) steps))))
		(theorem F pub bli_roomsOff ((C Z Co Cc Cb F R Q Rg J H class) (bound q r set) (hF "xSet F") (hR "xSet R"))
			(str #"(blr_rooms C Z Co Cc Cb (pr F R) Q Rg /\ (pNat Q /\ pNat Rg)) /\ ((pNat J /\ bli_most Co F J) /\ (pNat H /\ bli_most Cc F H)) -> "
				#"E. q E. r (((pNat q /\ pAdd J q = Q) /\ (pNat r /\ pAdd H r = Rg)) /\ blr_rooms C Z Co Cc Cb R q r)")
			(named `(Lmpd (Lsyl (!! bli_paysOff q n v w z i j hF hR) (iand (iand ,(on 'anl 'anl 'anl 'anl) (iand ,(n (offset "blc_most-octets")) ,(on 'anl 'anr 'anl))) ,(on 'anr 'anl)))
				(!! eximd q (exp (Lmpd (Lsyl (!! bli_paysOff r n v w z i j hF hR) (iand (iand ,(on 'anl 'anl 'anl 'anl 'anr) (iand ,(n (offset "blc_most-changes")) ,(on 'anl 'anl 'anr 'anr))) ,(on 'anl 'anr 'anr)))
					(!! eximd r (exp (iand (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl)) (iand (iand ,(on 'anl 'anr 'anr) ,(on 'anr 'anr))
						(Lmpd ,(g 'anl 'anl 'anr) (!! eximd t (exp (iand anrl (Lsyl (!! bli_paysLess n v w hF hR) (iand anrr (iand ,(n (offset "blc_branch-slack")) ,(on 'anr 'anl 'anl))))))))))))))))))
))
