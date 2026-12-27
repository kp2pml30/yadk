# Items that have a sum of octets have only ops with rows, so each table that covers these has a sum for them
(define-library (backend baseline proof rowsums)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) el-ex ex)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof terms) add-public)
		(prefix (only (backend baseline proof singles) F) backend/baseline/proof/singles:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/rowsums"))
		(import-unit F backend/baseline/proof/singles:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define two `(xSetP ,S ,S))
		(define one (num 1))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))

		# --An item with a cost has a row
		(theorem F bcn_rowedIn ((f v set) (bound i a e x k h g p q z1 z2 set)) "pr f v e. bld_costs bld_octets -> pr f u1 e. bld_rowed"
			(named `(Lmpd (Lsyl (!! sx_abE z1 z2 (!! bld_costC i a e x k p)) Lid) ,(elim '(i a e x k p) `(exp (Lmpd (Lsyl (!! bld_octetsGot h g q ,S) ,(on 'anr 'anr 'anr)) ,(elim '(h g q) `(exp
				(Lsyl (ax_mp (xSetP ,S ,one) (!! sx_abI z1 z2 (!! bld_rowedC i a e x))) (Lsyl ,(ex '(i a e x) 'Lid) (iand
					(sylc xPairEq (Lsyl ,(fst `(xInjD ,S ,S (xSetP ,two ,two) blm_addSet Lid)) ,(on 'anl 'anr 'anl)) ,same)
					(Lsyl ,(ex '(k h g p q) 'Lid) anr)))))))))))))

		(def F local bcn_rows ((R class) (dummy m set)) wff #"E. m (blt_sum bld_rowed R m /\ pNat m)")
		(theorem F bcn_rowsC ((R W class)) "R = W -> (bcn_rows R <-> bcn_rows W)" (proof (by congr)))
		(theorem F bcn_rowsSumC ((R M N class)) #"M = N -> (blt_sum bld_rowed R M /\ pNat M <-> blt_sum bld_rowed R N /\ pNat N)" (proof (by congr)))
		(theorem F bcn_rowsIn ((R M class) (hM "xSet M")) #"blt_sum bld_rowed R M /\ pNat M -> bcn_rows R" (named `(!! xPut m1 hM (mpbird (Lsyl bcn_rowsSumC anr) anl))))
		(theorem F bcn_rowsMore ((f r v set)) #"pr f v e. bld_costs bld_octets /\ bcn_rows r -> bcn_rows (pr f r)"
			(let ((nat-one `(La1i ,(bkM-nat 1))))
				(named `(Lmpd anr (!! opsElim m1 (exp (Lsyl (bcn_rowsIn blm_addSet) (iand
					(Lsyl (bld_sumInAt ,S ,S ,one ,S) (iand (iand ,(on 'anr 'anl) (Lsyl bcn_rowedIn ,(on 'anl 'anl))) (iand ,nat-one ,(on 'anr 'anr))))
					(sylc pAddNat ,nat-one ,(on 'anr 'anr))))))))))

		# --By the sum over them all
		(define (due y) (str "E. r E. s (" y #" = pr r s /\ bcn_rows r)"))
		(def F local bcn_due ((Y class) (dummy r s set)) wff (due "Y"))
		(theorem F bcn_dueC ((X Y class)) "X = Y -> (bcn_due X <-> bcn_due Y)" (proof (by congr)))
		(theorem F bcn_dueRowC ((Y R N A D class)) #"R = A /\ N = D -> (Y = pr R N /\ bcn_rows R <-> Y = pr A D /\ bcn_rows A)" (proof (by congr)))
		(theorem F bcn_duePut ((Y R N class) (hR "xSet R") (hN "xSet N")) #"Y = pr R N /\ bcn_rows R -> bcn_due Y"
			(named `(!! xPut r1 hR (!! xPut s1 hN (mpbird (Lsyl bcn_dueRowC (iand ,(on 'anl 'anr) anr)) ,(up 2))))))
		(theorem F bcn_dueOut ((R N class) (hR "xSet R") (hN "xSet N")) "bcn_due (pr R N) -> bcn_rows R"
			(named (el-ex '(r1 s1) `(mpbird (Lsyl bcn_rowsC ,(fst `(xInjD hR hN ,S ,S anl))) anr))))
		(define all-due "{u | bcn_due u}")
		(theorem F bcn_dueStep ((i y set) (bound z u o f r v w set)) (str "A. z (z es. i -> z ec. " all-due #") /\ iterEdge i y (blt_sumRule (bld_costs bld_octets)) -> bcn_due y")
			(let* ((row (on 'anr 'anl)) (had `(Lsyl (bcn_dueOut ,S ,S) (Lsyl (!! sx_abE u o bcn_dueC) (Lsyl (!! blt_allHad z) (iand ,(on 'anl 'anl) ,(pth row 'anl 'anl)))))))
				(named `(Lmpd (Lsyl (bi1i blt_sumAt) anr) (eord
					(exp (Lsyl (bcn_duePut ,(num 0) ,(num 0)) (iand anr (La1i (ax_mp (iani blt_sumNone ,(bkM-nat 0)) (bcn_rowsIn ,(num 0)))))))
					,(elim '(f r v w) `(exp (Lsyl (bcn_duePut ,two blm_addSet) (iand ,(on 'anr 'anr) (Lsyl bcn_rowsMore (iand ,(pth row 'anl 'anr) ,had)))))))))))
		(theorem F bcn_rowsAll ((R N class) (bound u o i y z f r v w set) (hR "xSet R") (hN "xSet N")) "blt_sum (bld_costs bld_octets) R N -> bcn_rows R"
			(named `(Lsyl (bcn_dueOut hR hN) (Lsyl (!! sx_abE u o bcn_dueC)
				(!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta u (Lsyl bcn_dueC (bi2i mSetEq)))) (!! bcn_dueStep z u o f r v w))))))))
		(theorem F bcn_rowsOut ((R class) (bound m set)) #"bcn_rows R -> E. m (blt_sum bld_rowed R m /\ pNat m)" (named 'Lid))
		(define F (add-public F 'bcn_rowsOf '((R N class) (bound m set) (hR "xSet R") (hN "xSet N")) #"blt_sum (bld_costs bld_octets) R N -> E. m (blt_sum bld_rowed R m /\ pNat m)"
			(named `(Lsyl (!! bcn_rowsOut m) (!! bcn_rowsAll u o i y z f r v w hR hN)))))
))
