# List sums against bk_sum: induction on a list for every Nat, then 1 sum (c_p4c_size_sum) over list_take
(define-library (SX bridge nat lsum)
	(import (owl toplevel)
		(core file)
		(SX bridge nat tac)
		(only (SX bridge nat arith) up ind1 pr-I pr-E)
		(prefix (only (SX bridge nat lcase) F) SX/bridge/nat/lcase:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/lsum"))
		(import-unit F SX/bridge/nat/lcase:F)
		(theorem F sxa_qcL ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(def F local sxa_qL ((P class) (dummy q y set)) class #"{q | A. y (sx_isNat y -> ws_pr q y e. P)}")
		(define abE-q '(!! sx_abE q v (!! sxa_qcL q y)))
		(define beta-q '(bi1i (!! mBeta q (Lsyl (!! sxa_qcL q y) (bi2i mSetEq)))))
		(define (to-u ih) `(!! iald u (exp @ sylc sxa_allAt ,(up ih) anr)))
		# induction on a list for every Nat
		(theorem F pub sxa_listAll ((T P L Y class) (bound x l y u set)
				(hN #"sx_isNat y -> ws_pr sx_Nil y e. P")
				(hC #"x ec. T -> sx_isList T l -> A. u (sx_isNat u -> ws_pr l u e. P) -> sx_isNat y -> ws_pr (sx_Cons x l) y e. P"))
			#"sx_isList T L -> sx_isNat Y -> ws_pr L Y e. P"
			`(exp @ sylc sxa_allAt
				(Lsyl ,abE-q (Lsyl
					(! sx_isListInd T (sxa_qL P) L x l
						(ax_mp (!! ax_gen y hN) (ax_mp sx_Nil_set (!! sx_abI q v (!! sxa_qcL q y))))
						(exp @ exp @ sylc (!! sx_abI q v (!! sxa_qcL q y)) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
							(!! iald y (exp ,(mp* 'hC (an 'l 'l 'l) (an 'l 'l 'r) (to-u `(Lsyl ,beta-q ,(an 'l 'r))) 'anr)))))
					anl))
				anr))
		(define (cZ) '(wi (wceq (sx_head (cv w)) (sym_Z)) (wceq (cv w) (sx_Z))))
		(define (head-ne lemma) `(La1i (ax_mp (ax_mp tru (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i (sxn_necom ,lemma)))) absurd)))
		(theorem F pub sxa_headZ ((B class)) #"sx_isNat B -> sx_head B = sym_Z -> B = sx_Z"
			`(ax_mp tru ,(ind1 '(wtru) (cZ) 'B '(La1i (a1i mEqId)) (head-ne 'sym_Z_ne_B0) (head-ne 'sym_Z_ne_B1))))
		(theorem F pub sxa_nzHead ((B class)) #"sx_isNat B -> ~ B = sx_Z -> ~ sx_head B = sym_Z" '(con3d sxa_headZ))
		(theorem F pub sxa_incPred ((K class)) #"sx_isNat K -> ~ K = sx_Z -> nat_inc (nat_pred K) = K"
			`(exp @ Lmpd ,(tr '(Lsyl sxa_incV (Lsyl nat_predTy anl)) '(sylc sxa_predV anl anr))
				(sylc natvInj (Lsyl nat_incTy (Lsyl nat_predTy anl)) anl)))
		(theorem F pub sxa_predInc ((K class)) #"sx_isNat K -> nat_pred (nat_inc K) = K"
			`(Lmpd (Lmpd ,(tr '(sylc sxa_predV (Lsyl nat_incTy Lid) (Lsyl nat_incNz Lid)) '(Lsyl sxa_incV Lid))
					(sylc bkL_sInj (Lsyl natvNat (Lsyl nat_predTy (Lsyl nat_incTy Lid))) (Lsyl natvNat Lid)))
				(sylc natvInj (Lsyl nat_predTy (Lsyl nat_incTy Lid)) Lid)))
		(theorem F pub sxa_lsized ((T L class) (bound x set) (hT #"x ec. T -> sx_sized x")) #"sx_isList T L -> sx_sized L"
			'(ax_mp (!! ax_gen x hT) (!! rec_sizedList i y z w v x a b)))
		(define mz-set '(La1i (ax_mp pZeroNat ws_natSet)))
		(theorem F pub sxa_consSized ((H L class)) #"ws_isSet H -> ws_isSet L -> sx_sized H -> sx_sized L -> sx_sized (sx_Cons H L)"
			(lets ((sH (an 'l 'l 'l)) (sL (an 'l 'l 'r))
					(s2 `(Lsyl anl (Lmpd (La1i sx_lsizedZ) (Lmpd anr (sylc sx_lsizedCons ,sL ,mz-set)))))
					(s1 `(Lsyl anl (Lmpd ,s2 (Lmpd ,(an 'l 'r) (sylc sx_lsizedCons ,sH (sylc ws_prSet ,sL ,mz-set)))))))
				`(exp @ exp @ exp @ Lsyl anl @ Lmpd ,s1
					(sylc sx_sizedNode (La1i (ax_mp sym_Cons_nat ws_natSet)) (sylc ws_prSet ,sH (sylc ws_prSet ,sL ,mz-set))))))
		# a list fact for every Nat, by sxa_listAll over a relation PSI of (ws_fst (cv p)) (ws_snd (cv p)); NIL and CONS
		# prove PSI at sx_Nil y in sx_isNat y, at (sx_Cons x l) y in ((x ec. T /\ sx_isList T l) /\ IH) /\ sx_isNat y
		(define (lst-all psi T nil cns)
			`(exp @ Lsyl ,(pr-E psi 'Lid) @ sylc
				(! sxa_listAll ,T (cab p ,psi) _ _ x l y u
					,(pr-I psi '(La1i sx_Nil_set) '(Lsyl sx_indSet Lid) nil)
					(exp @ exp @ exp ,(pr-I psi '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) '(Lsyl sx_indSet anr) cns))) anl anr))
		(define ws-x '(La1i ws_setSet))
		(define (cons-sized T) (mp* 'sxa_consSized ws-x ws-x `(Lsyl hT ,(an 'l 'l 'l)) `(Lsyl (!! sxa_lsized x hT) ,(an 'l 'l 'r))))
		(define (with-sets lemma T) `(Lmpd ,(cons-sized T) (La1i (ax_mp ws_setSet (ax_mp ws_setSet ,lemma)))))
		(define (ih psi k) (pr-E psi `(sylc sxa_allAt ,(an (quote l) (quote r)) ,k)))
		(define (tz-psi) '(wceq (list_take (ws_fst (cv p)) (sx_Z)) (sx_Nil)))
		(theorem F pub sxa_takeZL ((T L class) (bound x l y u set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isList T L -> list_take L sx_Z = sx_Nil"
			`(Lmpd (La1i sx_isNat_Z) ,(lst-all (tz-psi) 'T '(La1i (ax_mp sx_Z_set (ax_mp sxa_nilSized sxa_takeN))) (with-sets 'sxa_takeZ 'T))))
		(define (tt-psi) '(sx_isList T (list_take (ws_fst (cv p)) (ws_snd (cv p)))))
		(define (by-eq eq q) `(mpbird (Lsyl sx_indCong ,eq) ,q))
		(theorem F pub sxa_takeTy ((T L K class) (bound x l y u set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isList T L -> sx_isNat K -> sx_isList T (list_take L K)"
			(lst-all (tt-psi) 'T
				(by-eq '(Lsyl (ax_mp sxa_nilSized sxa_takeN) (Lsyl sx_indSet Lid)) '(La1i sx_isList_Nil))
				`(casesd
					(exp ,(by-eq `(mEqTrd (sylc list_takeEq (La1i mEqId) anr) ,(up (with-sets 'sxa_takeZ 'T))) '(La1i sx_isList_Nil)))
					(exp ,(by-eq `(Lmpd (sylc sxa_nzHead (Lsyl anr anl) anr) (Lmpd (Lsyl anr anl) ,(up (with-sets 'sxa_takeS 'T))))
						`(sylc sx_isList_Cons (Lsyl sx_elOf ,(an 'l 'l 'l 'l)) ,(up (ih (tt-psi) '(Lsyl nat_predTy anr)))))))))))
