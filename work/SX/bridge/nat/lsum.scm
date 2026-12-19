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
		(theorem F pub sxa_takeZL ((T L class) (bound x set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isList T L -> list_take L sx_Z = sx_Nil"
			`(Lmpd (La1i sx_isNat_Z) ,(lst-all (tz-psi) 'T '(La1i (ax_mp sx_Z_set (ax_mp sxa_nilSized sxa_takeN))) (with-sets 'sxa_takeZ 'T))))
		(define (tt-psi) '(sx_isList T (list_take (ws_fst (cv p)) (ws_snd (cv p)))))
		(define (by-eq eq q) `(mpbird (Lsyl sx_indCong ,eq) ,q))
		(theorem F pub sxa_takeTy ((T L K class) (bound x set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isList T L -> sx_isNat K -> sx_isList T (list_take L K)"
			(lst-all (tt-psi) 'T
				(by-eq '(Lsyl (ax_mp sxa_nilSized sxa_takeN) (Lsyl sx_indSet Lid)) '(La1i sx_isList_Nil))
				`(casesd
					(exp ,(by-eq `(mEqTrd (sylc list_takeEq (La1i mEqId) anr) ,(up (with-sets 'sxa_takeZ 'T))) '(La1i sx_isList_Nil)))
					(exp ,(by-eq `(Lmpd (sylc sxa_nzHead (Lsyl anr anl) anr) (Lmpd (Lsyl anr anl) ,(up (with-sets 'sxa_takeS 'T))))
						`(sylc sx_isList_Cons (Lsyl sx_elOf ,(an 'l 'l 'l 'l)) ,(up (ih (tt-psi) '(Lsyl nat_predTy anr)))))))))
		# induction on a Nat by its predecessor
		(define (ii-psi) '(wi (wceq (natv (ws_snd (cv p))) (ws_fst (cv p))) (wcel (ws_snd (cv p)) P)))
		(def F local sxa_qN ((P X class) (dummy k set)) wff #"A. k (sx_isNat k -> ws_pr X k e. P)")
		(define (qN x) `(sxa_qN (cab p ,(ii-psi)) ,x))
		(theorem F pub sxa_incInd ((P Y class) (bound k set)
				(hZ #"sx_Z e. P") (hS #"sx_isNat k -> ~ k = sx_Z -> nat_pred k e. P -> k ec. P"))
			#"sx_isNat Y -> Y e. P"
			(lets ((qc '(!! sxa_qcL n k))
					(kz '(Lmpd (mEqTrd anr (Lsyl Teqcom (La1i natv_Z))) (sylc natvInj anl (La1i sx_isNat_Z))))
					(b `(!! ax_gen k ,(pr-I (ii-psi) mz-set '(Lsyl sx_indSet Lid) `(exp (mpbird (Lsyl sxx_elEq ,kz) (La1i hZ))))))
					(nk (an 'l 'r)) (e 'anr) (pm (an 'l 'l 'l))
					(nzk `(Lmpd (Lsyl pPeano1 ,pm) (con3d (exp ,(tr `(Lsyl Teqcom ,(up e)) '(Lsyl natvEq anr) '(La1i natv_Z))))))
					(npk `(Lsyl nat_predTy ,nk))
					(vpk `(Lmpd ,(tr `(sylc sxa_predV ,nk ,nzk) e) (sylc bkL_sInj (Lsyl natvNat ,npk) ,pm)))
					(ihp `(Lmpd ,vpk ,(pr-E (ii-psi) `(sylc (!! sxa_allAt j) ,(an 'l 'l 'r) ,npk))))
					(s `(exp @ !! iald k @ exp
						,(pr-I (ii-psi) `(Lsyl ws_natSet (Lsyl pSuccNat ,(an 'l 'l))) '(Lsyl sx_indSet anr)
							`(exp (Lsyl sx_elOf ,(mp* 'hS nk nzk ihp)))))))
				`(Lmpd (La1i mEqId) ,(pr-E (ii-psi) `(sylc (!! sxa_allAt k) (Lsyl (! interpInd n m (natv Y) ,(qN (quote (cv n))) ,(qN (quote (mz))) ,(qN (quote (natv Y))) ,(qN (quote (cv m))) ,(qN (quote (ms (cv m)))) ,qc ,qc ,qc ,qc ,b ,s) (Lsyl natvNat Lid)) Lid)))))
		(theorem F pub sxa_allNat ((K class) (bound k a set) (ph (wff k)) (ps wff) (h #"k = K -> (ph <-> ps)"))
			#"A. k (sx_isNat k -> ph) -> sx_isNat K -> ps"
			(lets ((kK '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anl anl))) (Lsyl anr anl)))
					(g `(exp @ exp @ exp @ mpbid (Lsyl h ,kK) @ Lmpd (mpbird (Lsyl sx_indCong ,kK) anr) ,(an 'l 'l 'r))))
				`(exp @ !! opsUse a (Lsyl sx_indSet anr) @ Lmpd ,(an 'l 'r) @ Lmpd anr @ Lsyl (! get k a _ _ ,g) ,(an (quote l) (quote l)))))
		(theorem F pub sxa_bkSumEq ((F G A B class)) #"F = G -> A = B -> bk_sum F A = bk_sum G B"
			'(exp @ mEqTrd (Lsyl bkLc_k_bk_sum_0 anl) (Lsyl bkS_ucong anr)))
		(define len-nil '(mEqTrd (La1i (ax_mp (ax_mp sxa_nilSized sxa_lenN) natvEq)) (La1i natv_Z)))
		(theorem F pub sxa_nilLt ((K class)) #"sx_isNat K -> ~ paLT (natv K) (natv (list_len sx_Nil))"
			`(mtbird (Lsyl ordLtCongR ,len-nil) (Lsyl ordZeroLeast (Lsyl natvNat Lid))))
		(theorem F pub sxa_ltCons ((A B class))
			#"sx_isNat A -> ~ A = sx_Z -> sx_isNat B -> paLT (natv A) (natv (nat_inc B)) -> paLT (natv (nat_pred A)) (natv B)"
			(lets ((nA (an 'l 'l 'l)) (nz (an 'l 'l 'r)) (nB (an 'l 'r)))
				`(exp @ exp @ exp @ mpbid (sylc ordSucc (Lsyl natvNat (Lsyl nat_predTy ,nA)) (Lsyl natvNat ,nB))
					(mpbid (bitrd (Lsyl word_ltCongL (Lsyl Teqcom (sylc sxa_predV ,nA ,nz))) (Lsyl ordLtCongR (Lsyl sxa_incV ,nB))) anr))))
		(define (ln-psi) '(sx_isNat (list_len (ws_fst (cv p)))))
		(theorem F pub sxa_lenTy ((T L class) (bound x set) (hT #"x ec. T -> sx_sized x")) #"sx_isList T L -> sx_isNat (list_len L)"
			`(Lmpd (La1i sx_isNat_Z) ,(lst-all (ln-psi) 'T
				(by-eq '(La1i (ax_mp sxa_nilSized sxa_lenN)) '(La1i sx_isNat_Z))
				(by-eq (with-sets 'sxa_lenC 'T) `(Lsyl nat_incTy ,(ih (ln-psi) '(La1i sx_isNat_Z)))))))
		# in the Cons case of lst-all, under (C /\ LT) /\ E: the base context's facts
		(define (up2 p) (up (up p)))
		(define xT2 (up2 (an 'l 'l 'l)))
		(define lL2 (up2 (an 'l 'l 'r)))
		(define ih2 (up2 (an 'l 'r)))
		(define ny2 (up2 'anr))
		(define (cz2 T) (up2 (cons-sized T)))
		(define (hz2) `(sylc sxa_nzHead ,ny2 anr))
		(define (lt-pred T)
			(mp* 'sxa_ltCons ny2 'anr `(Lsyl (!! sxa_lenTy x hT) ,lL2)
				`(mpbid (Lsyl ordLtCongR (Lsyl natvEq ,(mp* 'sxa_lenC ws-x ws-x (cz2 T)))) ,(an 'l 'r))))
		(define (nt-psi) '(wi (paLT (natv (ws_snd (cv p))) (natv (list_len (ws_fst (cv p))))) (wcel (list_nth_or (ws_fst (cv p)) (ws_snd (cv p)) (sx_Z)) T)))
		(define (nth-cons body-z body-s) `(exp @ casesd (exp ,body-z) (exp ,body-s)))
		(theorem F pub sxa_nthTy ((T L K class) (bound x set) (hT #"x ec. T -> sx_sized x"))
			#"sx_isList T L -> sx_isNat K -> paLT (natv K) (natv (list_len L)) -> list_nth_or L K sx_Z e. T"
			(lst-all (nt-psi) 'T '(Lsyl absurd (Lsyl sxa_nilLt Lid))
				(nth-cons
					`(mpbird (Lsyl sxx_elEq ,(tr '(Lmpd (La1i mEqId) (sylc list_nth_orEq (La1i mEqId) anr)) (mp* 'sxa_nthZ ws-x ws-x (cz2 'T) '(La1i sx_Z_set))))
						(Lsyl sx_elOf ,xT2))
					`(mpbird (Lsyl sxx_elEq ,(mp* 'sxa_nthS ws-x ws-x (cz2 'T) '(La1i sx_Z_set) ny2 (hz2)))
						(Lmpd ,(lt-pred 'T) ,(pr-E (nt-psi) `(sylc sxa_allAt ,ih2 (Lsyl nat_predTy ,ny2))))))))))
