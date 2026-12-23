# Numbers and lists of them: the values of the source machine are those of the export, renamed
(define-library (frontend sx link octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(only (frontend sx source match) ind-by hyp-in)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:)
		(prefix (only (frontend sx source det) F) frontend/sx/source/det:)
		(prefix (only (frontend sx baseline proof nums) F) frontend/sx/baseline/proof/nums:)
		(prefix (only (frontend sx link value) F) frontend/sx/link/value:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/octets"))
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(import-unit F frontend/sx/source/det:F)
		(import-unit F frontend/sx/baseline/proof/nums:F)
		(import-unit F frontend/sx/link/value:F)
		(define (natset n) `(ax_mp ,n ws_natSet))

		(def F pub slk_io ((C class)) wff
			#"slk_names C /\ (((sxb_ap C sym_Z = mz /\ sxb_ap C sym_B0 = u1) /\ (sxb_ap C sym_B1 = u2 /\ sxb_ap C sym_Nil = Tb1 u1)) /\ (sxb_ap C sym_Cons = u4 /\ sxb_ap C sym_ok = Tb1 u2))")
		(define names '(ax_mp h anl))
		(define (number . path) `(ax_mp h ,(fold (λ (p s) (list 'Lsyl s p)) 'anr path)))

		(theorem F pub slk_okNat ((X class)) #"sx_isNat X -> slk_ok X" '(iand sx_indSet sx_natSized))
		(theorem F pub slk_okList ((X class)) #"sx_isList sxt_Nat X -> slk_ok X"
			'(iand sx_indSet (!! rec_sizedList i1 y1 z1 w1 v1 x1 a1 b1 (!! ax_gen x1 (Lsyl sx_natSized (Lsyl sx_isNat_elE (Lsyl sx_elOf Lid)))))))

		# -- The value of a node of 0, 1 or 2 fields, whose name has the number N
		(define cons-nil '(sylc (slk_valsCons h) Lid (La1i slk_oksNil)))
		(theorem F slkNode0 ((C S N class) (h #"slk_names C") (s #"ws_isSet S") (n #"sxb_ap C S = N")) #"slk_val C (sx_node S mz) = pr N mz"
			'(mEqTr (ax_mp slk_oksNil (slk_valNode h s)) (ax_mp slk_valsNil (ax_mp n xPairEq))))
		(theorem F slkNode1 ((C S N X class) (h #"slk_names C") (s #"ws_isSet S") (n #"sxb_ap C S = N"))
			#"slk_ok X -> slk_val C (sx_node S (ws_pr X mz)) = pr N (pr (slk_val C X) mz)"
			(tr '(Lsyl (slk_valNode h s) (sylc slk_oksCons Lid (La1i slk_oksNil)))
				`(sylc xPairEq (La1i n) ,(tr cons-nil `(sylc xPairEq ,refl (La1i slk_valsNil))))))
		(theorem F slkNode2 ((C S N X Y class) (h #"slk_names C") (s #"ws_isSet S") (n #"sxb_ap C S = N"))
			#"slk_ok X /\ slk_ok Y -> slk_val C (sx_node S (ws_pr X (ws_pr Y mz))) = pr N (pr (slk_val C X) (pr (slk_val C Y) mz))"
			(let ((y '(sylc slk_oksCons anr (La1i slk_oksNil))))
				(tr `(Lsyl (slk_valNode h s) (sylc slk_oksCons anl ,y))
					`(sylc xPairEq (La1i n) ,(tr `(sylc (slk_valsCons h) anl ,y)
						`(sylc xPairEq ,refl (Lsyl ,(tr cons-nil `(sylc xPairEq ,refl (La1i slk_valsNil))) anr)))))))
		(theorem F slkValZ ((C class) (h #"slk_io C")) #"slk_val C sx_Z = sxm_Z" `(slkNode0 ,names ,(natset 'sym_Z_nat) ,(number 'anl 'anl 'anl)))
		(theorem F slkValNil ((C class) (h #"slk_io C")) #"slk_val C sx_Nil = sxm_Nil"
			`(slkNode0 ,names ,(natset 'sym_Nil_nat) ,(number 'anl 'anr 'anr)))
		(theorem F slkValB0 ((C X class) (h #"slk_io C")) #"sx_isNat X -> slk_val C (sx_B0 X) = sxm_B0 (slk_val C X)"
			`(Lsyl (slkNode1 ,names ,(natset 'sym_B0_nat) ,(number 'anl 'anl 'anr)) slk_okNat))
		(theorem F slkValB1 ((C X class) (h #"slk_io C")) #"sx_isNat X -> slk_val C (sx_B1 X) = sxm_B1 (slk_val C X)"
			`(Lsyl (slkNode1 ,names ,(natset 'sym_B1_nat) ,(number 'anl 'anr 'anl)) slk_okNat))
		(theorem F slkValCons ((C X L class) (h #"slk_io C"))
			#"sx_isNat X /\ sx_isList sxt_Nat L -> slk_val C (sx_Cons X L) = sxm_Cons (slk_val C X) (slk_val C L)"
			`(Lsyl (slkNode2 ,names ,(natset 'sym_Cons_nat) ,(number 'anr 'anl)) (iand (Lsyl slk_okNat anl) (Lsyl slk_okList anr))))
		(theorem F pub slk_valOk ((C X class) (h #"slk_io C")) #"slk_ok X -> slk_val C (sx_ok X) = sxm_ok (slk_val C X)"
			`(slkNode1 ,names ,(natset 'sym_ok_nat) ,(number 'anr 'anr)))
		# the fields of a value of the machine
		(define (b-eq p) `(sylc xPairEq ,refl (sylc xPairEq ,p ,refl)))
		(define (cons-eq p q) `(sylc xPairEq ,refl (sylc xPairEq ,p (sylc xPairEq ,q ,refl))))

		# -- From the export to the machine
		(theorem F slkNatC ((C X Y class)) #"X = Y -> (sxm_nat (natv X) (slk_val C X) <-> sxm_nat (natv Y) (slk_val C Y))"
			'(Lsyl sx_indCong (sylc xPairEq natvEq slk_valEq)))
		(theorem F slkNatsC ((C X Y class)) #"X = Y -> (sxm_nats (sxd_bytes X) (slk_val C X) <-> sxm_nats (sxd_bytes Y) (slk_val C Y))"
			'(Lsyl sx_indCong (sylc xPairEq sxd_bytesEq slk_valEq)))
		# sets N and V for the parts of X, in its number and its value
		(define (nat-parts body) (gets 0 '((n (La1i sxd_natvSet)) (v (La1i slk_valSet))) body))
		(define nat-here '(mpbird (Lsyl sx_indCong (sylc xPairEq (Lsyl anr anl) anr)) (Lsyl anr (Lsyl anl anl))))
		(theorem F slkNatB1 ((C X class) (h #"slk_io C")) #"sx_isNat X /\ sxm_nat (natv X) (slk_val C X) -> sxm_nat (natv (sx_B1 X)) (slk_val C (sx_B1 X))"
			(let ((nat '(Lsyl anl (Lsyl anl anl))))
				(nat-parts
					`(mpbid (Lsyl sx_indCong (sylc xPairEq ,(to `(Lsyl Tb1eq ,(at 2 1)) `(Lsyl natv_B1 ,nat)) ,(to (b-eq (at 2 2)) `(Lsyl (slkValB1 h) ,nat))))
						(Lsyl skn_one (iand (mpbird (Lsyl bNatCong ,(at 2 1)) (Lsyl natvNat ,nat)) ,nat-here))))))
		(theorem F slkNatB0 ((C X class) (h #"slk_io C"))
			#"(sx_isNat X /\ ~ X = sx_Z) /\ sxm_nat (natv X) (slk_val C X) -> sxm_nat (natv (sx_B0 X)) (slk_val C (sx_B0 X))"
			(let ((nat '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (nz '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))
				(nat-parts
					`(mpbid (Lsyl sx_indCong (sylc xPairEq ,(to `(Lsyl Tb0eq ,(at 2 1)) `(sylc natv_B0 ,nat ,nz)) ,(to (b-eq (at 2 2)) `(Lsyl (slkValB0 h) ,nat))))
						(Lsyl skn_two (iand (iand (mpbird (Lsyl bNatCong ,(at 2 1)) (Lsyl natvNat ,nat))
									(mtd ,nz (exp (sxn_syl3 natvInj ,(down nat) (La1i sx_isNat_Z) ,(tr (sym (down (at 2 1))) (to 'anr '(La1i natv_Z)))))))
								,nat-here))))))
		(theorem F slkValZs ((C class) (h #"slk_io C")) #"pr (natv sx_Z) (slk_val C sx_Z) = pr mz sxm_Z" '(ax_mp (slkValZ h) (ax_mp natv_Z xPairEq)))
		(theorem F slkValNils ((C class) (h #"slk_io C")) #"pr (sxd_bytes sx_Nil) (slk_val C sx_Nil) = pr bytes_empty sxm_Nil"
			'(ax_mp (slkValNil h) (ax_mp sxd_bytesNil xPairEq)))
		(define (in-abs c set p) `(sylc (!! sx_abI u v ,c) ,set ,p))
		(define (abs-at c p) `(Lsyl (!! sx_abE u v ,c) (Lsyl sx_elOf ,p)))
		(theorem F pub slk_natVal ((C X class) (h #"slk_io C")) #"sx_isNat X -> sxm_nat (natv X) (slk_val C X)"
			(let ((ih (abs-at 'slkNatC (snd 'anl))))
				`(Lsyl (!! sx_abE u v slkNatC)
					(!! sx_isNatInd x (ax_mp (mpbir (ax_mp (slkValZs h) sx_indCong) skn_zero) (ax_mp sx_Z_set (!! sx_abI u v slkNatC)))
						(exp (exp ,(in-abs 'slkNatC '(Lsyl sx_B0_set (La1i ws_setSet)) `(Lsyl (slkNatB0 h) (iand (iand ,(fst 'anl) anr) ,ih)))))
						(exp ,(in-abs 'slkNatC '(Lsyl sx_B1_set (La1i ws_setSet)) `(Lsyl (slkNatB1 h) (iand anl ,(abs-at 'slkNatC 'anr)))))))))
		(theorem F slkListCons ((C X L class) (h #"slk_io C"))
			#"sx_isNat X /\ (sx_isList sxt_Nat L /\ sxm_nats (sxd_bytes L) (slk_val C L)) -> sxm_nats (sxd_bytes (sx_Cons X L)) (slk_val C (sx_Cons X L))"
			(lets ((all (up 4)) (nat (fst all)) (list (fst (snd all)))
					(at-list `(mpbird (Lsyl sx_indCong (sylc xPairEq ,(at 4 3) ,(at 4 4))) ,(snd (snd all)))))
				(gets 0 '((n (La1i sxd_natvSet)) (w (La1i slk_valSet)) (s (La1i sxd_spSet)) (v (La1i slk_valSet)))
					`(mpbid (Lsyl sx_indCong (sylc xPairEq
								,(to (tr `(Lsyl seq_consCongX ,(at 4 1)) `(Lsyl seq_consCong ,(at 4 3))) `(sylc sxd_bytesCons ,nat ,list))
								,(to (cons-eq (at 4 2) (at 4 4)) `(Lsyl (slkValCons h) (iand ,nat ,list)))))
						(Lsyl skn_cons (iand
							(iand ,refl (iand ,at-list (mpbird (Lsyl sx_indCong (sylc xPairEq ,(at 4 1) ,(at 4 2))) (Lsyl (slk_natVal h) ,nat))))
							(sylc sxrSetCons (La1i xSetS) (Lsyl srdListSeq ,at-list))))))))
		(theorem F pub slk_listVal ((C X class) (h #"slk_io C")) #"sx_isList sxt_Nat X -> sxm_nats (sxd_bytes X) (slk_val C X)"
			`(Lsyl (!! sx_abE u v slkNatsC)
				(!! sx_isListInd x l (ax_mp (mpbir (ax_mp (slkValNils h) sx_indCong) skn_nil) (ax_mp sx_Nil_set (!! sx_abI u v slkNatsC)))
					(exp (exp ,(in-abs 'slkNatsC '(sylc sx_Cons_set (La1i ws_setSet) (La1i ws_setSet))
						`(Lsyl (slkListCons h) (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(fst 'anl))) (iand ,(snd 'anl) ,(abs-at 'slkNatsC 'anr))))))))))

		# -- From the machine to the export: what the rules give is the number and the value of some X
		(def F local slkNumOf ((C Y class) (dummy x set)) wff #"E. x (sx_isNat x /\ Y = pr (natv x) (slk_val C x))")
		(def F local slkListOf ((C Y class) (dummy x set)) wff #"E. x (sx_isList sxt_Nat x /\ Y = pr (sxd_bytes x) (slk_val C x))")
		(theorem F slkNumOfC ((C X Y class)) #"X = Y -> (slkNumOf C X <-> slkNumOf C Y)" '(!! exeqd x1 (aneq2d Teqeq1)))
		(theorem F slkListOfC ((C X Y class)) #"X = Y -> (slkListOf C X <-> slkListOf C Y)" '(!! exeqd x1 (aneq2d Teqeq1)))
		(define (for-x eq)
			`(!! opsUse x (Lsyl sx_indSet anl) (Lsyl (!! iex x)
				(iand (mpbird (Lsyl sx_indCong anr) ,(fst 'anl)) ,(to (snd 'anl) `(sylc xPairEq (Lsyl ,eq anr) (Lsyl slk_valEq anr)))))))
		(theorem F slkNumIn ((C Y X class)) #"sx_isNat X /\ Y = pr (natv X) (slk_val C X) -> slkNumOf C Y" (for-x 'natvEq))
		(theorem F slkListIn ((C Y X class)) #"sx_isList sxt_Nat X /\ Y = pr (sxd_bytes X) (slk_val C X) -> slkListOf C Y" (for-x 'sxd_bytesEq))
		(define (parts set p) `(xInjD xSetS xSetS ,set slk_valSet ,p))
		(theorem F slkNumStep ((C class) (bound x z set) (i y set) (h #"slk_io C"))
			#"A. z (z es. i -> z ec. {x | slkNumOf C x}) /\ iterEdge i y sxm_natRule -> slkNumOf C y"
			(lets ((ps (parts 'sxd_natvSet (down (snd 'anr)))) (nat (down (fst 'anr)))
					(made (λ (type tb natv-eq val y=)
						`(Lsyl slkNumIn (iand ,type ,(tr y= `(sylc xPairEq ,(to `(Lsyl ,tb ,(fst ps)) natv-eq) ,(to (b-eq (snd ps)) `(Lsyl (,val h) ,nat)))))))))
				(open '(Lsyl (bi1i (!! srdNatAt n2 v2)) anr)
					(list '() `(Lsyl slkNumIn (iand (La1i sx_isNat_Z) ,(to 'anr '(La1i (slkValZs h))))))
					(list '(n2 v2)
						(open `(Lsyl ,(hyp-in 'slkNumOfC) (iand ,(fst 'anl) ,(fst 'anr)))
							(list '(x2)
								(cases* (down (snd 'anr))
									(made `(Lsyl sx_isNat_B1 ,nat) 'Tb1eq `(Lsyl natv_B1 ,nat) 'slkValB1 'anr)
									(let ((nz `(mtd ,(fst 'anr) (exp ,(tr (down (fst ps)) '(Lsyl (mEqTrd natvEq (La1i natv_Z)) anr))))))
										(made `(sylc sx_isNat_B0 ,nat ,nz) 'Tb0eq `(sylc natv_B0 ,nat ,nz) 'slkValB0 (snd 'anr))))))))))
		(theorem F slkNumAll ((C Y class) (h #"slk_io C")) #"sx_ind sxm_natRule Y -> slkNumOf C Y" (ind-by 'slkNumOfC '(!! slkNumStep x z h)))
		(theorem F pub slk_natOf ((C class) (n v set) (bound x set) (h #"slk_io C")) #"sxm_nat n v -> E. x (sx_isNat x /\ (n = natv x /\ v = slk_val C x))"
			`(Lsyl (!! eximi x (iand anl ,(parts 'sxd_natvSet 'anr))) (slkNumAll h)))
		(theorem F slkListStep ((C class) (bound x z set) (i y set) (h #"slk_io C"))
			#"A. z (z es. i -> z ec. {x | slkListOf C x}) /\ iterEdge i y sxm_natsRule -> slkListOf C y"
			(open '(Lsyl (bi1i (!! srdListAt n2 s2 v2 w2)) anr)
				(list '() `(Lsyl slkListIn (iand (La1i sx_isList_Nil) ,(to 'anr '(La1i (slkValNils h))))))
				(list '(s2 v2 n2 w2)
					(open `(Lsyl ,(hyp-in 'slkListOfC) (iand ,(fst 'anl) ,(fst (fst 'anr))))
						(list '(l2)
							(open `(Lsyl (!! slk_natOf x2 h) ,(down (snd (fst 'anr))))
								(list '(x2)
									(lets ((ps (parts 'sxd_spSet (down (snd 'anr)))) (list (down (fst 'anr))) (nat (fst 'anr)) (is (snd 'anr)))
										`(Lsyl slkListIn (iand (sylc sx_isList_Cons (Lsyl sx_isNat_el ,nat) ,list)
											,(tr (downs 2 (snd 'anr)) `(sylc xPairEq
													,(to (tr `(Lsyl seq_consCongX ,(fst is)) `(Lsyl seq_consCong ,(fst ps))) `(sylc sxd_bytesCons ,nat ,list))
													,(to (cons-eq (snd is) (snd ps)) `(Lsyl (slkValCons h) (iand ,nat ,list)))))))))))))))
		(theorem F slkListAll ((C Y class) (h #"slk_io C")) #"sx_ind sxm_natsRule Y -> slkListOf C Y" (ind-by 'slkListOfC '(!! slkListStep x z h)))
		(theorem F pub slk_listOf ((C class) (s v set) (bound x set) (h #"slk_io C"))
			#"sxm_nats s v -> E. x (sx_isList sxt_Nat x /\ (s = sxd_bytes x /\ v = slk_val C x))"
			`(Lsyl (!! eximi x (iand anl ,(parts 'sxd_spSet 'anr))) (slkListAll h)))))
