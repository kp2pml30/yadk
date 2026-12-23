# The places of the names after some go from their registers to their cells
(define-library (backend amd64-baseline proof evicts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof queue) F) backend/amd64-baseline/proof/queue:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/evicts"))
		(import-unit F backend/amd64-baseline/proof/queue:F)

		(define (slots m) `(sx_isList (sxt_Slot) ,m))
		(define goals
			`((abl_evictsNil (E) (,(slots '(sx_Nil)) (ws_isSet E)) (bl_evicts E (sx_Nil)))
				(abl_evictsCons (E X R) (,(slots '(sx_Cons X R)) (ws_isSet E)) (bl_evicts E (sx_Cons X R)))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r 'bl_evict 'bl_has 'nat_eq)) goals)))

		(define refl '(La1i mEqId))
		(define cell-t '(La1i sx_isPlace_pCell))
		(define (place-l p) `(sylc bl_placeEq ,p ,refl))

		(theorem F abl_regEtaCg ((X Y class))
			#"X = Y -> ((sx_head X = sym_pReg -> X = sx_pReg (sx_arg1 X) /\ sx_isNat (sx_arg1 X)) <-> (sx_head Y = sym_pReg -> Y = sx_pReg (sx_arg1 Y) /\ sx_isNat (sx_arg1 Y)))"
			'(:steps (by congr)))
		(theorem F pub abl_regEta ((P class)) #"sx_isPlace P /\ sx_head P = sym_pReg -> P = sx_pReg (sx_arg1 P) /\ sx_isNat (sx_arg1 P)"
			(let* ((in '(!! sx_abI w u abl_regEtaCg))
					(no (λ (c) `(Lsyl (ax_mp ,(sx-sym-ne c 'pReg) absurd) ,(tr '(opsSym (La1i sx_headNode)) 'Lid))))
					(other (λ (c set) `(sylc ,in (Lsyl ,set sx_indSet) (La1i ,(no c))))))
				`(Lmpd anr (Lsyl (!! sx_abE w u abl_regEtaCg) (Lsyl (!! sx_isPlaceInd a (ax_mp ,(no 'pCell) (ax_mp sx_pCell_set ,in))
					(sylc ,in (Lsyl sx_pReg_set sx_indSet) (a1d (iand (Lsyl sx_pReg_eq (La1i (ax_mp sx_arg1Node Teqcom))) (mpbird (La1i (ax_mp sx_arg1Node sx_indCong)) Lid))))
					,(other 'pConst 'sx_pConst_set) ,(other 'pLab 'sx_pLab_set)) anl)))))
		(theorem F pub abl_holdsIs ((E D X class)) #"(sx_isPlaces E /\ sx_isNat D) /\ sx_isNat X -> (bl_holds E D X = sx_True <-> bl_place E X = sx_pReg D)"
			(let* ((p `(sylc bl_placeTy ,(pth (up 2) 'anl 'anl) ,(pth (up 2) 'anr))) (d (pth (up 2) 'anl 'anr)) (eta `(Lsyl abl_regEta (iand ,p anr)))
					(arg (tr '(Lsyl sxx_arg1Eq anr) '(La1i sx_arg1Node))) (d1 '(Lsyl (Lsyl anr anl) anl)))
				`(ibid
					(exp (casesd
						(exp ,(tr (fst eta) `(Lsyl sx_pReg_eq (mpbid (sylc sxa_eqV ,(snd eta) ,d) ,(tr '(opsSym (Lsyl ws_ifT anr)) '(Lsyl anr anl))))))
						(exp (sylc absurd (La1i obq_neFT) ,(tr '(opsSym (Lsyl ws_ifF anr)) '(Lsyl anr anl))))))
					(exp ,(tr `(Lsyl ws_ifT ,(tr '(Lsyl sx_headEq anr) '(La1i sx_headNode)))
						`(mpbird (sylc sxa_eqV (mpbird (Lsyl sx_indCong ,arg) ,d1) ,d1) ,arg))))))
		(theorem F pub abl_evictAt ((E D X Y class))
			#"((sx_isPlaces E /\ sx_isNat D) /\ sx_isNat X) /\ sx_isNat Y -> bl_place (bl_evict E D X) Y = ws_if (bl_place E Y = sx_pReg D /\ Y = X) sx_pCell (bl_place E Y)"
			(let* ((g (λ (k . path) (apply pth (cons (up k) path)))) (holds (λ (k) `(Lsyl abl_holdsIs ,(g k 'anl)))) (at-x '(sylc bl_placeEq (La1i mEqId) anr))
					(kept (λ (no) `(opsSym (Lsyl ws_ifF ,no)))))
				`(casesd
					(exp (casesd
						(exp ,(tr (place-l '(Lsyl (Lsyl ws_ifT anr) anl)) '(sylc bl_placeEq (La1i mEqId) anr)
							(mp* 'abl_atName (g 2 'anl 'anl 'anl) (g 2 'anl 'anr) cell-t)
							`(opsSym (Lsyl ws_ifT (iand ,(tr at-x `(mpbid ,(holds 2) (Lsyl anr anl))) anr)))))
						(exp ,(tr (place-l '(Lsyl (Lsyl ws_ifT anr) anl))
							(mp* 'abl_atNameNe (g 2 'anl 'anl 'anl) (g 2 'anl 'anr) (g 2 'anr) cell-t 'anr)
							(kept '(Lsyl (con3 anr) anr))))))
					(exp ,(tr (place-l '(Lsyl ws_ifF anr))
						(kept `(mtd anr (exp (mpbird ,(holds 2) ,(tr '(sylc bl_placeEq (La1i mEqId) (opsSym (Lsyl anr anr))) '(Lsyl anl anr)))))))))))

		(def F abl_spilled ((Q P Y class)) wff #"(sx_head P = sym_pReg /\ bl_has bl_lost (sx_arg1 P) = sx_True) /\ abl_slotAt Q (sx_arg1 P) Y")
		(theorem F abl_spilledCg ((Q P N Y class)) #"P = N -> (abl_spilled Q P Y <-> abl_spilled Q N Y)" '(:steps (by congr)))
		(theorem F abl_spilledMore ((H R P Y class))
			#"((sx_isPlace P /\ sx_isNat Y) /\ (H e. sxt_Slot /\ sx_isList sxt_Slot R)) /\ (sx_head P = sym_pReg /\ bl_has bl_lost (sx_arg1 P) = sx_True -> ~ H = sx_slot (sx_arg1 P) Y) -> (abl_spilled R P Y <-> abl_spilled (sx_Cons H R) P Y)"
			(let ((cell `(iand ,(pth 'anl 'anl 'anr) (iand (Lsyl sxx_fstSet (Lsyl sxx_sndSet (Lsyl sx_indSet ,(pth 'anl 'anl 'anl 'anl)))) (Lsyl sx_indSet ,(pth 'anl 'anl 'anl 'anr))))))
				`(ibid (exp (iand (Lsyl anl anr) (Lmpd (orrd (Lsyl anr anr)) (Lsyl abl_slotTo ,cell))))
					(exp (iand (Lsyl anl anr) (Lmpd (Lmpd (Lsyl anr anr) (Lsyl abl_slotOf ,cell))
						(eord (Lsyl absurd (Lmpd (Lsyl anl anr) (Lsyl anr anl))) idd)))))))

		# what the induction proves of a list of slots, at all places
		(def F local abl_evicted ((Q Y class) (dummy e set)) wff
			#"A. e (sx_isPlaces e -> bl_place (bl_evicts e Q) Y = ws_if (abl_spilled Q (bl_place e Y) Y) sx_pCell (bl_place e Y))")
		(theorem F abl_evictedIs ((Q Y class) (bound e set))
			#"abl_evicted Q Y <-> A. e (sx_isPlaces e -> bl_place (bl_evicts e Q) Y = ws_if (abl_spilled Q (bl_place e Y) Y) sx_pCell (bl_place e Y))" 'biid)
		(theorem F abl_evictedCg ((Q R Y class)) #"Q = R -> (abl_evicted Q Y <-> abl_evicted R Y)" '(:steps (by congr)))
		(theorem F abl_evictedOf ((E D Q Y class))
			#"E = D -> ((sx_isPlaces E -> bl_place (bl_evicts E Q) Y = ws_if (abl_spilled Q (bl_place E Y) Y) sx_pCell (bl_place E Y)) <-> (sx_isPlaces D -> bl_place (bl_evicts D Q) Y = ws_if (abl_spilled Q (bl_place D Y) Y) sx_pCell (bl_place D Y)))"
			'(:steps (by congr)))
		(theorem F abl_evictedAt ((E Q Y class))
			#"abl_evicted Q Y /\ sx_isPlaces E -> bl_place (bl_evicts E Q) Y = ws_if (abl_spilled Q (bl_place E Y) Y) sx_pCell (bl_place E Y)"
			'(Lmpd anr (!! opsUse a (Lsyl sx_indSet anr) (mpbid (Lsyl abl_evictedOf anr) (Lsyl (!! eal a) (Lsyl (bi1i (!! abl_evictedIs a)) (Lsyl anl anl)))))))
		(theorem F abl_evictsStep ((E H R Y class))
			#"((sx_isPlaces E /\ sx_isNat Y) /\ (H e. sxt_Slot /\ sx_isList sxt_Slot R)) /\ abl_evicted R Y -> bl_place (bl_evicts E (sx_Cons H R)) Y = ws_if (abl_spilled (sx_Cons H R) (bl_place E Y) Y) sx_pCell (bl_place E Y)"
			(let* ((g (λ (k . path) (apply pth (cons (up k) path))))
					(e (λ (k) (g k 'anl 'anl 'anl))) (y (λ (k) (g k 'anl 'anl 'anr))) (cell (λ (k) (g k 'anl 'anr))) (reg (λ (k) `(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE ,(fst (cell k)))))))
					(open (λ (k branch) (place-l (tr (mp* 'abl_evictsCons `(sylc sx_isList_Cons ,(fst (cell k)) ,(snd (cell k))) `(Lsyl sx_indSet ,(e k))) `(sylc bl_evictsEq ,branch ,refl)))))
					(evicted (λ (k) (mp* 'bl_evictTy (e k) (fst (reg k)) (snd (reg k)))))
					(more (λ (k no) `(Lsyl abl_spilledMore (iand (iand (iand (sylc bl_placeTy ,(e k) ,(y k)) ,(y k)) ,(cell k)) ,no))))
					(same `(Lsyl abl_evictAt (iand (iand (iand ,(e 2) ,(fst (reg 2))) ,(snd (reg 2))) ,(y 2))))
					(arg (tr '(Lsyl sxx_arg1Eq (Lsyl anl anr)) '(La1i sx_arg1Node)))
					# H is the slot of the register of the place and of Y
					(slot-reg '(Lsyl abl_slotReg anr)) (slot-name (tr '(Lsyl sxx_arg2Eq anr) '(La1i sx_arg2Node))))
				`(casesd
					(exp (casesd
						(exp ,(tr (open 2 '(Lsyl (Lsyl ws_ifT anr) anl)) `(Lsyl abl_evictedAt (iand ,(g 2 'anr) ,(evicted 2)))
							`(sxn_syl3 ws_ifEq (La1i biid) ,refl ,(tr same '(Lsyl ws_ifT anr))) '(La1i abl_pifId)
							`(opsSym (Lsyl ws_ifT (iand
								(iand ,(tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)) ,(tr `(sylc bl_hasEq ,refl ,arg) '(Lsyl anr anl)))
								(Lmpd (orld ,(tr `(Lsyl abl_slotEta ,(fst (cell 2))) `(sylc sx_slot_eq (opsSym ,arg) (opsSym (Lsyl anr anr)))))
									(Lsyl abl_slotTo (iand ,(cell 2) (iand (Lsyl sxx_fstSet (Lsyl sxx_sndSet (Lsyl sx_indSet (sylc bl_placeTy ,(e 2) ,(y 2))))) (Lsyl sx_indSet ,(y 2)))))))))))
						(exp ,(tr (open 2 '(Lsyl (Lsyl ws_ifT anr) anl)) `(Lsyl abl_evictedAt (iand ,(g 2 'anr) ,(evicted 2)))
							(let ((p (tr same '(Lsyl ws_ifF anr))))
								`(sxn_syl3 ws_ifEq (bitrd (Lsyl abl_spilledCg ,p)
									,(more 2 `(exp (mtd (Lsyl anr anl) (exp (iand
										,(tr `(Lsyl anl (Lsyl abl_regEta (iand (Lsyl (sylc bl_placeTy ,(e 2) ,(y 2)) ,(up 2)) ,(pth 'anl 'anr 'anl)))) `(Lsyl sx_pReg_eq (opsSym ,slot-reg)))
										(opsSym ,slot-name)))))))
									,refl ,p))))))
					(exp ,(tr (open 1 '(Lsyl ws_ifF anr)) `(Lsyl abl_evictedAt (iand ,(g 1 'anr) ,(e 1)))
						`(sxn_syl3 ws_ifEq ,(more 1 `(exp (mtd (Lsyl anr anl) (exp ,(tr `(sylc bl_hasEq ,refl ,slot-reg) (pth 'anl 'anr 'anr)))))) ,refl ,refl))))))
		(theorem F pub abl_evictsAt ((E Q Y class))
			#"sx_isNat Y -> sx_isList sxt_Slot Q -> sx_isPlaces E -> bl_place (bl_evicts E Q) Y = ws_if (abl_spilled Q (bl_place E Y) Y) sx_pCell (bl_place E Y)"
			(let ((all (λ (p) `(Lsyl (bi2i (!! abl_evictedIs e)) (!! ialda e ,p)))))
				`(syl6 (exp abl_evictedAt) ,(by-list 'abl_evictedCg
					(all (tr (place-l '(sylc abl_evictsNil (La1i sx_isList_Nil) (Lsyl sx_indSet anr)))
						`(opsSym (Lsyl ws_ifF (mtd (Lsyl abl_slotNil (iand (Lsyl sxx_fstSet (Lsyl sxx_sndSet (Lsyl sx_indSet (sylc bl_placeTy anr anl)))) (Lsyl sx_indSet anl))) (La1i anr))))))
					(all `(Lsyl abl_evictsStep (iand (iand (iand anr ,(pth 'anl 'anl 'anl 'anl)) (iand (Lsyl sx_elOf ,(at 4 1)) ,(at 4 2))) ,(let ((p (ih 'abl_evictedCg 3))) `(Lsyl ,p anl)))))))))
))
