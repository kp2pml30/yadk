# 1 object in the memory of the arena, and what a store does to it
(define-library (backend object proof body)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof names) F) backend/object/proof/names:)
		(prefix (only (backend object proof regions) F) backend/object/proof/regions:)
		(prefix (only (backend object proof mem) F) backend/object/proof/mem:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/body"))
		(import-unit F backend/object/proof/names:F)
		(import-unit F backend/object/proof/regions:F)
		(import-unit F backend/object/proof/mem:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_any ((L A X Y class)) wff #"obl_val L A (pr yo_any X) (pr (yb_bv u40) Y)")
		(def F obl_slots ((W L A V R S class) (dummy i x q y set)) wff
			#"A. i A. x A. q (paLT i R -> pr i x e. S -> obl_slotAt V i q -> E. y (obl_any L A x y /\ mem_raw_loadRel W q u8 y))")
		(def F obl_holds ((W V R B U class)) wff #"mem_raw_readable W U (pMul u8 R) /\ mem_raw_readable W V B")
		(def F obl_held ((W V R B class) (dummy u n set)) wff #"E. u E. n (obl_region V R B u n /\ obl_holds W V R B u)")
		(def F obl_body ((W L A V R B S D class)) wff #"obl_held W V R B /\ (obl_slots W L A V R S /\ bytes_slice W V B = D)")
		(def F obl_off ((V R B Q K class) (dummy u n set)) wff #"A. u A. n (obl_region V R B u n -> obl_clear u n Q K)")

		# A window in 1 that is clear of another
		(theorem F obl_withinAll_ ((A K class)) #"pNat A /\ pNat K -> (pNat A /\ pNat K) /\ (~ paLT A A /\ ~ paLT (pAdd A K) (pAdd A K))" (proof (by lia)))
		(theorem F obl_withinAll ((A K class)) #"pNat A /\ pNat K -> obl_within A K A K" 'obl_withinAll_)
		(theorem F obl_octetsAll_ ((V R B U N class)) #"obl_region V R B U N -> (pNat V /\ pNat B) /\ (~ paLT V U /\ ~ paLT (pAdd U N) (pAdd V B))"
			(proof (by lia :cert ((#false #false) (((0 1)) ((1 -1)))))))
		(theorem F obl_octetsAll ((V R B U N class)) #"obl_region V R B U N -> obl_within V B U N" 'obl_octetsAll_)
		(theorem F obl_regionNat ((V R B U N class)) #"obl_region V R B U N -> pNat U /\ pNat N" '(Lsyl anr (Lsyl anr anl)))
		(theorem F obl_offIn ((V R B U N Q K C M class))
			#"obl_region V R B U N /\ obl_within C M U N -> (pNat Q /\ pNat K) /\ obl_clear U N Q K -> obl_clear Q K C M"
			`(exp @ Lsyl obl_clearSym ,(mps 'obl_clearIn '(iand (Lsyl obl_regionNat anll) anrl) 'anlr '(Lsyl obl_withinAll anrl) 'anrr)))
		(theorem F obl_offAt ((V R B Q K class) (bound u n set)) #"obl_off V R B Q K -> obl_region V R B u n -> obl_clear u n Q K" '(Lsyl (!! eal n) (!! eal u)))

		(theorem F obl_slotsAt ((W L A V R S class) (bound i x q y set))
			#"obl_slots W L A V R S -> paLT i R -> pr i x e. S -> obl_slotAt V i q -> E. y (obl_any L A x y /\ mem_raw_loadRel W q u8 y)"
			'(Lsyl (!! eal q) (Lsyl (!! eal x) (!! eal i))))
		(define F (congr-lemmas F '((obl_region 5 #t) (obl_slotAt 3 #t) (obl_any 4 #t)
			(obl_slots 6 #t) (obl_holds 5 #t) (obl_held 4 #t) (obl_body 8 #t))))
		(theorem F obl_holdsKeep ((W V R B U Q K X W2 class))
			#"pNat Q -> mem_raw_storeRel W Q K X W2 -> obl_holds W V R B U -> obl_holds W2 V R B U"
			`(exp (exp (iand ,(mps 'abp_readKeep 'anll 'anlr 'anrl) ,(mps 'abp_readKeep 'anll 'anlr 'anrr)))))

		(theorem F pub obl_bodyKeep ((W L A V R B S D Q K X W2 class))
			#"obl_body W L A V R B S D -> (pNat Q /\ pNat K) /\ (obl_off V R B Q K /\ mem_raw_storeRel W Q K X W2) -> obl_body W2 L A V R B S D"
			(let* ((g 'anll) (h (λ (p) `(Lsyl ,p anlr))) (reg 'anrl)
					(nats (h 'anl)) (qn `(Lsyl anl ,nats)) (st (h 'anrr))
					# the window that WITHIN gives is clear of the store
					(off (λ (reg within h) (mps 'obl_offIn `(iand ,reg ,within) `(iand ,(h 'anl) ,(mps '(!! obl_offAt u n) (h 'anrl) reg))))))
				`(exp (Lmpd (Lsyl anl anl) (!! opsElim u (!! opsElim n (exp (iand
					,(put-names '() `((u1 ,V) (n1 ,V)) (λ (lf eq) (lf '(and (obl_region V R B u1 n1) (obl_holds W2 V R B u1))
						`(iand ,reg ,(mps 'obl_holdsKeep qn st 'anrr)))))
					(iand
						(!! iald i @ !! iald x @ !! iald q @ exp @ exp @ exp @ Lmpd
							,(mps '(!! obl_slotsAt i x q y) (pth (up 3) g 'anr 'anl) (at 3 1) (at 3 2) 'anr)
							(!! eximd y @ anim2d @ exp @ Lmpd anr
								,(let ((h2 (λ (p) `(Lsyl ,p (Lsyl anlr ,(up 4))))) (reg2 `(Lsyl anrl ,(up 4))))
									(mps 'abp_loadKeep `(Lsyl anl ,(h2 'anl)) `(Lsyl anr (Lsyl anl ,(at 4 3))) (off reg2 (mps 'obl_slotIn reg2 (at 4 3) (at 4 1)) h2) (h2 'anrr)))))
						(mEqTrd (Lsyl congr_bytes_slice (iand ,(pth st 'anr 'anr) (iand ,same ,same))) (mEqTrd
							,(mps 'abp_sliceKeep qn '(Lsyl anl (Lsyl anl (Lsyl obl_octetsAll anrl))) (off reg `(Lsyl obl_octetsAll ,reg) h)) ,(pth g 'anr 'anr))))))))))))

		# The slot p of S gets x1, whose word is y1
		(theorem F obl_slotAll_ ((V B I Q class)) #"obl_slotAt V I Q -> pNat B -> ~ paLT V (pAdd Q u8)" (proof (by lia :cert ((0 1)))))
		(theorem F obl_slotSame ((V I Q T class)) #"obl_slotAt V I Q -> obl_slotAt V I T -> Q = T" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F obl_slotIs ((V I J Q T class)) #"obl_slotAt V I Q /\ (J = I /\ obl_slotAt V J T) -> Q = T"
			`(sylc obl_slotSame anl (mpbid (Lsyl congr_obl_slotAt (iand ,same (iand anrl ,same))) anrr)))
		(theorem F obl_bodySlot1 ((W L A V R B S D Q W2 class) (p x1 y1 set))
			#"obl_body W L A V R B S D -> (obl_slotAt V p Q /\ paLT p R) /\ (obl_any L A x1 y1 /\ mem_raw_storeRel W Q u8 y1 W2) -> obl_body W2 L A V R B (yb_set S p x1) D"
			(let* ((g 'anll) (reg 'anrl) (at-p '(Lsyl anl (Lsyl anl anlr))) (qn (pth at-p 'anl 'anr)) (st '(Lsyl anr (Lsyl anr anlr))) (c (λ (p) `(Lsyl ,p ,(up 4)))))
				`(exp (Lmpd (Lsyl anl anl) (!! opsElim u (!! opsElim n (exp (iand
					,(put-names '() `((u1 ,V) (n1 ,V)) (λ (lf eq) (lf '(and (obl_region V R B u1 n1) (obl_holds W2 V R B u1))
						`(iand ,reg ,(mps 'obl_holdsKeep qn st 'anrr)))))
					(iand
						(!! iald i @ !! iald x @ !! iald q @ exp @ exp @ exp @ Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) ,(at 3 2)) @ eord
							(exp ,(put-names '() `((y ,V)) (λ (lf eq) (lf '(and (obl_any L A x y) (mem_raw_loadRel W2 q u8 y))
								`(iand (mpbird (Lsyl congr_obl_any (iand ,same (iand ,same (iand anrr ,same)))) ,(c '(Lsyl anl (Lsyl anr anlr))))
									(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand (Lsyl obl_slotIs (iand ,(c at-p) (iand anrl ,(at 4 3)))) (iand ,same ,same))))
										(sylc mem_raw_storeLoad ,(c qn) ,(c st))))))))
							(exp @ Lmpd ,(mps '(!! obl_slotsAt i x q y) (c (pth g 'anr 'anl)) (at 4 1) 'anrr (at 4 3))
								(!! eximd y @ anim2d @ exp @ Lmpd anr
									,(let ((d (λ (p) `(Lsyl ,p anl))))
										(mps 'abp_loadKeep (d (c qn)) (d `(Lsyl anr (Lsyl anl ,(at 4 3))))
											(mps 'obl_slotsClear (d (c at-p)) (d (at 4 3)) '(mtd (Lsyl anl (Lsyl anr anl)) (La1i Teqcom))) (d (c st)))))))
						(mEqTrd (Lsyl congr_bytes_slice (iand ,(pth st 'anr 'anr) (iand ,same ,same))) (mEqTrd
							,(mps 'abp_sliceKeep qn '(Lsyl anl (Lsyl anl (Lsyl obl_octetsAll anrl)))
								`(orld (sylc obl_slotAll_ ,at-p (Lsyl anr (Lsyl anl (Lsyl obl_octetsAll anrl)))))) ,(pth g 'anr 'anr))))))))))))
		(theorem F pub obl_bodySlot ((W L A V R B S D P Q X Y W2 class) (hP #"xSet P") (hX #"xSet X") (hY #"xSet Y"))
			#"obl_body W L A V R B S D -> (obl_slotAt V P Q /\ paLT P R) /\ (obl_any L A X Y /\ mem_raw_storeRel W Q u8 Y W2) -> obl_body W2 L A V R B (yb_set S P X) D"
			(of-names '((p hP) (x1 hX) (y1 hY))
				'(imp (obl_body W L A V R B S D) (imp (and (and (obl_slotAt V p Q) (paLT p R)) (and (obl_any L A x1 y1) (mem_raw_storeRel W Q (u8) y1 W2)))
					(obl_body W2 L A V R B (yb_set S p x1) D))) 'obl_bodySlot1))))
