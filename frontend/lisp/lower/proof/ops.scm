# What a program reads of an object
(define-library (frontend lisp lower proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) meet at-of tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof sim) F) frontend/lisp/lower/proof/sim:))
	(export F at-all)
	(begin
		(define F (unit "frontend/lisp/lower/proof/ops"))
		(import-unit F frontend/lisp/lower/proof/sim:F)
		(define V 'xSetS)
		(define object '(7 r b s . d))
		# RULE of the facts IS of D
		(define (at-all d rule . is) `(Lsyl ,rule ,(foldr (λ (i r) (if r `(iand ,(at d i) ,r) (at d i))) #false is)))

		(theorem F lzOnceAt ((H class) (o v w set)) #"lz_storeOnce H /\ (pr o v e. H /\ pr o w e. H) -> v = w"
			(wits `((o1 ,V) (v1 ,V) (w1 ,V))
				(let ((in (λ (i side) `(mpbird ,(at-all 3 'lzPlaceEq 1 i) ,(side (snd (up 3)))))))
					`(mEqTrd (opsSym ,(at 3 2)) (mEqTrd (Lmpd (iand ,(in 2 fst) ,(in 3 snd)) (Lsyl (!! lzStoreAt o1 v1 w1) ,(fst (up 3)))) ,(at 3 3))))))
		(theorem F lzObjectOf ((H class) (o r b s d set)) #"lz_storeOnce H /\ yo_has H o yo_refKind r b s d -> skv_obj H o r b s d"
			`(iand (La1i (iani ,V (iani (iani ,V ,V) (iani ,V ,V)))) (iand (La1i (iani ,V ,(tset object)))
				(!! iald w (!! opsUse v (La1i ,(tset object))
					(ibid
						(exp ,(note `(mpbird (Lsyl skrElL (Lsyl xEq2 ,(at 2 1))) (Lsyl anr ,(up 2)))
							`(mEqTrd (Lsyl lzOnceAt (iand (Lsyl anl ,(up 3)) (iand ,(at 3 2) anr))) ,(at 3 1))))
						(exp (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl anr ,(up 2))))))))))
		(def F local lzFull ((T Q class) (dummy p x set)) wff #"A. p (paLT p Q -> E. x skv_is T p x)")
		(theorem F lzFullAt ((T Q class) (bound p x set)) #"lzFull T Q -> paLT p Q -> E. x skv_is T p x" '(!! eal p))
		(def F local lzKept ((O W class) (dummy q c t e set)) wff
			(flat #"E. q E. c E. t E. e ((pNat O /\ W = yo_object yo_refKind q c t e) /\ (lzFull t q /\ bytes_seq e c))"))
		(theorem F lzKeptC ((O U W T class)) #"O = U /\ W = T -> (lzKept O W <-> lzKept U T)" (proof (by congr)))
		(theorem F lzKeptOf ((H class) (bound o v set)) #"lz_storeOk H -> pr o v e. H -> lzKept o v" (all-of '(o v) 'Lid))
		(theorem F lzKeptAt ((H class) (o v set)) #"lz_storeOk H /\ pr o v e. H -> lzKept o v"
			(wits `((o1 ,V) (v1 ,V))
				`(mpbid ,(at-all 2 'lzKeptC 1 2) (Lmpd (mpbird ,(at-all 2 'lzPlaceEq 1 2) ,(snd (up 2))) (Lsyl (!! lzKeptOf o1 v1) ,(fst (up 2)))))))
		(theorem F lzKeptE ((o v set) (bound q c t e set))
			#"lzKept o v -> E. q E. c E. t E. e ((pNat o /\ v = yo_object yo_refKind q c t e) /\ (lzFull t q /\ bytes_seq e c))" 'Lid)
		(theorem F lzLessC ((A B C D class)) #"A = B /\ C = D -> (paLT A C <-> paLT B D)" (proof (by congr)))
		(theorem F lzPlaceIn ((A B S T class) (z set)) #"A = B /\ S = T -> (pr A z e. S <-> pr B z e. T)" (proof (by congr)))
		# all that the store says of the object of a slot
		(theorem F lzSlotIs ((H X W class) (z set) (bound o r b s d set) (hW #"xSet W"))
			#"(lz_storeOnce H /\ lz_storeOk H) /\ lz_slot H X W z -> E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ skv_obj H o r b s d) /\ (paLT W r /\ skv_is s W z))"
			(map-ex '(o r b s d) 'anr
				(let ((has (snd (fst 'anr))) (under (fst (snd 'anr))) (in (snd (snd 'anr))))
						`(iand (iand ,(fst (fst 'anr)) (Lsyl lzObjectOf (iand ,(fst (fst (up 1))) ,has)))
							(iand ,under
								(!! opsUse v (La1i ,(tset object))
									,(uses '(q c t e)
										`(Lsyl (!! lzKeptE q c t e) (Lsyl lzKeptAt (iand ,(snd (fst (up 2))) (mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl ,has anl)))))
										(let ((same (at-of (meet object '(7 q c t . e) (to `(opsSym ,(at 2 1)) `(opsSym ,(snd (fst 'anr))))))))
											`(!! opsUse p (La1i hW)
												,(uses '(x)
													`(Lmpd (mpbird (Lsyl lzLessC (iand anr (opsSym (Lsyl ,(same 'r) anl)))) (Lsyl ,under ,(up 3))) (Lsyl (!! lzFullAt p x) (Lsyl ,(fst (snd 'anr)) anl)))
													(let* ((s-is `(Lsyl ,(same 's) ,(up 2))) (p-is (at 2 1))
															(z-is `(Lsyl skv_only (iand anr (mpbird (Lsyl lzPlaceIn (iand ,p-is (opsSym ,s-is))) (Lsyl ,in ,(up 4)))))))
														`(sylc skv_isEq (iand (iand (opsSym ,s-is) ,p-is) (opsSym ,z-is)) anr))))))))))))
		(theorem F lzAtObject ((G A X Y class)) #"X = Y -> (skv_is G A (pr yo_any X) <-> skv_is G A (pr yo_any Y))" (proof (by congr)))
		(theorem F pub lz_opSlot ((P H M G A I X V class) (z set) (hA #"xSet A") (hI #"xSet I") (hV #"xSet V"))
			(flat #"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G I (pr (yb_bv u40) V)) /\ lz_slot H X V z) ->
				skv_op P (yo_readSlot A I) H M G (pr yo_any z) H M")
			(uses '(o r b s d) `(Lsyl (!! lzSlotIs o r b s d hV) (iand ,(snd 'anl) ,(snd 'anr)))
				`(Lsyl (skv_opReadSlot hA hI)
					(iand ,(fst (fst 'anl))
						(iand (iand (mpbid (Lsyl lzAtObject ,(fst (fst 'anr))) ,(fst (fst (snd 'anl)))) ,(snd (fst 'anr)))
							(iand (iand ,(snd (fst (snd 'anl))) ,(fst (snd 'anr))) (iand (La1i hV) ,(snd (snd 'anr)))))))))
		(theorem F lzEightWide () #"pMul u8 u8 = u40" (proof (by lia)))
		(theorem F pub lz_opWord ((P H M G A I X W class) (hA #"xSet A") (hI #"xSet I") (hW #"xSet W"))
			(flat #"((xSet H /\ xSet M) /\ (lz_storeOnce H /\ lz_storeOk H)) /\ ((skv_is G A (pr yo_any X) /\ skv_is G I (pr (yb_bv u40) mz)) /\ lz_word H X W) ->
				skv_op P (yo_readOctets u8 A I) H M G (pr (yb_bv u40) W) H M")
			(uses '(o r b s d) (snd 'anr)
				`(Lsyl (skv_opReadOctets hA hI ,(num 8) ,(num 64) lzEightWide)
					(iand ,(fst (fst 'anl))
						(iand
							(iand
								(iand (mpbid (Lsyl lzAtObject ,(fst (fst 'anr))) ,(fst (fst (snd 'anl)))) (Lsyl lzObjectOf (iand ,(fst (snd (fst 'anl))) ,(snd (fst 'anr)))))
								(iand ,(snd (fst (snd 'anl))) ,(snd 'anr)))
							(La1i (iani ,(num 0) hW)))))))
		))
