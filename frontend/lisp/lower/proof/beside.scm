# A new pair beside the frame of a call
(define-library (frontend lisp lower proof beside)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:)
		(prefix (only (frontend lisp lower proof frame) F) frontend/lisp/lower/proof/frame:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/beside"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(import-unit F frontend/lisp/lower/proof/frame:F)
		(define V 'xSetS)

		# -- The objects that a store keeps

		(theorem F lzBesideNot ((G H class) (o p v set) (bound w set)) #"lz_newIn G H p /\ pr o v e. G -> ~ o = p"
			'(sylc (!! lzNotNew w) (Lsyl (!! lzNewNone w) anl) anr))
		(theorem F lzGrowsTo ((H G class) (o v set) (bound a u set)) #"lz_grows H G /\ pr o v e. H -> pr o v e. G"
			(wits `((a ,V) (u ,V)) `(mpbid ,(at-all 2 'lzPlaceEq 1 2) (Lmpd (mpbird ,(at-all 2 'lzPlaceEq 1 2) ,(snd (up 2))) (Lsyl (!! lzGrowsAt a u) ,(fst (up 2)))))))
		(theorem F lzBesideSet ((G H class) (o p v set) (bound n w a u set)) #"lz_newIn G H p /\ skv_is G o v -> ~ o = p /\ skv_is H o v"
			(note `(Lsyl (!! lzBesideNot w) (iand anl (Lsyl skv_val anr)))
				`(iand anr (!! skvI n w (La1i ,V) (La1i ,V) (ibid
					(exp (Lsyl skv_only (iand ,(snd (up 3)) (Lsyl (!! lzIsOld a u) (iand ,(fst (up 3)) (iand ,(at 3 1)
						(mpbid (Lsyl skrElL (Lsyl xEq1 ,(at 2 1))) anr)))))))
					(exp (mpbird (Lsyl lzPlaceEq (iand ,(at 2 1) anr)) (Lsyl (!! lzGrowsTo a u) (iand (Lsyl lzGrowsNew ,(fst (up 3))) (Lsyl skv_val ,(snd (up 3))))))))))))
		(theorem F lzBesideIs ((G H X class) (o p set)) #"lz_newIn G H p /\ skv_is G o X -> ~ o = p /\ skv_is H o X"
			(named `(!! opsUse q1 (Lsyl skv_set anr) (Lmpd
				(Lsyl (!! lzBesideSet q2 q3 q4 q5) (iand ,(fst 'anl) (mpbird (Lsyl lzIsW anr) ,(snd 'anl))))
				(anim2d (Lsyl bi1 (Lsyl lzIsW anr)))))))
		(theorem F pub lz_besideObject ((G H R B S D class) (o p set)) #"lz_newIn G H p /\ skv_obj G o R B S D -> ~ o = p /\ skv_obj H o R B S D"
			(note `(Lsyl lzBesideIs (iand anl ,(snd 'anr))) `(iand ,(fst 'anr) (iand ,(fst (snd 'anl)) ,(snd 'anr)))))

		(theorem F lzLessSet ((H class) (o p v set) (bound n w set)) #"skv_is H p v /\ ~ p = o -> skv_is (lz_less H o) p v"
			`(!! skvI n w (La1i ,V) (La1i ,V) (bitrd (La1i lzLessAt) (ibid
				(exp (Lsyl skv_only (iand ,(fst (up 2)) (mpbid (Lsyl skrElL (Lsyl xEq1 anlr)) ,(fst 'anr)))))
				(exp (iand
					(mpbird (Lsyl lzPlaceEq (iand anlr anr)) (Lsyl skv_val ,(fst (up 2))))
					(mpbird (noteqd (Lsyl Teqeq1 anlr)) ,(snd (up 2)))))))))
		(theorem F lzLessIs ((H X class) (o p set)) #"skv_is H p X /\ ~ p = o -> skv_is (lz_less H o) p X"
			(named `(!! opsUse q1 (Lsyl skv_set anl) (mpbid (Lsyl lzIsW anr) (Lsyl (!! lzLessSet q2 q3) (iand (mpbird (Lsyl lzIsW anr) ,(fst 'anl)) ,(snd 'anl)))))))
		(theorem F pub lz_lessObject ((H R B S D class) (o p set)) #"skv_obj H p R B S D /\ ~ p = o -> skv_obj (lz_less H o) p R B S D"
			`(iand ,(fst 'anl) (Lsyl lzLessIs (iand ,(snd 'anl) anr))))

		(theorem F lzObjectHas ((G X P Z class) (bound o r b s d set)) #"(skv_obj G o r b s d /\ (paLT P r /\ pr P Z e. s)) /\ X = yo_ofObj o -> lz_slot G X P Z"
			(ex '(o r b s d) `(iand (iand anr (Lsyl skv_val ,(pth 'anl 'anl 'anr))) ,(snd 'anl))))
		(theorem F pub lz_objectHas ((G R B S D P Z class) (o set)) #"skv_obj G o R B S D /\ (paLT P R /\ pr P Z e. S) -> lz_slot G (yo_ofObj o) P Z"
			(let ((s (λ path (apply pth `((Lsyl anl anl) ,@path)))))
				(named (with-sets `((q1 (La1i ,V)) (q2 ,(s 'anr 'anl 'anl)) (q3 ,(s 'anr 'anl 'anr)) (q4 ,(s 'anr 'anr 'anl)) (q5 ,(s 'anr 'anr 'anr)))
					(λ (d lf rl eq) `(Lsyl (!! lzObjectHas q1 q2 q3 q4 q5)
						(iand (iand ,(rl '(skv_obj G q1 q2 q3 q4 q5) (fst (up d))) (iand ,(rl '(paLT P q2) (fst (snd (up d)))) (mpbird (Lsyl skvElR ,(at 5 4)) ,(snd (snd (up d)))))) ,(eq '(yo_ofObj q1)))))))))
		(theorem F lzRepInZC ((Y C H X P Z W class) (a set)) #"a = Z -> (lz_slot H X P a /\ lz_rep Y C H a W <-> lz_slot H X P Z /\ lz_rep Y C H Z W)" (proof (by congr)))
		(theorem F lzRepInI ((Y C H X P Z W class) (bound a set) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_rep Y C H Z W -> lz_repIn Y C H X P W"
			'(!! opsUse a (La1i hZ) (Lsyl (!! iex a) (mpbird (Lsyl lzRepInZC anr) anl))))
		(theorem F pub lz_inSlot ((Y C H X P Z W class) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_rep Y C H Z W -> lz_repIn Y C H X P W" (named '(lzRepInI hZ)))

		# -- The frame, and the list of the last arguments

		(def F lz_spread ((Y C K G O N S D L T class)) wff
			#"((lz_storeOnce G /\ lz_storeOk G) /\ lz_grows K (lz_less G O)) /\ (skv_obj G O (ms (ms N)) u8 S D /\ lz_rep Y C (lz_less G O) L T)")
		(theorem F lzGrowsThen ((K G H class) (bound a v set)) #"lz_grows K G /\ lz_grows G H -> lz_grows K H"
			`(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (syld (Lsyl (!! lzGrowsAt a v) anl) (Lsyl (!! lzGrowsAt a v) anr))))))
		(theorem F pub lz_growsThen ((K G H class)) #"lz_grows K G /\ lz_grows G H -> lz_grows K H" (named 'lzGrowsThen))
		(theorem F lzTwoSlots () #"paLT mz u2 /\ paLT u1 u2" (proof (by lia)))
		(theorem F pub lz_spreadPair ((Y C K G H N S D L T X W E class) (o p set) (hX #"xSet X") (hL #"xSet L") (hW #"xSet W") (hT #"xSet T"))
			(str "(lz_spread Y C K G o N S D L T /\\ lz_rep Y C K X W) /\\ (lz_making G H u2 (yb_set (yb_set (lz_empty u2) mz X) u1 L) E p /\\ (mem_raw_loadRel E mz u8 lz_isPair /\\ bytes_seq E u8)) -> "
				"lz_spread Y C K H o N S D (yo_ofObj p) (lm_pair W T)")
			(let*
				((spread (λ (d . path) (apply pth `(,(up d) anl anl ,@path)))) (making (λ (d . path) (apply pth `(,(up d) anr anl ,@path)))) (word (λ (d) (pth (up d) 'anr 'anr)))
					(slots (λ (d) `(iand ,(at 4 4) (iand (La1i (,(car d) lzTwoSlots)) ,(cadr d))))))
				(note `(iand
						(Lsyl lz_newStore (iand (iand ,(spread 0 'anl 'anl) ,(making 0 'anl))
							(iand ,(making 0 'anr) (Lsyl (lz_wholeSet ,(num 1) hL) (Lsyl (lz_wholeSet ,(num 0) hX) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(snd (word 0)))))))))
						(Lsyl lz_growsThen (iand ,(spread 0 'anl 'anr) (Lsyl lz_lessMore (Lsyl lzGrowsNew ,(making 0 'anl 'anl))))))
					(note `(Lsyl lz_besideObject (iand ,(making 1 'anl 'anl) ,(spread 1 'anr 'anl)))
						(note `(Lsyl lz_lessMore (Lsyl lzGrowsNew ,(making 2 'anl 'anl)))
							(note `(Lsyl lz_lessObject (iand ,(making 3 'anr) (Lsyl inot (exp (sylc absurd ,(fst (at 4 2)) (opsSym anr))))))
								`(iand ,(at 4 1) (iand ,(snd (at 4 2))
									(Lsyl (lz_pairIs ,(pS (num 1) V) hW hT) (iand
										(Lsyl lz_objectWord (iand anr ,(fst (word 4))))
										(iand
											(Lsyl (lz_inSlot hX) (iand
												(Lsyl lz_objectSlot ,(slots `(anl (La1i (ax_mp (iani ,(ne 0 1) (ax_mp (iani ,(num 0) hX) skv_here)) skv_there)))))
												(Lmpd ,(pth (up 4) 'anl 'anr) (Lsyl lz_repKeep ,(snd (at 4 1))))))
											(Lsyl (lz_inSlot hL) (iand
												(Lsyl lz_objectSlot ,(slots `(anr (La1i (ax_mp (iani ,(num 1) hL) skv_here)))))
												(Lmpd ,(spread 4 'anr 'anr) (Lsyl lz_repKeep ,(at 4 3))))))))))))))))
))
