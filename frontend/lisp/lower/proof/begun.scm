# The store while the program makes its constants
(define-library (frontend lisp lower proof begun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/begun"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(define V 'xSetS)

		# -- An object made after another

		(theorem F lzbMemC ((A B X Y G class)) #"A = X /\ B = Y -> (pr A B e. G <-> pr X Y e. G)" (proof (by congr)))
		(theorem F lzbNotSame ((H J V class) (o z set) (bound v v1 set)) #"lz_newIn H J o /\ skv_is H z V -> ~ z = o"
			`(!! opsUse v (Lsyl skv_set anr) (sylc (!! lzNotNew v1) (Lsyl (!! lzNewNone v1) ,(fst (up 1)))
				(mpbird (Lsyl lzbMemC (iand ,refl anr)) (Lsyl skv_val ,(snd (up 1)))))))
		(theorem F lzbGrown ((H G class) (o w set) (bound a v set)) #"lz_grows H G /\ pr o w e. H -> pr o w e. G"
			(wits `((a ,V) (v ,V))
				(let ((same `(Lsyl lzbMemC (iand ,(at 2 1) ,(at 2 2)))))
					`(mpbid ,same (Lmpd (mpbird ,same ,(snd (up 2))) (Lsyl (!! lzGrowsAt a v) ,(fst (up 2))))))))
		(theorem F lzbStays ((H J V class) (o z set) (bound w a v v1 set)) #"lz_newIn H J o /\ skv_is H z V -> skv_is J z V"
			`(iand (iand (La1i xSetS) (Lsyl skv_set anr)) (!! iald w (ibida
				(Lsyl skv_only (iand ,(snd (up 1)) (Lsyl (!! lzIsOld a v) (iand ,(fst (up 1)) (iand (Lsyl (!! lzbNotSame v v1) anl) anr)))))
				(Lsyl (!! lzbGrown a v) (iand (Lsyl lzGrowsNew ,(fst (up 1))) (mpbird (Lsyl lzbMemC (iand ,refl anr)) (Lsyl skv_val ,(snd (up 1))))))))))
		(theorem F lzbNoneOf ((H class) (o set) (bound v set)) #"~ E. v pr o v e. H -> ~ lzHere H o" '(ax_mp (!! lzHereE v) con3))
		(theorem F lzbNoneSo ((H class) (o set) (bound v set)) #"~ lzHere H o -> ~ E. v pr o v e. H" '(ax_mp Lid con3))
		(def F lz_makingOf ((K H R B S D class) (o set)) wff #"(lz_newIn K H o /\ pNat o) /\ skv_obj H o R B S D")
		(define two #"lz_making K H N S D z /\ lz_makingOf H J R B T E o")
		(define obj "(yo_object yo_refKind R B T E)")
		(define old '(Lsyl anl (Lsyl anl anl)))
		(define new '(Lsyl anl (Lsyl anl anr)))
		(define is-new '(Lsyl anr (Lsyl anr anr)))
		(define is-z '(iand (Lsyl anl (Lsyl anl anr)) (Lsyl anr (Lsyl anr anl))))
		(define (under d p) `(Lsyl ,p ,(up d)))
		(theorem F lzbMovedGrows ((K H J N S D R B T E class) (o z set) (bound a v a1 v1 set)) (str two " -> lz_grows (yb_set K o " obj ") J")
			`(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (exp ,(split '(Lsyl (bi1i skvSetAt) anr)
				`(mpbird (Lsyl lzbMemC anr) (Lsyl skv_val ,(under 2 is-new)))
				`(Lsyl (!! lzbGrown a1 v1) (iand ,(under 2 `(Lsyl lzGrowsNew ,new))
					(Lsyl (!! lzbGrown a1 v1) (iand ,(under 2 `(Lsyl lzGrowsNew ,old)) ,(snd 'anr)))))))))))
		(theorem F lzbNotHere ((K H J N S D R B T E class) (Q wff) (o z v set) (bound v1 v2 set)) (str "(" two ") /\\ pr z v e. yb_set K o " obj " -> Q")
			(split '(Lsyl (bi1i skvSetAt) anr)
				`(sylc absurd ,(under 2 `(Lsyl (!! lzbNotSame v1 v2) ,is-z)) ,(fst 'anr))
				`(sylc absurd ,(under 2 `(Lsyl (!! lzbNoneOf v1) (Lsyl (!! lzNewNone v1) ,old))) (Lsyl lzHereI ,(snd 'anr)))))
		(theorem F lzbMovedNone ((K H J N S D R B T E class) (o z set) (bound v v1 v2 w set)) (str two " -> ~ E. v pr z v e. yb_set K o " obj)
			`(Lsyl (!! lzbNoneSo v) (Lsyl inot (exp ,(uses '(w) '(Lsyl (!! lzHereE w) anr) `(Lsyl (!! lzbNotHere v1 v2) (iand ,(fst 'anl) anr)))))))
		(theorem F lzbMovedOnly ((K H J N S D R B T E class) (o z a v set) (bound a1 v1 set))
			(str "(" two ") /\\ pr a v e. J -> a = z \\/ pr a v e. yb_set K o " obj)
			`(casesd
				(exp (orrd (Lsyl (bi2i skvSetAt) (orld (iand anr (Lsyl lzIsNew (iand ,(under 2 is-new) (iand anr ,(snd (up 1))))))))))
				(exp (casesd
					(exp (orld anr))
					(exp (orrd (Lsyl (bi2i skvSetAt) (orrd (iand ,(snd (up 1))
						(Lsyl (!! lzIsOld a1 v1) (iand ,(under 3 old) (iand anr
							(Lsyl (!! lzIsOld a1 v1) (iand ,(under 3 new) (iand ,(snd (up 1)) ,(snd (up 2)))))))))))))))))
		(theorem F lzbMovedNew ((K H J N S D R B T E class) (o z set) (bound a v v1 a1 set)) (str two " -> lz_newIn (yb_set K o " obj ") J z")
			`(Lsyl (!! lzNewI a v) (iand (iand (!! lzbMovedGrows a v a1 v1) (!! lzbMovedNone v v1 a1 a)) (!! iald a (!! iald v (exp (!! lzbMovedOnly a1 v1)))))))
		(theorem F pub lz_moved ((K H J N S D R B T E class) (o z set)) (str two " -> lz_making (yb_set K o " obj ") J N S D z")
			(named `(iand (iand (!! lzbMovedNew a v v1 a1) (Lsyl anr (Lsyl anl anl))) (iand (Lsyl anl (Lsyl anr anl)) (Lsyl (!! lzbStays w a v v1) ,is-z)))))

		# -- `rt` and the constants so far

		(def F lz_slotsReady ((Y C L K S I class) (dummy i v x set)) wff #"A. i A. v (pr i v e. L /\ paLT i I -> E. x (skv_is S i x /\ lz_rep Y C K x v))")
		(def F local lzbHas ((Y C K S class) (i v set) (dummy x set)) wff #"E. x (skv_is S i x /\ lz_rep Y C K x v)")
		(def F local lzbBuffer ((U M D class) (dummy u set)) wff #"E. u (pr M u e. U /\ mem_raw_loadRel D mz u8 u)")
		(def F lz_begun ((U Y C L K H M N S D I class) (z set) (dummy u set)) wff
			(flat #"(((lz_storeOnce K /\ lz_storeOk K) /\ lz_making K H N S D z) /\ lz_whole N u8 S D) /\
				(E. u (pr M u e. U /\ mem_raw_loadRel D mz u8 u) /\ lz_slotsReady Y C L K S I)"))
		(define begun #"(((lz_storeOnce K /\ lz_storeOk K) /\ lz_making K H N S D z) /\ lz_whole N u8 S D) /\ (lzbBuffer U M D /\ lz_slotsReady Y C L K S I)")
		(theorem F lzbBegunE ((U Y C L K H M N S D I class) (z set)) (str "lz_begun U Y C L K H M N S D I z -> " begun) 'Lid)
		(theorem F lzbBegunI ((U Y C L K H M N S D I class) (z set)) (str begun " -> lz_begun U Y C L K H M N S D I z") 'Lid)
		(theorem F lzbReadyI ((Y C L K S I class) (bound i v set)) #"A. i A. v (pr i v e. L /\ paLT i I -> lzbHas Y C K S i v) -> lz_slotsReady Y C L K S I" 'Lid)
		(theorem F lzbReadyAt ((Y C L K S I class) (bound i v set)) #"lz_slotsReady Y C L K S I -> pr i v e. L /\ paLT i I -> lzbHas Y C K S i v" (all-of '(i v) 'Lid))
		(theorem F lzbHasKeep ((Y C K G S class) (i v set)) #"lz_grows K G -> lzbHas Y C K S i v -> lzbHas Y C G S i v" (named '(!! eximd x (anim2d lz_repKeep))))
		(theorem F lzbReadyKeep ((Y C L K G S I class) (bound i v set)) #"lz_grows K G /\ lz_slotsReady Y C L K S I -> lz_slotsReady Y C L G S I"
			'(Lsyl (!! lzbReadyI i v) (!! iald i (!! iald v (syld (Lsyl (!! lzbReadyAt i v) anr) (Lsyl lzbHasKeep anl))))))

		(theorem F lzbNoneLess ((K H class) (o set) (bound w a v set)) #"lz_grows K H /\ ~ lzHere H o -> ~ lzHere K o"
			`(mtd anr (exp ,(uses '(w) '(Lsyl (!! lzHereE w) anr) `(Lsyl lzHereI (Lsyl (!! lzbGrown a v) (iand ,(fst (up 2)) anr)))))))
		(define (part p . path) (apply pth `((Lsyl lzbBegunE ,p) ,@path)))
		(define more-text (str "lz_begun U Y C L K H M N S D I z /\\ (lz_makingOf H J R B T E o /\\ lz_whole R B T E) -> "
			"lz_begun U Y C L (yb_set K o " obj ") J M N S D I z /\\ lz_grows K (yb_set K o " obj ")"))
		(theorem F lzbFresh ((K H J N S D R B T E class) (o z set) (bound w a v set)) (str two " -> lz_newIn K K o")
			`(Lsyl (!! lzNewSelf a v) (Lsyl (!! lzbNoneSo v) (Lsyl (!! lzbNoneLess w a v)
				(iand (Lsyl lzGrowsNew ,old) (Lsyl (!! lzbNoneOf v) (Lsyl (!! lzNewNone v) ,new)))))))
		(theorem F lzbMore ((U Y C L K H J M N S D I R B T E class) (o z set) (bound i v w a set)) more-text
			(note `(iand ,(part 'anl 'anl 'anl 'anr) ,(fst 'anr))
				(note `(Lsyl lz_filled (iand
						(iand ,(part '(Lsyl anl anl) 'anl 'anl 'anl) (iand (Lsyl (!! lzbFresh w a v) anr) (Lsyl anr (Lsyl anl (Lsyl anr anr)))))
						(iand (Lsyl anr (Lsyl anl (Lsyl anr (Lsyl anr anr)))) ,(pth 'anl 'anr 'anr))))
					(let ((q '(Lsyl anl anl)))
						`(iand (Lsyl lzbBegunI (iand
								(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl lz_moved ,(snd 'anl))) ,(part (fst q) 'anl 'anr))
								(iand ,(part (fst q) 'anr 'anl) (Lsyl (!! lzbReadyKeep i v) (iand ,(pth 'anr 'anl 'anr) ,(part (fst q) 'anr 'anr))))))
							,(pth 'anr 'anl 'anr))))))
		(theorem F pub lz_begunMore ((U Y C L K H J M N S D I R B T E class) (o z set)) more-text (named '(!! lzbMore i v w a)))

		(theorem F lzbHasC ((Y C K S X Z class) (i v set)) #"X = Z -> (skv_is S i X /\ lz_rep Y C K X v <-> skv_is S i Z /\ lz_rep Y C K Z v)" (proof (by congr)))
		(theorem F lzbHasJ ((Y C K S class) (i v set) (bound x set)) #"E. x (skv_is S i x /\ lz_rep Y C K x v) -> lzbHas Y C K S i v" 'Lid)
		(theorem F lzbHasI((Y C K S X class) (i v set)) #"skv_is S i X /\ lz_rep Y C K X v -> lzbHas Y C K S i v"
			(named '(!! opsUse x (Lsyl skv_set anl) (Lsyl (!! lzbHasJ x) (Lsyl (!! iex x) (mpbird (Lsyl lzbHasC anr) anl))))))
		(theorem F lzbHasMore ((Y C K S I X class) (i v set)) #"~ i = I -> lzbHas Y C K S i v -> lzbHas Y C K (yb_set S I X) i v" (named '(!! eximd x (anim1d (exp skv_there)))))
		(theorem F lzbIsC ((S I X class) (i set)) #"i = I -> (skv_is S i X <-> skv_is S I X)" (proof (by congr)))
		(theorem F lzbUnderOr ((I J class)) #"(pNat I /\ pNat J) /\ paLT J (ms I) -> J = I \/ paLT J I" (proof (by lia :cert ((0 1)))))
		(theorem F lzbUnder ((I class) (i set)) #"pNat I /\ (paLT i (ms I) /\ ~ i = I) -> paLT i I"
			`(Lmpd ,(snd (snd 'Lid)) (Lsyl lzbUnderOr (iand (iand anl (Lsyl lzUnderNat (iand anl ,(fst 'anr)))) ,(fst 'anr)))))
		(theorem F lzbAtNext ((L I class) (i v set)) #"i = I -> (pr i v e. L <-> pr I v e. L)" '(Lsyl lzbMemC (iand Lid (La1i mEqId))))
		(define put #"(lz_begun U Y C L K H M N S D I z /\ (pNat I /\ xSet X)) /\ (A. v (pr I v e. L -> lz_rep Y C K X v) /\ lz_making K J N (yb_set S I X) D z)")
		(def F local lzbNext ((Y C L K I X class) (dummy v set)) wff #"A. v (pr I v e. L -> lz_rep Y C K X v)")
		(theorem F lzbNextAt ((Y C L K I X class) (bound v set)) #"lzbNext Y C L K I X -> pr I v e. L -> lz_rep Y C K X v" (all-of '(v) 'Lid))
		(theorem F lzbNextI ((Y C L K I X class) (bound v set)) #"A. v (pr I v e. L -> lz_rep Y C K X v) -> lzbNext Y C L K I X" 'Lid)
		(theorem F lzbPutReady((Y C L K S I X class) (bound i v set))
			#"(lz_slotsReady Y C L K S I /\ (pNat I /\ xSet X)) /\ lzbNext Y C L K I X -> lz_slotsReady Y C L K (yb_set S I X) (ms I)"
			`(Lsyl (!! lzbReadyI i v) (!! iald i (!! iald v (exp (casesd
				(exp (Lsyl lzbHasI (iand
					(mpbird (Lsyl lzbIsC anr) (Lsyl skv_here (iand (Lsyl lzWordSet ,(pth (up 2) 'anl 'anr 'anl)) ,(pth (up 2) 'anl 'anr 'anr))))
					(Lmpd (mpbid (Lsyl lzbAtNext anr) ,(fst (at 2 1))) (Lsyl (!! lzbNextAt v) ,(snd (up 2)))))))
				(exp (Lmpd
					(Lmpd (iand ,(fst (at 2 1)) (Lsyl lzbUnder (iand ,(pth (up 2) 'anl 'anr 'anl) (iand ,(snd (at 2 1)) anr)))) (Lsyl (!! lzbReadyAt i v) ,(pth (up 2) 'anl 'anl)))
					(Lsyl lzbHasMore anr)))))))))
		(theorem F lzbWholeC ((R S D U W A B class)) #"U = A /\ W = B -> (lz_whole R u8 (yb_set S U W) D <-> lz_whole R u8 (yb_set S A B) D)" (proof (by congr)))
		(theorem F lzbWholeSet ((R S D U W class) (bound u w set)) #"(xSet U /\ xSet W) /\ lz_whole R u8 S D -> lz_whole R u8 (yb_set S U W) D"
			`(!! opsUse u (Lsyl anl anl) (!! opsUse w ,(pth (up 1) 'anl 'anr)
				(mpbid (Lsyl lzbWholeC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (lz_wholeSet ,V ,V) ,(snd (up 2)))))))
		(theorem F pub lz_begunPut ((U Y C L K H J M N S D I X class) (z set) (bound v set)) (str put " -> lz_begun U Y C L K J M N (yb_set S I X) D (ms I) z")
			(let ((b (λ path (apply part (cons '(Lsyl anl anl) path)))))
				`(Lsyl lzbBegunI (iand
					(iand (iand ,(b 'anl 'anl 'anl) ,(snd 'anr)) (Lsyl (!! lzbWholeSet u w) (iand (iand (Lsyl lzWordSet ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)) ,(b 'anl 'anr))))
					(iand ,(b 'anr 'anl) (Lsyl (!! lzbPutReady i v) (iand (iand ,(b 'anr 'anr) ,(pth 'anl 'anr)) (Lsyl (!! lzbNextI v) ,(fst 'anr)))))))))

		(theorem F lzbInStore ((H K S N D Y C class) (z i v set) (bound a set))
			#"(skv_obj H z N u8 S D /\ lz_grows K H) /\ (paLT i N /\ lzbHas Y C K S i v) -> lz_repIn Y C H (yo_ofObj z) i v"
			(named `(Lmpd ,(pth 'anr 'anr) (!! eximd a (exp (iand
				(Lsyl lz_objectSlot (iand ,(pth (up 1) 'anl 'anl) (iand ,(pth (up 1) 'anr 'anl) ,(fst 'anr))))
				(Lmpd ,(snd 'anr) (Lsyl lz_repKeep ,(pth (up 1) 'anl 'anr)))))))))
		(theorem F lzbBufferIn ((U H M N S D class) (z set) (bound u set)) #"skv_obj H z N u8 S D -> lzbBuffer U M D -> lzBufferAt U H M (yo_ofObj z)"
			(named '(!! eximd u (anim2d (exp lz_objectWord)))))
		(theorem F lzbHasAllI ((Y C L H Z class) (bound i v set)) #"A. i A. v (pr i v e. L -> lz_repIn Y C H Z i v) -> lzHasAll Y C L H Z" 'Lid)
		(def F local lzbSlots ((L N class) (dummy i v set)) wff #"A. i A. v (pr i v e. L -> paLT i N)")
		(theorem F lzbSlotsAt ((L N class) (bound i v set)) #"lzbSlots L N -> pr i v e. L -> paLT i N" (all-of '(i v) 'Lid))
		(theorem F lzbSlotsI ((L N class) (bound i v set)) #"A. i A. v (pr i v e. L -> paLT i N) -> lzbSlots L N" 'Lid)
		(theorem F lzbWorld ((U Y C L K H M N S D class) (z set)) #"lz_begun U Y C L K H M N S D N z /\ lzbSlots L N -> lz_world U Y C L H M (yo_ofObj z)"
			(let* ((b (λ (d . path) (apply part (cons (fst (up d)) path)))) (making (λ (d) (b d 'anl 'anl 'anr))))
				(named `(Lsyl (bi2i lzWorldIn) (iand
					(Lsyl lz_newStore (iand (iand ,(b 0 'anl 'anl 'anl) ,(fst (making 0))) (iand ,(snd (making 0)) ,(b 0 'anl 'anr))))
					(iand (Lmpd ,(b 0 'anr 'anl) (Lsyl (!! lzbBufferIn u) ,(snd (making 0))))
						(Lsyl (!! lzbHasAllI i v) (!! iald i (!! iald v (exp
							,(note `(Lmpd anr (Lsyl (!! lzbSlotsAt i v) ,(snd (up 1))))
								`(Lsyl (!! lzbInStore a) (iand (iand ,(snd (making 2)) (Lsyl lzGrowsNew ,(pth (making 2) 'anl 'anl)))
									(iand anr (Lmpd (iand ,(at 2 1) anr) (Lsyl (!! lzbReadyAt i v) ,(b 2 'anr 'anr)))))))))))))))))
		(theorem F pub lz_begunWorld ((U Y C L K H M N S D class) (z set) (bound i v set))
			#"lz_begun U Y C L K H M N S D N z /\ A. i A. v (pr i v e. L -> paLT i N) -> lz_world U Y C L H M (yo_ofObj z)"
			'(Lsyl lzbWorld (iand anl (Lsyl (!! lzbSlotsI i v) anr))))
		))
