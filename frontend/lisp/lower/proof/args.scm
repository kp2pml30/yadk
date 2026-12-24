# The frame of arguments that a primitive gets: the store with it is in order, and has an object for each argument
(define-library (frontend lisp lower proof args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp dialect takes) F) frontend/lisp/dialect/takes:)
		(prefix (only (frontend lisp lower proof fills) F) frontend/lisp/lower/proof/fills:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/args"))
		(import-unit F frontend/lisp/dialect/takes:F)
		(import-unit F frontend/lisp/lower/proof/fills:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define V 'xSetS)

		# -- The store

		(define new "(lz_newIn H G o /\\ skv_is G o X)")
		(theorem F lzArgsOnce ((H G X class) (o set) (bound a v w a1 v1 set)) (str "lz_storeOnce H /\\ " new " -> lz_storeOnce G")
			(let* ((it (λ (d) (snd (up d)))) (is (λ (p) `(Lsyl lzIsNew (iand ,(snd (it 2)) (iand anr ,p))))) (old (λ (p) `(Lsyl (!! lzIsOld a1 v1) (iand ,(fst (it 2)) (iand anr ,p))))))
				`(Lsyl (!! lzStoreOnceI a v w) (!! iald a (!! iald v (!! iald w (exp (casesd
					(exp ,(to (is (fst (at 2 1))) (is (snd (at 2 1)))))
					(exp (Lsyl lzOnceAt (iand ,(fst (up 2)) (iand ,(old (fst (at 2 1))) ,(old (snd (at 2 1)))))))))))))))
		(define slots "A. i A. v A. t (ll_drop A i (lm_pair v t) -> E. z (pr (ms i) z e. s /\\ lz_rep Y C H z v))")
		(define object "(yo_object yo_refKind (ms (ms n)) u8 s d)")
		(define given (str "((X = yo_ofObj o /\\ pNat o) /\\ ~ E. v pr o v e. H) /\\ ((J = yb_set H o " object " /\\ lz_storeOk J) /\\ "
			"(((paLT n u8000000 /\\ mem_raw_loadRel d mz u8 (lz_isArgs n)) /\\ ll_drop A n lm_nil) /\\ " slots "))"))
		(theorem F lzArgsE ((Y C H J X A class) (bound o s d n z i v t set)) (str "lz_newArgs Y C H J X A -> E. o E. s E. d E. n (" given ")") 'Lid)
		(theorem F lzArgsSame ((H J G V class) (o set)) #"J = G -> (lz_newIn H J o /\ skv_is J o V <-> lz_newIn H G o /\ skv_is G o V)" (proof (by congr)))
		(theorem F lzArgsMsSet ((K class)) #"xSet K -> xSet (ms K)" (named (with-sets '((q1 Lid)) (λ (d lf rl eq) (lf '(xSet (ms q1)) '(La1i smMsSet))))))
		(define object-set `(xSetP ,(num 7) (xSetP (ax_mp ,V (ax_mp ,V lzArgsMsSet)) (xSetP ,(num 8) (xSetP ,V ,V)))))
		(theorem F lzArgsNew ((H J class) (o n s d set) (bound a v set))
			(str "~ E. v pr o v e. H /\\ J = yb_set H o " object " -> lz_newIn H J o /\\ skv_is J o " object)
			`(mpbird (Lsyl lzArgsSame anr) (iand (Lsyl lz_newSet (Lsyl (!! lzNewSelf a v) anl)) (La1i (ax_mp (iani ,V ,object-set) skv_here)))))
		(theorem F lzArgsWorld ((U Y C L H M Z J X A class) (bound o s d n z i v t a w a1 v1 set))
			"lz_world U Y C L H M Z /\\ lz_newArgs Y C H J X A -> lz_world U Y C L J M Z /\\ lz_grows H J"
			(uses '(o s d n) '(Lsyl (!! lzArgsE o s d n z i v t) anr)
				(note `(Lsyl (!! lzArgsNew a v) (iand ,(snd (fst 'anr)) ,(pth 'anr 'anr 'anl 'anl)))
					(note `(Lsyl lzGrowsNew ,(fst 'anr))
						`(iand
							(Lsyl lz_worldKeep (iand (iand ,(fst (up 3)) anr) (iand
								(Lsyl (!! lzArgsOnce a v w a1 v1) (iand (Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (up 3))))) ,(at 3 2)))
								,(pth (at 3 1) 'anr 'anl 'anr))))
							anr)))))
		(theorem F pub lz_argsWorld ((U Y C L H M Z J X A class))
			#"lz_world U Y C L H M Z /\ lz_newArgs Y C H J X A -> lz_world U Y C L J M Z /\ lz_grows H J" (named '(!! lzArgsWorld q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))

		# -- An argument

		(theorem F lzArgsUnder ((I D N class)) #"(pNat I /\ pNat D) /\ pAdd I D = N -> paLT (ms I) (ms (ms N))" (proof (by lia)))
		(theorem F lzArgsSlotI ((J X P Z class) (bound o r b s d set))
			#"E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has J o yo_refKind r b s d) /\ (paLT P r /\ pr P Z e. s)) -> lz_slot J X P Z" 'Lid)
		(theorem F lzArgsHas ((J P Z class) (o r b n s d set))
			(str "r = ms (ms n) /\\ b = u8 -> (yo_has J o yo_refKind r b s d /\\ (paLT P r /\\ pr P Z e. s) <-> yo_has J o yo_refKind (ms (ms n)) u8 s d /\\ (paLT P (ms (ms n)) /\\ pr P Z e. s))")
			(proof (by congr)))
		(theorem F lzArgsPut ((J X P Z class) (o n s d set) (bound r b set))
			#"X = yo_ofObj o /\ (yo_has J o yo_refKind (ms (ms n)) u8 s d /\ (paLT P (ms (ms n)) /\ pr P Z e. s)) -> lz_slot J X P Z"
			(wits `((r (ax_mp ,V (ax_mp ,V lzArgsMsSet))) (b ,(num 8)))
				(note `(mpbird (Lsyl lzArgsHas (iand anlr anr)) ,(snd (up 2)))
					`(Lsyl (!! lzArgsSlotI o r b s d) ,(ex '(o r b s d) `(iand (iand ,(fst (up 3)) ,(fst 'anr)) ,(snd 'anr)))))))
		(define (slot i v t) (str "(ll_drop A " i " (lm_pair " v " " t ") -> E. z (pr (ms " i ") z e. s /\\ lz_rep Y C H z " v "))"))
		(theorem F lzArgsSlotC ((Y C H A class) (i v t j x u s z set)) (str "i = j /\\ (v = x /\\ t = u) -> (" (slot "i" "v" "t") " <-> " (slot "j" "x" "u") ")") (proof (by congr)))
		(theorem F lzArgsSlot ((Y C H A class) (j x u s set) (bound i v t z set)) (str slots " /\\ ll_drop A j (lm_pair x u) -> E. z (pr (ms j) z e. s /\\ lz_rep Y C H z x)")
			(wits `((i ,V) (v ,V) (t ,V))
				`(Lmpd ,(snd (up 3)) (mpbid (Lsyl lzArgsSlotC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(all-of '(i v t) (fst (up 3)))))))
		(define NIL (pS (num 0) (num 0)))
		(theorem F lzArgsLess ((a n j x u set) (bound t e set)) #"ll_drop a n lm_nil /\ ll_drop a j (lm_pair x u) -> paLT (ms j) (ms (ms n))"
			`(!! opsUse t (La1i ,(pS (num 2) V V))
				,(uses '(e) `(Lsyl (!! ll_dropUnder e) (iand ,(fst 'anl) (mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl anr))) ,(snd 'anl))))
					`(Lsyl lzArgsUnder (iand (iand (Lsyl (ltkNatAt ,V ,V ,(pS (num 2) V V)) ,(snd (up 2))) (Lsyl (ltkNatAt ,V ,V ,NIL) ,(snd 'anr))) ,(fst 'anr))))))
		(theorem F lzArgsRepIn ((Y C H X P V class) (bound z set)) #"E. z (lz_slot H X P z /\ lz_rep Y C H z V) -> lz_repIn Y C H X P V" 'Lid)
		(define has #"lz_newArgs Y C H J X a /\ ll_drop a j (lm_pair x u) -> lz_repIn Y C J X (ms j) x")
		(theorem F lzArgsAt ((Y C H J X class) (a j x u set) (bound o s d n z i v t b r e set)) has
			(uses '(o s d n) '(Lsyl (!! lzArgsE o s d n z i v t) anl)
				(let ((it (λ (d . path) (apply pth (cons (at d 1) path)))) (drop (λ (d) (snd (up d)))))
					(note `(Lsyl (!! lzArgsNew i v) (iand ,(it 1 'anl 'anr) ,(it 1 'anr 'anl 'anl)))
						`(Lsyl (!! lzArgsRepIn z) ,(map-ex '(z) `(Lsyl (!! lzArgsSlot i v t z) (iand ,(it 2 'anr 'anr 'anr) ,(drop 2)))
							`(iand
								(Lsyl (!! lzArgsPut r b) (iand ,(it 3 'anl 'anl 'anl) (iand (Lsyl skv_val ,(snd (at 2 1)))
									(iand (Lsyl (!! lzArgsLess t e) (iand ,(it 3 'anr 'anr 'anl 'anr) ,(drop 3))) ,(fst 'anr)))))
								(Lmpd ,(snd 'anr) (Lsyl lz_repKeep (Lsyl lzGrowsNew ,(fst (at 2 1))))))))))))
		(theorem F lzArgsAtSet ((Y C H J X class) (a j x u set)) has (named '(!! lzArgsAt q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11)))
		(theorem F lzArgsAtOf ((Y C H J X I U class) (a x set) (bound j u set) (hI #"xSet I") (hU #"xSet U"))
			#"lz_newArgs Y C H J X a /\ ll_drop a I (lm_pair x U) -> lz_repIn Y C J X (ms I) x"
			`(!! opsUse j (La1i hI) (!! opsUse u (La1i hU)
				,(renamed `((j . ,(at 2 1)) (u . anr)) (λ (lf rl eq)
					(lf '(lz_repIn Y C J X (ms j) x) `(Lsyl lzArgsAtSet ,(rl '(and (lz_newArgs Y C H J X a) (ll_drop a j (lm_pair x u))) (up 2)))))))))

		# -- 1 argument, 2, or another number of them

		(theorem F lzArgsOneNum () #"u1 = ms mz" (proof (by lia)))
		(theorem F lzArgsTwoNum () #"u2 = ms (ms mz)" (proof (by lia)))
		(define MS1 `(ax_mp ,(num 0) lzArgsMsSet))
		(define MS2 `(ax_mp ,MS1 lzArgsMsSet))
		(define nat-0 '(La1i pZeroNat))
		(define nat-1 '(La1i (ax_mp pZeroNat pSuccNat)))
		(define (is a n p) `(mpbird (Lsyl ldrDropC (iand ,a (iand ,n ,refl))) ,p))
		(theorem F lzArgsOneOf ((a set) (bound x b set)) #"ll_drop a (ms mz) lm_nil -> E. x a = lm_one x"
			(uses '(x b) `(Lsyl (!! ldrRestE x b) (Lsyl (ltkRestOfAt ,V ,(num 0) ,NIL) (iand ,nat-0 Lid)))
				(ex '(x) `(mEqTrd ,(fst 'anr) (Lsyl ltkPairC (iand ,refl (opsSym (Lsyl (ltkZeroAt ,V ,NIL) ,(snd 'anr)))))))))
		(theorem F lzArgsTwoOf ((a set) (bound x y b c set)) #"ll_drop a (ms (ms mz)) lm_nil -> E. x E. y a = lp_two x y"
			(uses '(x b) `(Lsyl (!! ldrRestE x b) (Lsyl (ltkRestOfAt ,V ,MS1 ,NIL) (iand ,nat-1 Lid)))
				(uses '(y) `(Lsyl (!! lzArgsOneOf y c) ,(snd 'anr))
					(ex '(x y) `(mEqTrd ,(fst (at 2 1)) (Lsyl ltkPairC (iand ,refl anr)))))))
		(theorem F lzArgsSum ((A B D class)) #"A = B -> pAdd A D = pAdd B D" (proof (by congr)))
		(theorem F lzArgsAll ((M D N class)) #"(pNat M /\ pAdd M D = N) /\ D = mz -> M = N" (proof (by lia)))
		(theorem F lzArgsNumber ((a n set) (M class) (hM #"xSet M") (bound m t d v c j set)) #"ll_drop a n lm_nil /\ ll_drop a M lm_nil -> M = n"
			(wits `((m hM) (t ,NIL))
				(uses '(d) `(Lsyl (!! ll_dropUnder d) (iand ,(fst (up 2)) ,(is refl (at 2 1) `(mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl anr))) ,(snd (up 2))))))
					(note `(Lsyl (ltkNatAt ,V hM ,NIL) ,(snd (up 3)))
						(split-ex `(Lsyl (ltkLastAt ,V ,V ,NIL) (mpbid (Lsyl ldrDropC (iand ,(at 2 2) (iand ,refl ,refl))) ,(snd (at 1 2))))
							`(Lsyl lzArgsAll (iand (iand ,(at 2 1) (mEqTrd (Lsyl lzArgsSum (opsSym ,(at 5 2))) ,(fst (at 3 1)))) ,(fst 'anr)))
							'(v c j)
							`(sylc absurd (La1i ,(ne 0 1)) (Lsyl ltkNoPair ,(fst (snd 'anr)))))))))
		(theorem F lzRepInP ((Y C H X P Q V class)) #"P = Q -> (lz_repIn Y C H X P V <-> lz_repIn Y C H X Q V)" (proof (by congr)))
		(define first `(La1i (ll_dropFirstAt ,(pS (num 2) V V))))
		# the slot N of the frame, from the rest of the arguments at I
		(define (slot-at n i rest drop) `(mpbird (Lsyl lzRepInP (La1i ,n)) (Lsyl (!! lzArgsAtOf j u ,i ,rest) (iand ,(fst (up 1)) ,drop))))
		(theorem F lzArgsOne ((Y C H J X class) (a n set) (bound x b j u set))
			#"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u1) -> E. x (a = lm_one x /\ lz_repIn Y C J X u1 x)"
			(map-ex '(x) `(Lsyl (!! lzArgsOneOf x b) ,(is refl `(mEqTrd (opsSym (La1i lzArgsOneNum)) (opsSym ,(snd 'anr))) (fst 'anr)))
				`(iand anr ,(slot-at 'lzArgsOneNum (num 0) NIL (is 'anr refl `(La1i (ll_dropFirstAt ,(pS (num 2) V NIL))))))))
		(theorem F pub lz_argsOne ((Y C H J X class) (a n set) (bound x set))
			#"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u1) -> E. x (a = lm_one x /\ lz_repIn Y C J X u1 x)" (named '(!! lzArgsOne q1 q2 x q3 q4 q5)))
		(define ONE (pS (num 2) V NIL))
		(theorem F lzArgsTwo ((Y C H J X class) (a n set) (bound x y b c j u set))
			#"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u2) -> E. x E. y (a = lp_two x y /\ (lz_repIn Y C J X u1 x /\ lz_repIn Y C J X u2 y))"
			(map-ex '(x y) `(Lsyl (!! lzArgsTwoOf x y b c) ,(is refl `(mEqTrd (opsSym (La1i lzArgsTwoNum)) (opsSym ,(snd 'anr))) (fst 'anr)))
				`(iand anr (iand
					,(slot-at 'lzArgsOneNum (num 0) ONE (is 'anr refl `(La1i (ll_dropFirstAt ,(pS (num 2) V ONE)))))
					,(slot-at 'lzArgsTwoNum MS1 NIL (is 'anr refl `(La1i (ax_mp (iani pZeroNat (ll_dropFirstAt ,ONE)) (ll_dropNextAt ,V ,ONE ,(num 0) ,ONE)))))))))
		(theorem F pub lz_argsTwo ((Y C H J X class) (a n set) (bound x y set))
			#"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u2) -> E. x E. y (a = lp_two x y /\ (lz_repIn Y C J X u1 x /\ lz_repIn Y C J X u2 y))"
			(named '(!! lzArgsTwo q1 q2 x y q3 q4 q5 q6)))
		(define one-more (λ (p) `(ax_mp (iani pZeroNat ,p) (ll_dropNextAt ,V ,NIL ,(num 0) ,NIL))))
		(define one-long (one-more `(ll_dropFirstAt ,NIL)))
		(theorem F lzArgsOther ((a n set) (bound x y m t d v c j set))
			#"ll_drop a n lm_nil /\ (~ n = u1 /\ ~ n = u2) -> ~ E. x a = lm_one x /\ ~ E. x E. y a = lp_two x y"
			(let ((is-not (λ (no names num set long)
						`(mtd ,no (exp ,(uses names 'anr `(mEqTrd (opsSym (Lsyl (!! lzArgsNumber m t d v c j ,set) (iand ,(fst (up 2)) ,(is 'anr refl `(La1i ,long))))) (opsSym (La1i ,num)))))))))
				`(iand
					,(is-not '(Lsyl anl anr) '(x) 'lzArgsOneNum MS1 one-long)
					,(is-not '(Lsyl anr anr) '(x y) 'lzArgsTwoNum MS2
						`(ax_mp (iani (ax_mp pZeroNat pSuccNat) ,one-long) (ll_dropNextAt ,V ,ONE ,MS1 ,NIL))))))
		(theorem F pub lz_argsOther ((a n set) (bound x y set))
			#"ll_drop a n lm_nil /\ (~ n = u1 /\ ~ n = u2) -> ~ E. x a = lm_one x /\ ~ E. x E. y a = lp_two x y" (named '(!! lzArgsOther x y q1 q2 q3 q4 q5 q6)))
))
