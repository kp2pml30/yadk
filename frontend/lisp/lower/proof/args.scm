# The frame of arguments that a primitive gets: the store with it is in order, and has an object for each argument
(define-library (frontend lisp lower proof args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof callees) F) frontend/lisp/lower/proof/callees:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/args"))
		(import-unit F frontend/lisp/lower/proof/callees:F)
		(define V 'xSetS)
		(define NIL (pS (num 0) (num 0)))
		(define ONE (pS (num 2) V NIL))

		# -- The store

		(define opened (flat #"(X = yo_ofObj o /\ (lz_newIn H J o /\ pNat o)) /\ ((skv_obj J o (ms (ms n)) u8 s d /\ (lz_storeOnce J /\ lz_storeOk J)) /\
			(((paLT n u8000000 /\ mem_raw_loadRel d mz u8 (lz_isArgs n)) /\ ll_drop A n lm_nil) /\ lz_argsIn Y C H s A))"))
		(theorem F lzArgsE ((Y C H J X A class) (bound o s d n set)) (str "lz_newArgs Y C H J X A -> E. o E. s E. d E. n (" opened ")") 'Lid)
		(theorem F lzArgsWorld ((U Y C L H M Z J X A class) (bound o s d n set)) #"lz_world U Y C L H M Z /\ lz_newArgs Y C H J X A -> lz_world U Y C L J M Z /\ lz_grows H J"
			(uses '(o s d n) '(Lsyl (!! lzArgsE o s d n) anr)
				(note `(Lsyl lzGrowsNew ,(pth 'anr 'anl 'anr 'anl))
					`(iand (Lsyl lz_worldKeep (iand (iand ,(fst (up 2)) anr) ,(pth (at 2 1) 'anr 'anl 'anr))) anr))))
		(theorem F pub lz_argsWorld ((U Y C L H M Z J X A class))
			#"lz_world U Y C L H M Z /\ lz_newArgs Y C H J X A -> lz_world U Y C L J M Z /\ lz_grows H J" (named 'lzArgsWorld))

		# -- An argument

		(theorem F lzFrameArg ((Y C H S I T class) (a w set) (bound x i v t s set) (hI #"xSet I") (hT #"xSet T"))
			#"lz_argsIn Y C H S a /\ ll_drop a I (lm_pair w T) -> E. x (pr (ms I) x e. S /\ lz_rep Y C H x w)"
			`(!! opsUse s (La1i hT) (Lmpd (mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl (Lsyl ltkPairC (iand ,refl anr))))) ,(snd 'anl)) (Lsyl (!! lzArgAt x i v t hI) ,(fst 'anl)))))
		(theorem F lzFrameSlotI ((J X P Z class) (bound o r b s d set))
			#"E. o E. r E. b E. s E. d ((X = yo_ofObj o /\ yo_has J o yo_refKind r b s d) /\ (paLT P r /\ pr P Z e. s)) -> lz_slot J X P Z" 'Lid)
		(theorem F lzFrameSlotC ((S I P class) (x set)) #"I = P -> (pr I x e. S <-> pr P x e. S)" (proof (by congr)))
		(theorem F lzFrameMsC ((N K class)) #"N = K -> ms (ms N) = ms (ms K)" (proof (by congr)))
		# the slot P of the frame, from the rest of the arguments at I
		(theorem F lzFrameHas ((Y C H J X I P K T class) (a n w set) (bound o s d m x i v t u set) (hI #"xSet I") (hT #"xSet T"))
			#"((lz_newArgs Y C H J X a /\ ll_drop a n lm_nil) /\ (ms I = P /\ (n = K /\ paLT P (ms (ms K))))) /\ ll_drop a I (lm_pair w T) -> lz_repIn Y C J X P w"
			(uses '(o s d m) `(Lsyl (!! lzArgsE o s d m) ,(pth 'anl 'anl 'anl))
				(let ((old (λ (d . path) (apply pth (cons (up d) path)))))
					(note `(mEqTrd (Lsyl (!! lzTakesOnce o s i) (iand ,(pth 'anr 'anr 'anr 'anl 'anr) ,(old 1 'anl 'anl 'anr))) ,(old 1 'anl 'anr 'anr 'anl))
						(map-ex '(x) `(Lsyl (!! lzFrameArg x i v t u hI hT) (iand ,(pth (at 2 1) 'anr 'anr 'anr) ,(snd (up 2))))
							`(iand
								(mpbird (Lsyl lzSlotC (iand ,refl (iand ,(pth (at 3 1) 'anl 'anl) (iand ,refl ,refl))))
									(Lsyl lz_objectHas (iand ,(pth (at 3 1) 'anr 'anl 'anl) (iand
										(mpbird (Lsyl ordLtCongR (Lsyl lzFrameMsC ,(at 3 2))) ,(old 3 'anl 'anr 'anr 'anr))
										(mpbid (Lsyl lzFrameSlotC ,(old 3 'anl 'anr 'anl)) ,(fst 'anr))))))
								(Lmpd ,(snd 'anr) (Lsyl lz_repKeep (Lsyl lzGrowsNew ,(pth (at 3 1) 'anl 'anr 'anl))))))))))

		# -- 1 argument, 2, or another number of them

		(theorem F lzOneNum () #"u1 = ms mz" (proof (by lia)))
		(theorem F lzTwoNum () #"u2 = ms (ms mz)" (proof (by lia)))
		(theorem F lzFrameFirst () #"ms mz = u1 /\ (paLT u1 (ms (ms u1)) /\ paLT u1 (ms (ms u2)))" (proof (by lia)))
		(theorem F lzFrameNext () #"ms (ms mz) = u2 /\ paLT u2 (ms (ms u2))" (proof (by lia)))
		(define MS1 `(ax_mp ,(num 0) skvSucSet))
		(theorem F lzNatOne () #"pNat (ms mz)" '(ax_mp pZeroNat pSuccNat))
		(define (is a n p) `(mpbird (Lsyl ldrDropC (iand ,a (iand ,n ,refl))) ,p))
		(theorem F lzArgsOneOf ((a set) (bound x b set)) #"ll_drop a (ms mz) lm_nil -> E. x a = lm_one x"
			(map-ex '(x) `(Lsyl (!! ldrRestE x b) (Lsyl (ltkRestOfAt ,V ,(num 0) ,NIL) (iand (La1i pZeroNat) Lid)))
				`(Lsyl (!! eex b (mEqTrd anl (Lsyl ltkPairC (iand ,refl (opsSym (Lsyl (ltkZeroAt ,V ,NIL) anr)))))) anr)))
		(theorem F lzArgsTwoOf ((a set) (bound x y b c set)) #"ll_drop a (ms (ms mz)) lm_nil -> E. x E. y a = lp_two x y"
			(map-ex '(x) `(Lsyl (!! ldrRestE x b) (Lsyl (ltkRestOfAt ,V ,MS1 ,NIL) (iand (La1i lzNatOne) Lid)))
				`(Lsyl (!! eex b ,(map-ex '(y) '(Lsyl (!! lzArgsOneOf y c) anr) `(mEqTrd ,(fst 'anl) (Lsyl ltkPairC (iand ,refl anr))))) anr)))
		# from the length N and `n = K`, where N1 proves K = N, the rest without the first N
		(define (long num) (is refl `(mEqTrd (opsSym (La1i ,num)) (opsSym ,(snd 'anr))) (fst 'anr)))
		(define (first-of t) `(La1i (ll_dropFirstAt ,(pS (num 2) V t))))
		# the slot from the rest at I with the numbers NUMS, by DROP
		(define (slot-of i t nums drop)
			`(Lsyl (!! lzFrameHas o s d m x1 i v t u ,i ,t) (iand (iand (iand ,(fst (up 1)) ,(fst (snd (up 1)))) (iand ,(car nums) (iand ,(snd (snd (up 1))) ,(cadr nums)))) ,drop)))
		(define first-nums `(La1i (anli lzFrameFirst)))
		(define one-text #"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u1) -> E. x (a = lm_one x /\ lz_repIn Y C J X u1 x)")
		(theorem F lzFrameOne ((Y C H J X class) (a n set) (bound x b o s d m x1 i v t u set)) one-text
			(map-ex '(x) `(Lsyl (!! lzArgsOneOf x b) ,(long 'lzOneNum))
				`(iand anr ,(slot-of (num 0) NIL (list first-nums '(La1i (anli (anri lzFrameFirst)))) (is 'anr refl (first-of NIL))))))
		(theorem F pub lz_argsOne ((Y C H J X class) (a n set) (bound x set)) one-text (named '(!! lzFrameOne x)))
		(define two-text #"lz_newArgs Y C H J X a /\ (ll_drop a n lm_nil /\ n = u2) -> E. x E. y (a = lp_two x y /\ (lz_repIn Y C J X u1 x /\ lz_repIn Y C J X u2 y))")
		(theorem F lzFrameTwo ((Y C H J X class) (a n set) (bound x y b c o s d m x1 i v t u set)) two-text
			(map-ex '(x y) `(Lsyl (!! lzArgsTwoOf x y b c) ,(long 'lzTwoNum))
				`(iand anr (iand
					,(slot-of (num 0) ONE (list first-nums '(La1i (anri (anri lzFrameFirst)))) (is 'anr refl (first-of ONE)))
					,(slot-of MS1 NIL '((La1i (anli lzFrameNext)) (La1i (anri lzFrameNext)))
						(is 'anr refl `(La1i (ax_mp (iani pZeroNat (ll_dropFirstAt ,ONE)) (ll_dropNextAt ,V ,ONE ,(num 0) ,ONE)))))))))
		(theorem F pub lz_argsTwo ((Y C H J X class) (a n set) (bound x y set)) two-text (named '(!! lzFrameTwo x y)))
		(define one-long `(ax_mp (iani pZeroNat (ll_dropFirstAt ,NIL)) (ll_dropNextAt ,V ,NIL ,(num 0) ,NIL)))
		(define two-long `(ax_mp (iani lzNatOne ,one-long) (ll_dropNextAt ,V ,ONE ,MS1 ,NIL)))
		(theorem F lzArgsLong ((a n set) (N class) (bound m d c u set) (hN #"xSet N")) #"ll_drop a n lm_nil /\ ll_drop a N lm_nil -> n = N"
			`(!! opsUse m (La1i hN) (mEqTrd (Lsyl (!! lzTakesOnce d c u) (iand ,(fst 'anl) (mpbird (Lsyl ldrDropC (iand ,refl (iand anr ,refl))) ,(snd 'anl)))) anr)))
		(define other-text #"ll_drop a n lm_nil /\ (~ n = u1 /\ ~ n = u2) -> ~ E. x a = lm_one x /\ ~ E. x E. y a = lp_two x y")
		(theorem F lzArgsOther ((a n set) (bound x y m d c u set)) other-text
			(let ((is-not (λ (no num set all)
						`(mtd ,no (exp (mEqTrd (Lsyl (!! lzArgsLong m d c u ,set) (iand ,(fst 'anl) (Lsyl ,all anr))) (opsSym (La1i ,num))))))))
				`(iand ,(is-not (pth 'anr 'anl) 'lzOneNum MS1 `(!! eex x ,(is 'Lid refl `(La1i ,one-long))))
					,(is-not (pth 'anr 'anr) 'lzTwoNum `(ax_mp ,MS1 skvSucSet) `(!! eex x (!! eex y ,(is 'Lid refl `(La1i ,two-long))))))))
		(theorem F pub lz_argsOther ((a n set) (bound x y set)) other-text (named '(!! lzArgsOther x y)))
))
