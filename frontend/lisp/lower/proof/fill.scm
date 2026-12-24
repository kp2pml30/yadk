# The names of a map in the slots of a new object, one after the other
(define-library (frontend lisp lower proof fill)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof cells) set-slot-set)
		(prefix (only (frontend lisp lower proof cells) F) frontend/lisp/lower/proof/cells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fill"))
		(import-unit F frontend/lisp/lower/proof/cells:F)
		(define V 'xSetS)

		(def F lz_fillRow ((F2 A E I T class) (dummy n p x k q set)) wff
			(flat #"E. n ((T = pr n E /\ ~ E. p E. x (pr p x e. A /\ ~ paLT p n)) \/
				E. x E. k ((T = pr n (lz_setSlot F2 n (lz_free x) k) /\ A. q (pr n q e. A <-> q = x)) /\ pr (ms n) k e. I))"))
		(def F lz_fillRule ((F2 A E class) (dummy i y set)) class #"relationClass i y (lz_fillRow F2 A E i y)")
		(def F lz_fills ((F2 A E I J class)) wff #"sx_ind (lz_fillRule F2 A E) (pr I J)")
		(define able #"((pNat p /\ ~ p = mz) /\ paLT p R) /\ (paLT x N /\ E. z skv_is G (lz_free x) (pr yo_any z))")
		(define has #"E. z (skv_is G (lz_free x) (pr yo_any z) /\ skv_is S p z)")
		(def F lz_fillable ((A G N R class) (dummy p x z set)) wff (str "A. p A. x (pr p x e. A -> " able ")"))
		(def F lz_slotsPut ((A G S class) (dummy p x z set)) wff (str "A. p A. x (pr p x e. A -> " has ")"))
		(def F lz_fromSlots ((R D S T class) (dummy z set)) wff #"A. z (skv_is S mz z -> skv_is T mz z) /\ (lz_whole R u8 S D -> lz_whole R u8 T D)")
		# as `lz_slotsPut` for the slots below I
		(def F local lzPutTo ((A G S I class) (dummy p x z set)) wff (str "A. p A. x (pr p x e. A /\\ paLT p I -> " has ")"))

		# -- What the parts say of 1 slot
		(theorem F lzAbleE ((A G N R class) (bound p x z set)) (str "lz_fillable A G N R -> A. p A. x (pr p x e. A -> " able ")") 'Lid)
		(theorem F lzAbleRow ((A G N R class) (bound p x z set)) (str "lz_fillable A G N R /\\ pr p x e. A -> " able)
			'(Lmpd anr (Lsyl (Lsyl (!! eal x) (Lsyl (!! eal p) (!! lzAbleE p x z))) anl)))
		(theorem F lzPutToE ((A G S I class) (bound p x z set)) (str "lzPutTo A G S I -> A. p A. x (pr p x e. A /\\ paLT p I -> " has ")") 'Lid)
		(theorem F lzPutToI ((A G S I class) (bound p x z set)) (str "A. p A. x (pr p x e. A /\\ paLT p I -> " has ") -> lzPutTo A G S I") 'Lid)
		(theorem F lzPutI ((A G S class) (bound p x z set)) (str "A. p A. x (pr p x e. A -> " has ") -> lz_slotsPut A G S") 'Lid)
		(theorem F lzPutToRow ((A G S I class) (bound p x z set)) (str "lzPutTo A G S I /\\ (pr p x e. A /\\ paLT p I) -> " has)
			'(Lmpd anr (Lsyl (Lsyl (!! eal x) (Lsyl (!! eal p) (!! lzPutToE p x z))) anl)))

		# -- No slot is left
		(def F local lzDone ((A I class) (dummy p x set)) wff #"~ E. p E. x (pr p x e. A /\ ~ paLT p I)")
		(theorem F lzNoneLeft ((A I class) (bound p x set)) #"~ E. p E. x (pr p x e. A /\ ~ paLT p I) /\ pr p x e. A -> paLT p I"
			`(casesd (exp anr) (exp (sylc absurd ,(fst 'anl) (Lsyl (!! iex p) (Lsyl (!! iex x) (iand ,(snd 'anl) anr)))))))
		(theorem F lzDoneE ((A I class) (bound p x set)) #"lzDone A I -> ~ E. p E. x (pr p x e. A /\ ~ paLT p I)" 'Lid)
		(theorem F lzSlotsAllPut ((A G S I class) (bound p x z set)) #"lzPutTo A G S I /\ lzDone A I -> lz_slotsPut A G S"
			`(Lsyl (!! lzPutI p x z) (!! iald p (!! iald x (exp
				(Lsyl (!! lzPutToRow p x z) (iand ,(fst 'anl) (iand anr (Lsyl (!! lzNoneLeft p x) (iand (Lsyl (!! lzDoneE p x) ,(snd 'anl)) anr))))))))))

		# -- 1 slot more
		(theorem F lzLastSlot ((I class) (p set)) #"(pNat p /\ pNat I) /\ (paLT p (ms I) /\ ~ p = I) -> paLT p I"
			`(Lsyl lzLastOr (iand (iand ,(snd 'anl) ,(fst 'anl)) anr)))
		(def F local lzOnly ((A I Y class) (dummy x set)) wff #"A. x (pr I x e. A <-> x = Y)")
		(theorem F lzOnlyE ((A I Y class) (bound x set)) #"lzOnly A I Y -> A. x (pr I x e. A <-> x = Y)" 'Lid)
		(theorem F lzInMapC ((A P I X class)) #"P = I -> (pr P X e. A <-> pr I X e. A)" (proof (by congr)))
		(theorem F lzAbleC ((G N R class) (p q x y set) (bound z set)) (str "p = q /\\ x = y -> (" able #" <-> ((pNat q /\ ~ q = mz) /\ paLT q R) /\ (paLT y N /\ E. z skv_is G (lz_free y) (pr yo_any z)))")
			(proof (by congr)))
		(theorem F lzAbleAt ((A G N R class) (n y set) (bound p x z set))
			#"lz_fillable A G N R /\ lzOnly A n y -> ((pNat n /\ ~ n = mz) /\ paLT n R) /\ (paLT y N /\ E. z skv_is G (lz_free y) (pr yo_any z))"
			`(!! opsUse p (La1i ,V) (!! opsUse x (La1i ,V) (mpbid (Lsyl (!! lzAbleC z) (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! lzAbleRow p x z) (iand ,(fst (up 2))
				(mpbird (Lsyl lzInMapC ,(at 2 1)) (mpbird (Lsyl (!! eal x) (Lsyl (!! lzOnlyE x) ,(snd (up 2)))) ,(at 2 2)))))))))
		(theorem F lzHasHere ((G S P I X Y Z W class)) #"P = I /\ (X = Y /\ W = Z) -> (skv_is G (lz_free X) (pr yo_any W) /\ skv_is S P W <-> skv_is G (lz_free Y) (pr yo_any Z) /\ skv_is S I Z)"
			(proof (by congr)))
		(theorem F lzPutMore ((A G N R S class) (n y w set) (bound p x z set))
			#"((lzPutTo A G S n /\ pNat n) /\ lz_fillable A G N R) /\ (lzOnly A n y /\ skv_is G (lz_free y) (pr yo_any w)) -> lzPutTo A G (yb_set S n w) (ms n)"
			(let ((g (λ path (apply pth (cons (up 2) path)))))
				`(Lsyl (!! lzPutToI p x z) (!! iald p (!! iald x (exp (casesd
					(exp ,(put-as 'z V
						`(mpbird (Lsyl lzHasHere (iand ,(at 3 2) (iand
								(mpbid (Lsyl (!! eal x) (Lsyl (!! lzOnlyE x) ,(pth (up 3) 'anr 'anl))) (mpbid (Lsyl lzInMapC ,(at 3 2)) ,(fst (at 3 1)))) anr)))
							(iand ,(pth (up 3) 'anr 'anr) (La1i (ax_mp (iani ,V ,V) skv_here))))))
					(exp ,(map-ex '(z)
						`(Lsyl (!! lzPutToRow p x z) (iand ,(g 'anl 'anl 'anl) (iand ,(fst (at 2 1))
							(Lsyl lzLastSlot (iand (iand ,(pth `(Lsyl (!! lzAbleRow p x z) (iand ,(g 'anl 'anr) ,(fst (at 2 1)))) 'anl 'anl 'anl) ,(g 'anl 'anl 'anr))
								(iand ,(snd (at 2 1)) anr))))))
						`(iand ,(fst 'anr) (Lsyl skv_there (iand ,(at 3 2) ,(snd 'anr)))))))))))))
		(theorem F lzFromAll ((R D S class) (bound z set)) #"T. -> lz_fromSlots R D S S" '(iand (!! iald z (La1i Lid)) (La1i Lid)))
		(theorem F lzFromE ((R D S U class) (bound z set)) #"lz_fromSlots R D S U -> A. z (skv_is S mz z -> skv_is U mz z) /\ (lz_whole R u8 S D -> lz_whole R u8 U D)" 'Lid)
		(theorem F lzFromI ((R D S U class) (bound z set)) #"A. z (skv_is S mz z -> skv_is U mz z) /\ (lz_whole R u8 S D -> lz_whole R u8 U D) -> lz_fromSlots R D S U" 'Lid)
		(theorem F lzNotZero ((I class)) #"~ I = mz -> ~ mz = I" '(con3 Teqcom))
		(theorem F lzFromMore ((R D S U class) (n w set) (bound z set)) #"lz_fromSlots R D S U /\ ~ n = mz -> lz_fromSlots R D S (yb_set U n w)"
			(let ((from `(Lsyl (!! lzFromE z) anl)))
				`(Lsyl (!! lzFromI z) (iand
					(!! iald z (exp (Lsyl skv_there (iand (Lsyl lzNotZero ,(snd 'anl)) (Lmpd anr (Lsyl (Lsyl (!! eal z) ,(fst from)) anl))))))
					(exp (Lsyl (lz_wholeSet ,V ,V) (Lmpd anr (Lsyl ,(snd from) anl))))))))

		# -- The run
		# what holds before the slot J: the store U, the slots V and the environment E
		(def F local lzFillInv ((K G N R S D A U V E J class) (o set)) wff
			(flat #"((lz_making K U R V D o /\ lz_carries G E N) /\ (pNat J /\ ~ J = mz)) /\ (lzPutTo A G V J /\ lz_fromSlots R D S V)"))
		(theorem F lzFillInvC ((K G N R S D A U V W E J class) (o set)) #"V = W -> (lzFillInv K G N R S D A U V E J o <-> lzFillInv K G N R S D A U W E J o)" (proof (by congr)))
		# the body L runs well from the slot J on
		(define at-args "I T P X K M G N R S D A B")
		(def F local lzFillsAt ((I T P X K M G N R S D A B J L class) (o set) (dummy h s f set)) wff
			#"A. h A. s A. f (lzFillInv K G N R S D A h s f J o -> skr_run I T P X h M f L B)")
		(define for-all #"A. h A. s A. f (lzFillInv K G N R S D A h s f J o -> skr_run I T P X h M f L B)")
		(theorem F lzFillsAtI ((I T P X K M G N R S D A B J L class) (o set) (bound h s f set)) (str for-all " -> lzFillsAt " at-args " J L o") 'Lid)
		(theorem F lzFillsAtE ((I T P X K M G N R S D A B J L class) (o set) (bound h s f set)) (str "lzFillsAt " at-args " J L o -> " for-all) 'Lid)
		(theorem F lzFillsUse ((I T P X K M G N R S D A B J L W class) (o set) (bound h s f set) (hW #"xSet W"))
			(str "lzFillsAt " at-args " J L o /\\ lzFillInv K G N R S D A h W f J o -> skr_run I T P X h M f L B")
			`(!! opsUse s (La1i hW) (Lmpd (mpbird (Lsyl lzFillInvC anr) ,(snd 'anl))
				(Lsyl (Lsyl (!! eal f) (Lsyl (!! eal s) (Lsyl (!! eal h) (!! lzFillsAtE h s f)))) ,(fst 'anl)))))
		(theorem F lzFillsAtC ((I T P X K M G N R S D A B J L J2 L2 class) (o set)) (str "J = J2 /\\ L = L2 -> (lzFillsAt " at-args " J L o <-> lzFillsAt " at-args " J2 L2 o)")
			(proof (by congr)))

		(theorem F lzLessUnder ((X Y Z class)) #"(pNat X /\ (pNat Y /\ pNat Z)) /\ (paLT X Y /\ paLT Y Z) -> paLT X Z" (proof (by lia :cert ((1 1) (0 1)))))
		(define object (pS ANY (pS (num 1) V)))
		(theorem F lzFillsEnd ((Q wff) (I T P X K M G N R S D A B J E class) (o set) (bound h s f p x z set)
				(go #"Q /\ ((lz_making K h R s D o /\ lz_carries G f N) /\ (lz_slotsPut A G s /\ lz_fromSlots R D S s)) -> skr_run I T P X h M f E B"))
			(str "Q /\\ lzDone A J -> lzFillsAt " at-args " J E o")
			`(Lsyl (!! lzFillsAtI h s f) (!! iald h (!! iald s (!! iald f (exp
				(Lsyl go (iand (Lsyl anl anl) (iand ,(pth 'anr 'anl 'anl)
					(iand (Lsyl (!! lzSlotsAllPut p x z) (iand ,(pth 'anr 'anr 'anl) (Lsyl anr anl))) ,(pth 'anr 'anr 'anr)))))))))))
		(theorem F lzBitsUnder ((J R class)) #"(pNat J /\ pNat R) /\ (paLT J R /\ paLT R word_mod64) -> yb_bits u40 J"
			`(Lsyl skxBits (iand ,(fst 'anl) (Lsyl lzLessUnder (iand (iand ,(fst 'anl) (iand ,(snd 'anl) (La1i ,(bkM-nat (expt 2 64))))) anr)))))
		(theorem F lzSucNotZero ((J class)) #"pNat J -> ~ ms J = mz" 'pPeano1)
		(theorem F lzFillsNext ((Q wff) (I T P X K M G N R S D A B class) (n y k o set) (bound h s f h2 f2 s2 p x z z1 set) (hG #"xSet G") (hN #"xSet N")
				(is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ (pNat N /\ (pNat R /\ paLT R word_mod64))) /\ lz_fillable A G N R"))
			(str "Q /\\ (lzOnly A n y /\\ lzFillsAt " at-args " (ms n) k o) -> lzFillsAt " at-args " n (lz_setSlot (lz_free N) n (lz_free y) k) o")
			(let* ((st (λ (d . path) (apply pth `((Lsyl is (Lsyl anl ,(up d))) ,@path)))) (inv (λ (d . path) (apply pth (cons (at d 1) path))))
					(able-as (λ (v d . path) (apply pth `((Lsyl (!! lzAbleAt p x ,v) (iand ,(st d 'anr) ,(pth (up d) 'anr 'anl))) ,@path))))
					(able (λ (d . path) (apply able-as `(z1 ,d ,@path)))) (nat (λ (d) (st d 'anl 'anr 'anl))) (free-ok (λ (d) `(iand ,(nat d) (Lsyl lzFreeOk ,(nat d))))))
				`(Lsyl (!! lzFillsAtI h s f) (!! iald h (!! iald s (!! iald f (exp
					,(uses '(z) (able-as 'z 1 'anr 'anr)
					`(!! lz_slotRun h2 f2 ,V ldrAddSet ,V ldrAddSet ,V ,V
								(iand
									(iand (Lsyl (lzCarriesOne ,object) (iand ,(inv 2 'anl 'anl 'anr) ,(st 2 'anl 'anl))) ,(inv 2 'anl 'anl 'anl))
									(iand ,(free-ok 2)
										(iand (iand (Lsyl lzBitsUnder (iand (iand ,(inv 2 'anl 'anr 'anl) ,(st 2 'anl 'anr 'anr 'anl)) (iand ,(able 2 'anl 'anr) ,(st 2 'anl 'anr 'anr 'anr))))
												,(able 2 'anl 'anr))
											(iand (Lsyl (lzKeepsAt ,V ,(pS ANY V)) (iand (iand (Lsyl lzCarriesKeeps ,(inv 2 'anl 'anl 'anr)) ,(able 2 'anr 'anl)) anr))
												(Lsyl lzFreeNot (iand ,(free-ok 2) ,(able 2 'anr 'anl)))))))
								(Lsyl (!! lzFillsUse h2 s2 f2 (ax_mp (iani ,V (iani ,V ,V)) skvSetSet)) (iand ,(pth (up 3) 'anr 'anr)
									(iand
										(iand (iand ,(fst 'anr) (Lsyl lz_carriesTrans (iand ,(inv 3 'anl 'anl 'anr) ,(snd 'anr))))
											(iand (Lsyl pSuccNat ,(inv 3 'anl 'anr 'anl)) (Lsyl lzSucNotZero ,(inv 3 'anl 'anr 'anl))))
										(iand
											(Lsyl (!! lzPutMore p x z1) (iand (iand (iand ,(inv 3 'anr 'anl) ,(inv 3 'anl 'anr 'anl)) ,(st 3 'anr)) (iand ,(pth (up 3) 'anr 'anl) ,(at 3 2))))
											(Lsyl (!! lzFromMore z1) (iand ,(inv 3 'anr 'anr) ,(inv 3 'anl 'anr 'anr))))))))))))))))

		# -- The induction over the body
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(theorem F lzFillMember ((P X class) (i set) (bound z set) (hx #"xSet X")) #"A. z (z es. i -> z ec. P) /\ X e. i -> X e. P"
			`(!! opsUse x1 (La1i hx)
				(sylc xElL anr (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(fst 'anl) (Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL (opsSym anr) ,(snd 'anl)))))))))
		(theorem F lzFillRowC ((F2 A E class) (i j y x set)) #"i = j /\ y = x -> (lz_fillRow F2 A E i y <-> lz_fillRow F2 A E j x)" (proof (by congr)))
		(theorem F lzFillEdge ((F2 A E class) (i y set)) #"iterEdge i y (lz_fillRule F2 A E) <-> lz_fillRow F2 A E i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lzFillRowC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define step-text #"E. x E. k ((T = pr J (lz_setSlot F2 J (lz_free x) k) /\ lzOnly A J x) /\ pr (ms J) k e. I)")
		(def F local lzFillStep ((F2 A I T J class) (dummy x k set)) wff step-text)
		(theorem F lzFillStepE ((F2 A I T J class) (bound x k set)) (str "lzFillStep F2 A I T J -> " step-text) 'Lid)
		(theorem F lzFillRowE ((F2 A E I T class) (bound n set)) #"lz_fillRow F2 A E I T -> E. n ((T = pr n E /\ lzDone A n) \/ lzFillStep F2 A I T n)" 'Lid)
		(define goal-args (str "Q " at-args))
		(define goal-text (str "A. n A. l (U = pr n l -> Q -> lzFillsAt " at-args " n l o)"))
		(def F local lzFillGoal ((Q wff) (I T P X K M G N R S D A B U class) (o set) (dummy n l set)) wff goal-text)
		(theorem F lzFillGoalC ((Q wff) (I T P X K M G N R S D A B U W class) (o set)) (str "U = W -> (lzFillGoal " goal-args " U o <-> lzFillGoal " goal-args " W o)")
			(proof (by congr)))
		(theorem F lzFillGoalI ((Q wff) (I T P X K M G N R S D A B U class) (o set) (bound n l set)) (str goal-text " -> lzFillGoal " goal-args " U o") 'Lid)
		(theorem F lzFillGoalE ((Q wff) (I T P X K M G N R S D A B U class) (o set) (bound n l set)) (str "lzFillGoal " goal-args " U o -> " goal-text) 'Lid)
		(define goals (str "{t | lzFillGoal " goal-args " t o}"))
		(theorem F lzFillGoalOf ((Q wff) (I T P X K M G N R S D A B J L class) (o set) (bound n l t v set) (hJ #"xSet J") (hL #"xSet L"))
			(str "pr J L e. " goals " /\\ Q -> lzFillsAt " at-args " J L o")
			`(!! opsUse n (La1i hJ) (!! opsUse l (La1i hL)
				(mpbid (Lsyl lzFillsAtC (iand ,(at 2 1) ,(at 2 2)))
					(Lmpd ,(snd (up 2)) (Lmpd (opsSym ,(cong2 (at 2 1) (at 2 2)))
						(Lsyl (!! eal l) (Lsyl (!! eal n) (Lsyl (!! lzFillGoalE n l) (Lsyl (!! sx_abE t v lzFillGoalC) ,(fst (up 2))))))))))))
		(define slot-set (set-slot-set 'ldrAddSet V 'ldrAddSet V))
		(theorem F lzFillInduct ((Q wff) (I T P X K M G N R S D A B E U class) (o set) (bound h s f h2 f2 s2 p x z z1 n l k t v i y n1 set)
				(hG #"xSet G") (hN #"xSet N") (hE #"xSet E") (is #"Q -> (skv_is G u1 (pr yo_any (yo_ofObj o)) /\ (pNat N /\ (pNat R /\ paLT R word_mod64))) /\ lz_fillable A G N R")
				(go #"Q /\ ((lz_making K h R s D o /\ lz_carries G f N) /\ (lz_slotsPut A G s /\ lz_fromSlots R D S s)) -> skr_run I T P X h M f E B"))
			(str "sx_ind (lz_fillRule (lz_free N) A E) U -> U e. " goals)
			(let ((at-goal (λ (d set eq p) `(mpbid (Lsyl lzFillsAtC (xInjD ,V ,set ,V ,V (mEqTrd (opsSym ,eq) ,(at d 1)))) ,p))) (next '(ax_mp xSetS skvSucSet)))
				`(!! sx_indInd2 i y z (exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta t lzFillGoalC))) (Lsyl (!! lzFillGoalI n l) (!! iald n (!! iald l (exp (exp
					,(uses '(n1) `(Lsyl (!! lzFillRowE n1) (Lsyl (bi1i lzFillEdge) ,(snd (up 2))))
						(el2 'anr
							`(exp ,(at-goal 4 'hE (fst 'anr) `(Lsyl (!! lzFillsEnd h s f p x z go) (iand ,(at 4 2) ,(snd 'anr)))))
							`(exp ,(uses '(x k) '(Lsyl (!! lzFillStepE x k) anr)
								(at-goal 5 slot-set (fst (fst 'anr))
									`(Lsyl (!! lzFillsNext h s f h2 f2 s2 p x1 z z1 hG hN is) (iand ,(at 5 2) (iand ,(snd (fst 'anr))
										(Lsyl (!! lzFillGoalOf n l t v ,next ,V)
											(iand (Lsyl (!! lzFillMember z ,(pS next V)) (iand ,(fst (up 5)) ,(snd 'anr))) ,(at 5 2)))))))))))))))))))))

		# -- From slot 1 on
		(theorem F lzFirstBelow ((P class)) #"pNat P /\ paLT P u1 -> paLT P (ms mz)" (proof (by lia :cert ((0 1)))))
		(theorem F lzFirstSlot ((p set)) #"(pNat p /\ ~ p = mz) /\ paLT p u1 -> paLT p mz"
			`(Lsyl lzLastSlot (iand (iand ,(fst 'anl) (La1i ,(bkM-nat 0))) (iand (Lsyl lzFirstBelow (iand ,(fst 'anl) anr)) ,(snd 'anl)))))
		(theorem F lzPutToNone ((A G N R S class) (bound p x z set)) #"lz_fillable A G N R -> lzPutTo A G S u1"
			`(Lsyl (!! lzPutToI p x z) (!! iald p (!! iald x (exp ,(note `(Lsyl (!! lzAbleRow p x z) (iand anl ,(fst 'anr)))
				`(sylc absurd (Lsyl ordZeroLeast ,(pth 'anr 'anl 'anl 'anl)) (Lsyl lzFirstSlot (iand ,(pth 'anr 'anl 'anl) ,(snd (at 2 1)))))))))))
		(theorem F lzFillInvAt ((K G N R S D A U V W E E2 J class) (o set)) #"U = W /\ E = E2 -> (lzFillInv K G N R S D A U V E J o <-> lzFillInv K G N R S D A W V E2 J o)" (proof (by congr)))
		(theorem F lzFillStart ((I T P X H H2 M G G2 J B class)) #"H = H2 /\ G = G2 -> (skr_run I T P X H M G J B <-> skr_run I T P X H2 M G2 J B)" (proof (by congr)))
		(theorem F pub lz_fillRun ((Q wff) (I T P X K H M G N R S D A E J B class) (o set) (bound h s f set) (hG #"xSet G") (hN #"xSet N") (hS #"xSet S")
				(hE #"xSet E") (hJ #"xSet J")
				(is #"Q -> ((skv_is G u1 (pr yo_any (yo_ofObj o)) /\ lz_making K H R S D o) /\ (pNat N /\ (pNat R /\ paLT R word_mod64))) /\ (lz_fillable A G N R /\ lz_fills (lz_free N) A E u1 J)")
				(go #"Q /\ ((lz_making K h R s D o /\ lz_carries G f N) /\ (lz_slotsPut A G s /\ lz_fromSlots R D S s)) -> skr_run I T P X h M f E B"))
			#"Q -> skr_run I T P X H M G J B"
			(let ((b (λ (d . path) (apply pth `((Lsyl is ,(up d)) ,@path)))))
				`(skr_sets (!! opsUse h ,(fst 'anr) (!! opsUse f (La1i hG)
					(mpbid (Lsyl lzFillStart (iand ,(at 3 2) ,(at 3 3)))
						(Lsyl (!! lzFillsUse h s f hS) (iand
							(Lsyl (!! lzFillGoalOf n1 l1 t1 v1 ,(num 1) hJ) (iand
								(Lsyl (!! lzFillInduct h s f h2 f2 s2 p1 x1 z1 z2 n1 l1 k1 t1 v1 i1 y1 n2 hG hN hE
									(iand (iand ,(pth 'is 'anl 'anl 'anl) ,(pth 'is 'anl 'anr)) ,(pth 'is 'anr 'anl)) go) ,(b 3 'anr 'anr))
								,(up 3)))
							(mpbird (Lsyl lzFillInvAt (iand ,(at 3 2) ,(at 3 3))) (iand
								(iand (iand ,(b 3 'anl 'anl 'anr) (La1i (ax_mp (iani lz_keepsAll (iani (!! ax_gen v1 Lid) (!! ax_gen v1 Lid))) (!! lzCarriesI v1)))) (La1i (iani ,(bkM-nat 1) ,(ne 1 0))))
								(iand (Lsyl (!! lzPutToNone p1 x1 z1) ,(b 3 'anr 'anl)) (Lsyl (!! lzFromAll z1) (La1i tru)))))))))))))
		))
