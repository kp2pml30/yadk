# A call: the cut, then the word and the names of the arguments, and the jump to `apply`
(define-library (frontend lisp lower proof argnames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY from1 types-are)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof ends) F) frontend/lisp/lower/proof/ends:)
		(prefix (only (frontend lisp lower proof saved) F) frontend/lisp/lower/proof/saved:)
		(prefix (only (frontend lisp lower proof arglist) F) frontend/lisp/lower/proof/arglist:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/argnames"))
		(import-unit F frontend/lisp/lower/proof/ends:F)
		(import-unit F frontend/lisp/lower/proof/saved:F)
		(import-unit F frontend/lisp/lower/proof/arglist:F)
		(define V 'xSetS)

		(def F lz_argRow ((A R I T class) (dummy n x l q set)) wff
			(flat #"E. n ((T = pr n mz /\ n = R) \/
				E. x E. l ((T = pr n (pr x l) /\ A. q (pr n q e. A <-> q = x)) /\ pr (ms n) l e. I))"))
		(def F lz_argRule ((A R class) (dummy i y set)) class #"relationClass i y (lz_argRow A R i y)")
		(def F lz_argNames ((A R J L class)) wff #"sx_ind (lz_argRule A R) (pr J L)")
		(def F lz_callArgs ((A L N class) (dummy p x set)) wff
			(flat #"(pNat N /\ paLT N u8000000) /\
				(A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p (ms N)) /\ lz_argNames A (ms N) u1 L)"))

		# -- What the map says of a list from J on
		(define len-text #"E. k E. c ((ll_drop B k c /\ c = lm_nil) /\ (pNat k /\ pAdd J k = R))")
		(define vals-text #"A. i A. c A. v A. t (ll_drop B i c /\ c = lm_pair v t -> E. x (pr (pAdd J i) x e. A /\ yb_at D x ll_value v))")
		(define have-text #"A. p A. x (pr p x e. A /\ ((pNat p /\ paLT p R) /\ ~ paLT p J) -> E. v yb_at D x ll_value v)")
		(def F local lzLen ((R J B class) (dummy k c set)) wff len-text)
		(def F local lzVals ((D A J B class) (dummy i c v t x set)) wff vals-text)
		(def F local lzHave ((D A R J class) (dummy p x v set)) wff have-text)
		(theorem F lzLenI ((R J B class) (bound k c set)) (str len-text " -> lzLen R J B") 'Lid)
		(theorem F lzLenE ((R J B class) (bound k c set)) (str "lzLen R J B -> " len-text) 'Lid)
		(theorem F lzValsI ((D A J B class) (bound i c v t x set)) (str vals-text " -> lzVals D A J B") 'Lid)
		(theorem F lzValsE ((D A J B class) (bound i c v t x set)) (str "lzVals D A J B -> " vals-text) 'Lid)
		(theorem F lzHaveI ((D A R J class) (bound p x v set)) (str have-text " -> lzHave D A R J") 'Lid)
		(theorem F lzHaveE ((D A R J class) (bound p x v set)) (str "lzHave D A R J -> " have-text) 'Lid)

		(theorem F lzValsUse ((D A J B class) (bound i c v t x set)) #"lzVals D A J B -> ll_drop B i c /\ c = lm_pair v t -> E. x (pr (pAdd J i) x e. A /\ yb_at D x ll_value v)"
			`(Lsyl (!! eal t) (Lsyl (!! eal v) (Lsyl (!! eal c) (Lsyl (!! eal i) (!! lzValsE i c v t x))))))
		(theorem F lzValsC ((D A J B I K class) (c v t set) (bound x set))
			(flat #"I = K -> ((ll_drop B I c /\ c = lm_pair v t -> E. x (pr (pAdd J I) x e. A /\ yb_at D x ll_value v)) <->
				(ll_drop B K c /\ c = lm_pair v t -> E. x (pr (pAdd J K) x e. A /\ yb_at D x ll_value v)))") (proof (by congr)))
		(theorem F lzValsAt ((D A J B class) (j set) (bound i c v t x set)) #"lzVals D A J B -> ll_drop B j c /\ c = lm_pair v t -> E. x (pr (pAdd J j) x e. A /\ yb_at D x ll_value v)"
			`(!! opsUse i (La1i ,V) (mpbid (Lsyl (!! lzValsC x) anr) (Lsyl (!! lzValsUse i c v t x) anl))))
		(theorem F lzHaveUse ((D A R J class) (bound p x v set)) #"lzHave D A R J -> pr p x e. A /\ ((pNat p /\ paLT p R) /\ ~ paLT p J) -> E. v yb_at D x ll_value v"
			`(Lsyl (!! eal x) (Lsyl (!! eal p) (!! lzHaveE p x v))))
		(theorem F lzArgNatSame ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))

		# -- A list without its first I that is not empty
		(def F local lzDropTo ((B I C W V class) (dummy j set)) wff #"(I = mz /\ V = W) \/ E. j ((pNat j /\ I = ms j) /\ ll_drop B j C)")
		(theorem F lzDropToI ((B I C W V class) (bound j set)) #"(I = mz /\ V = W) \/ E. j ((pNat j /\ I = ms j) /\ ll_drop B j C) -> lzDropTo B I C W V" 'Lid)
		(theorem F lzDropToE ((B I C W V class) (bound j set)) #"lzDropTo B I C W V -> (I = mz /\ V = W) \/ E. j ((pNat j /\ I = ms j) /\ ll_drop B j C)" 'Lid)
		(theorem F lzLastE ((A N T class) (bound v b j set))
			#"ldrLast A N T -> (N = mz /\ T = A) \/ E. v E. b E. j ((ll_drop b j T /\ pNat j) /\ (A = lm_pair v b /\ N = pAdd j u1))" 'Lid)
		(theorem F lzPairSame ((A B C D class) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C") (hD #"xSet D")) #"lm_pair A B = lm_pair C D -> A = C /\ B = D"
			`(xInjD hA hB hC hD ,(snd `(xInjD ,(num 2) (xSetP hA hB) ,(num 2) (xSetP hC hD) Lid))))
		(theorem F lzNilNot ((c v t set)) #"c = lm_nil /\ c = lm_pair v t -> mz = u1" (proof (by decide)))
		(define (no-nil p q) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzNilNot (iand ,p ,q))))
		(define same-pair '(lzPairSame xSetS xSetS xSetS xSetS))
		(theorem F lzDropPair ((a i c w b v t set) (bound v1 b1 j1 set)) #"a = lm_pair w b /\ (ll_drop a i c /\ c = lm_pair v t) -> lzDropTo b i c w v"
			(split-ex `(Lsyl (!! lzLastE v1 b1 j1) (Lsyl (ldrLastOf ,V) ,(fst 'anr)))
				`(Lsyl (!! lzDropToI j1) (orld (iand ,(fst 'anr) ,(fst `(Lsyl ,same-pair (mEqTrd (opsSym ,(snd (snd 'anl))) (mEqTrd ,(snd 'anr) ,(fst 'anl))))))))
				'(v1 b1 j1) `(Lsyl (!! lzDropToI j1) (orrd ,(ex '(j1) `(iand
					(iand ,(snd (fst 'anr)) (mEqTrd ,(snd (snd 'anr)) (opsSym (Lsyl lzOneMore ,(snd (fst 'anr))))))
					(mpbid (Lsyl ldrDropC (iand ,(snd `(Lsyl ,same-pair (mEqTrd (opsSym ,(fst (snd 'anr))) ,(fst 'anl)))) (iand ,refl ,refl))) ,(fst (fst 'anr)))))))))

		# -- The end of the list
		(theorem F lzAddNone ((J class)) #"pNat J -> pAdd J mz = J" (proof (by lia)))
		(theorem F lzAddNext ((J K class)) #"pNat J /\ pNat K -> pAdd J (ms K) = pAdd (ms J) K" (proof (by lia)))
		(theorem F lzAddC ((J K I class)) #"K = I -> pAdd J K = pAdd J I" (proof (by congr)))
		(theorem F lzInMapAt ((A P I X class)) #"P = I -> (pr P X e. A <-> pr I X e. A)" (proof (by congr)))
		(theorem F lzLenEnd ((R class) (n a set) (bound k c set)) #"(pNat n /\ n = R) /\ a = lm_nil -> lzLen R n a"
			`(Lsyl (!! lzLenI k c) ,(put-as 'k (num 0) (put-as 'c V `(iand
				(iand (mpbird (Lsyl ldrDropC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) (La1i ll_dropAll)) (mEqTrd ,(at 2 2) ,(snd (up 2))))
				(iand (mpbird (Lsyl lzArgNatSame ,(at 2 1)) (La1i ,(bkM-nat 0)))
					(mEqTrd (Lsyl lzAddC ,(at 2 1)) (mEqTrd (Lsyl lzAddNone ,(fst (fst (up 2)))) ,(snd (fst (up 2)))))))))))
		(theorem F lzValsEnd ((D A class) (n a set) (bound i c v t x set)) #"a = lm_nil -> lzVals D A n a"
			`(Lsyl (!! lzValsI i c v t x) (!! iald i (!! iald c (!! iald v (!! iald t (exp
				,(split-ex `(Lsyl (!! lzLastE v1 b1 j1) (Lsyl (ldrLastOf ,V) ,(fst 'anr)))
					(no-nil `(mEqTrd ,(snd 'anr) ,(fst 'anl)) (snd (snd 'anl)))
					'(v1 b1 j1) (no-nil (up 2) (fst (snd 'anr)))))))))))
		(theorem F lzHaveEnd ((D A R class) (n set) (bound p x v set)) #"n = R -> lzHave D A R n"
			`(Lsyl (!! lzHaveI p x v) (!! iald p (!! iald x (exp (sylc absurd ,(snd (snd 'anr)) (mpbird (Lsyl ordLtCongR anl) ,(snd (fst (snd 'anr))))))))))

		# -- 1 name more
		(def F local lzHas1 ((A J Y class) (dummy q set)) wff #"A. q (pr J q e. A <-> q = Y)")
		(theorem F lzHas1E ((A J Y class) (bound q set)) #"lzHas1 A J Y -> A. q (pr J q e. A <-> q = Y)" (quote Lid))
		(theorem F lzHas1C ((A J X Y Z class)) #"X = Z -> ((pr J X e. A <-> X = Y) <-> (pr J Z e. A <-> Z = Y))" (proof (by congr)))
		(theorem F lzHas1At ((A J class) (y x set) (bound q set)) #"lzHas1 A J y -> (pr J x e. A <-> x = y)"
			`(!! opsUse q (La1i ,V) (mpbid (Lsyl lzHas1C anr) (Lsyl (!! eal q) (Lsyl (!! lzHas1E q) anl)))))
		(theorem F lzLenMore ((R class) (n a w b set) (bound k c k1 set)) #"(pNat n /\ a = lm_pair w b) /\ lzLen R (ms n) b -> lzLen R n a"
			(uses (quote (k c)) `(Lsyl (!! lzLenE k c) anr)
				`(Lsyl (!! lzLenI k1 c) ,(put-as 'k1 '(ax_mp xSetS skvSucSet) (ex '(c) `(iand
					(iand (mpbird (Lsyl ldrDropC (iand ,(snd (fst (up 2))) (iand anr ,refl))) (Lsyl ll_dropCons ,(fst (fst (at 2 1))))) ,(snd (fst (at 2 1))))
					(iand (mpbird (Lsyl lzArgNatSame anr) (Lsyl pSuccNat ,(fst (snd (at 2 1)))))
						(mEqTrd (Lsyl lzAddC anr) (mEqTrd (Lsyl lzAddNext (iand ,(fst (fst (up 2))) ,(fst (snd (at 2 1))))) ,(snd (snd (at 2 1))))))))))))
		(theorem F lzValsMore ((D A class) (n a y w b set) (bound i c v t x j q v1 b1 j1 set))
			#"((pNat n /\ a = lm_pair w b) /\ (lzHas1 A n y /\ yb_at D y ll_value w)) /\ lzVals D A (ms n) b -> lzVals D A n a"
			`(Lsyl (!! lzValsI i c v t x) (!! iald i (!! iald c (!! iald v (!! iald t (exp
				,(split-ex `(Lsyl (!! lzDropToE j) (Lsyl (!! lzDropPair v1 b1 j1) (iand ,(snd (fst (fst 'anl))) anr)))
					(put-as 'x V `(iand
						(mpbird (Lsyl lzInMapAt (mEqTrd (Lsyl lzAddC ,(fst (at 3 2))) (Lsyl lzAddNone ,(fst (fst (fst (up 3)))))))
							(mpbird (Lsyl (!! lzHas1At q) ,(fst (snd (fst (up 3))))) anr))
						(mpbird (Lsyl lzArglistC (iand ,refl (iand anr (iand ,refl ,(snd (at 3 2)))))) ,(snd (snd (fst (up 3)))))))
					'(j) (map-ex '(x)
						`(Lmpd (iand ,(snd 'anr) ,(snd (at 2 1))) (Lsyl (!! lzValsAt i c v t x) ,(snd (up 2))))
						`(iand (mpbird (Lsyl lzInMapAt (mEqTrd (Lsyl lzAddC ,(snd (fst (at 3 2)))) (Lsyl lzAddNext (iand ,(fst (fst (fst (up 3)))) ,(fst (fst (at 3 2))))))) ,(fst 'anr))
							,(snd 'anr)))))))))))
		(theorem F lzHaveMore ((D A R class) (n y w set) (bound p x v q set))
			#"(pNat n /\ (lzHas1 A n y /\ yb_at D y ll_value w)) /\ lzHave D A R (ms n) -> lzHave D A R n"
			`(Lsyl (!! lzHaveI p x v) (!! iald p (!! iald x (exp (casesd
				(exp ,(put-as 'v V
					`(mpbird (Lsyl lzArglistC (iand ,refl (iand
							(mpbid (Lsyl (!! lzHas1At q) ,(fst (snd (fst (up 3))))) (mpbid (Lsyl lzInMapAt ,(at 3 2)) ,(fst (at 3 1))))
							(iand ,refl anr))))
						,(snd (snd (fst (up 3)))))))
				(exp (Lmpd (iand ,(fst (at 2 1)) (iand ,(fst (snd (at 2 1)))
						(Lsyl inot (exp (sylc absurd ,(snd (snd (at 3 1)))
							(Lsyl lzLastSlot (iand (iand ,(fst (fst (snd (at 3 1)))) ,(fst (fst (up 3)))) (iand anr ,(at 3 2)))))))))
					(Lsyl (!! lzHaveUse p x v) ,(snd (up 2)))))))))))

		# -- The induction over the list
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(theorem F lzArgRowC ((A R class) (i j y x set)) #"i = j /\ y = x -> (lz_argRow A R i y <-> lz_argRow A R j x)" (proof (by congr)))
		(theorem F lzArgEdge ((A R class) (i y set)) #"iterEdge i y (lz_argRule A R) <-> lz_argRow A R i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lzArgRowC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define step-text #"E. y E. l1 ((T = pr n (pr y l1) /\ lzHas1 A n y) /\ pr (ms n) l1 e. I)")
		(def F local lzArgStep ((A I T class) (n set) (dummy y l1 set)) wff step-text)
		(theorem F lzArgStepE ((A I T class) (n set) (bound y l1 set)) (str "lzArgStep A I T n -> " step-text) 'Lid)
		(theorem F lzArgRowE ((A R I T class) (bound n set)) #"lz_argRow A R I T -> E. n ((T = pr n mz /\ n = R) \/ lzArgStep A I T n)" 'Lid)
		(def F local lzFits ((D A R J B class)) wff #"(lzLen R J B /\ lzVals D A J B) /\ lzHave D A R J")
		(theorem F lzFitsC ((D A R J B I class)) #"J = I -> (lzFits D A R J B <-> lzFits D A R I B)" (proof (by congr)))
		(define goal-text #"A. n A. l A. a (T = pr n l -> pNat n /\ ll_list D l a -> lzFits D A R n a)")
		(def F local lzGoal ((D A R T class) (dummy n l a set)) wff goal-text)
		(theorem F lzGoalC ((D A R T U class)) #"T = U -> (lzGoal D A R T <-> lzGoal D A R U)" (proof (by congr)))
		(theorem F lzGoalI ((D A R T class) (bound n l a set)) (str goal-text " -> lzGoal D A R T") 'Lid)
		(theorem F lzGoalE ((D A R T class) (bound n l a set)) (str "lzGoal D A R T -> " goal-text) 'Lid)
		(theorem F lzGoalAtC ((D A R J L K class) (n l a b set)) (flat #"n = J /\ (l = L /\ a = b) ->
				((K = pr n l -> pNat n /\ ll_list D l a -> lzFits D A R n a) <-> (K = pr J L -> pNat J /\ ll_list D L b -> lzFits D A R J b))") (proof (by congr)))
		(theorem F lzGoalOf ((D A R J L class) (b set) (bound n l a t v set) (hJ #"xSet J") (hL #"xSet L"))
			#"pr J L e. {t | lzGoal D A R t} /\ (pNat J /\ ll_list D L b) -> lzFits D A R J b"
			`(!! opsUse n (La1i hJ) (!! opsUse l (La1i hL) (!! opsUse a (La1i ,V)
				(Lmpd ,(snd (up 3)) (Lmpd ,refl (mpbid (Lsyl lzGoalAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
					(Lsyl (!! eal a) (Lsyl (!! eal l) (Lsyl (!! eal n) (Lsyl (!! lzGoalE n l a) (Lsyl (!! sx_abE t v lzGoalC) ,(fst (up 3))))))))))))))
		(theorem F lzListAtC ((D L K class) (a set)) #"L = K -> (ll_list D L a <-> ll_list D K a)" (proof (by congr)))
		(theorem F lzFitsEnd ((D A R class) (n l a set) (bound k c i v t x p set)) #"(pNat n /\ ll_list D l a) /\ (l = mz /\ n = R) -> lzFits D A R n a"
			(note `(Lsyl ll_listNone (mpbid (Lsyl lzListAtC ,(fst 'anr)) ,(snd 'anl)))
				`(iand (iand (Lsyl (!! lzLenEnd k c) (iand (iand ,(fst (fst 'anl)) ,(snd (snd 'anl))) anr)) (Lsyl (!! lzValsEnd i c v t x) anr))
					(Lsyl (!! lzHaveEnd p x v) ,(snd (snd 'anl))))))
		(theorem F lzFitsNext ((D A R class) (n l a y m set) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 set))
			#"(pNat n /\ ll_list D l a) /\ ((l = pr y m /\ lzHas1 A n y) /\ pr (ms n) m e. {t | lzGoal D A R t}) -> lzFits D A R n a"
			(uses '(w b) `(Lsyl (!! ll_listMore w b) (mpbid (Lsyl lzListAtC ,(fst (fst 'anr))) ,(snd 'anl)))
				(let ((nat (fst (fst (up 2)))) (one (snd (fst (snd (up 2))))) (value (fst (fst (at 2 1)))) (is (snd (at 2 1))))
					(note `(Lsyl (!! lzGoalOf n1 l1 a1 t v2 (ax_mp xSetS skvSucSet) ,V) (iand ,(snd (snd (up 1))) (iand (Lsyl pSuccNat ,(fst (fst (up 1)))) ,(snd (fst 'anr)))))
						`(iand
							(iand
								(Lsyl (!! lzLenMore k c k1) (iand (iand ,nat ,is) ,(fst (fst 'anr))))
								(Lsyl (!! lzValsMore i c v t x j q v1 b1 j1) (iand (iand (iand ,nat ,is) (iand ,one ,value)) ,(snd (fst 'anr)))))
							(Lsyl (!! lzHaveMore p x v q) (iand (iand ,nat (iand ,one ,value)) ,(snd 'anr))))))))
		(theorem F lzArgMember ((P X class) (i set) (bound z set) (hx #"xSet X")) #"A. z (z es. i -> z ec. P) /\ X e. i -> X e. P" '(!! lzFillMember z hx))
		(theorem F lzArgInduct ((D A R U class) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a i1 y1 n2 set))
			#"sx_ind (lz_argRule A R) U -> U e. {t | lzGoal D A R t}"
			(let ((same (λ (d set eq) `(xInjD ,V ,V ,V ,set (mEqTrd (opsSym ,(at d 1)) ,eq)))))
				`(!! sx_indInd2 i1 y1 z (exp (Lsyl (bi2i (ax_mp mEqId (!! indBeta t lzGoalC))) (Lsyl (!! lzGoalI n l a) (!! iald n (!! iald l (!! iald a (exp (exp
					,(uses '(n2) `(Lsyl (!! lzArgRowE n2) (Lsyl (bi1i lzArgEdge) ,(snd (up 2))))
						(let ((end (same 4 (num 0) (fst 'anr))))
							(el2 'anr
								`(exp (Lsyl (!! lzFitsEnd k c i v t x p) (iand ,(at 4 2) (iand ,(snd end) (mEqTrd ,(fst end) ,(snd 'anr))))))
								`(exp ,(uses '(y m) '(Lsyl (!! lzArgStepE y m) anr)
									(let ((next (same 5 (pS V V) (fst (fst 'anr)))))
										`(mpbird (Lsyl lzFitsC ,(fst next)) (Lsyl (!! lzFitsNext w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2)
											(iand (iand (mpbid (Lsyl lzArgNatSame ,(fst next)) ,(fst (at 5 2))) ,(snd (at 5 2)))
												(iand (iand ,(snd next) ,(snd (fst 'anr)))
													(Lsyl (!! lzArgMember z ,(pS '(ax_mp xSetS skvSucSet) V)) (iand ,(fst (up 5)) ,(snd 'anr))))))))))))))))))))))))

		# -- From 1 on
		(theorem F lzArgsInE ((A L N class) (bound p x set)) (flat #"lz_callArgs A L N -> (pNat N /\ paLT N u8000000) /\
			(A. p A. x (pr p x e. A -> (pNat p /\ ~ p = mz) /\ paLT p (ms N)) /\ lz_argNames A (ms N) u1 L)") 'Lid)
		(theorem F lzArgOneC ((J K class)) #"J = K -> (pNat J <-> pNat K)" (proof (by congr)))
		(theorem F lzFromOne ((K N class)) #"(pNat K /\ pNat N) /\ pAdd u1 K = ms N -> K = N" (proof (by lia :cert ((0 1)))))
		(theorem F lzAfterOne ((K class)) #"pNat K -> pAdd u1 K = ms K" (proof (by lia)))
		(theorem F lzNotFirstSlot ((p set)) #"pNat p /\ ~ p = mz -> ~ paLT p u1"
			`(Lsyl inot (exp (sylc absurd (Lsyl ordZeroLeast ,(fst 'anl)) lzFirstSlot))))
		(define all-binders '(w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2))
		(theorem F lzFromList ((D A L N class) (a set) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2 set) (hL #"xSet L"))
			#"lz_callArgs A L N /\ ll_list D L a -> lzFits D A (ms N) u1 a"
			`(Lsyl (!! lzGoalOf n l a1 t v2 ,(num 1) hL) (iand
				(Lsyl (!! lzArgInduct ,@all-binders) (Lsyl anr (Lsyl anr (Lsyl (!! lzArgsInE p x) anl))))
				(iand (La1i ,(bkM-nat 1)) anr))))
		(theorem F lzArgLast ((D A L N class) (a set) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2 set) (hL #"xSet L"))
			#"lz_callArgs A L N /\ ll_list D L a -> ll_drop a N lm_nil"
			(uses '(k c) `(Lsyl (!! lzLenE k c) ,(fst (fst `(!! lzFromList ,@all-binders hL))))
				`(mpbid (Lsyl ldrDropC (iand ,refl (iand
						(Lsyl lzFromOne (iand (iand ,(fst (snd 'anr)) (Lsyl anl (Lsyl anl (Lsyl (!! lzArgsInE p x) ,(fst 'anl))))) ,(snd (snd 'anr))))
						,(snd (fst 'anr)))))
					,(fst (fst 'anr)))))
		(theorem F lzArgEach ((D A L N class) (a set) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2 set) (hL #"xSet L"))
			#"lz_callArgs A L N /\ ll_list D L a -> A. i A. v A. t (ll_drop a i (lm_pair v t) -> E. x (pr (ms i) x e. A /\ yb_at D x ll_value v))"
			`(!! iald i (!! iald v (!! iald t (exp (!! opsUse c (La1i ,(pS (num 2) V V))
				,(note `(mpbird (Lsyl ldrDropC (iand ,refl (iand ,refl anr))) ,(snd 'anl))
					(map-ex '(x) `(Lmpd (iand anr ,(at 2 1)) (Lsyl (!! lzValsUse i c v t x) ,(snd (fst `(Lsyl (!! lzFromList ,@all-binders hL) ,(up 3))))))
						`(iand (mpbid (Lsyl lzInMapAt (Lsyl lzAfterOne (Lsyl ll_dropNat ,(at 3 2)))) ,(fst 'anr)) ,(snd 'anr))))))))))
		(theorem F lzArgHas ((D A L N class) (a set) (bound w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2 set) (hL #"xSet L"))
			#"lz_callArgs A L N /\ ll_list D L a -> A. p A. x (pr p x e. A -> E. v yb_at D x ll_value v)"
			`(!! iald p (!! iald x (exp ,(note `(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal p) ,(fst (snd `(Lsyl (!! lzArgsInE p x) ,(fst 'anl)))))))
				`(Lmpd (iand ,(at 2 1) (iand (iand ,(fst (fst 'anr)) ,(snd 'anr)) (Lsyl lzNotFirstSlot ,(fst 'anr))))
					(Lsyl (!! lzHaveUse p x v) ,(snd `(Lsyl (!! lzFromList ,@all-binders hL) ,(up 2))))))))))
		(theorem F pub lz_argsAre ((D A L N class) (a set) (bound i v t x p set) (hL #"xSet L"))
			(flat #"lz_callArgs A L N /\ ll_list D L a ->
				(ll_drop a N lm_nil /\ A. i A. v A. t (ll_drop a i (lm_pair v t) -> E. x (pr (ms i) x e. A /\ yb_at D x ll_value v))) /\
				A. p A. x (pr p x e. A -> E. v yb_at D x ll_value v)")
			(let ((spare '(w b k c k1 i v t x j q v1 b1 j1 p n1 l1 a1 v2 y m z n l a2 i1 y1 n2)))
				`(iand (iand (!! lzArgLast ,@spare hL) (!! lzArgEach ,@spare hL)) (!! lzArgHas ,@spare hL))))
		))
