# What is open: the lists of the arena that are not complete, and what the machine has for them
(define-library (frontend lisp reader proof opens)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(prefix (only (frontend lisp reader proof segs) F) frontend/lisp/reader/proof/segs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/opens"))
		(import-unit F frontend/lisp/reader/proof/segs:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))

		# -- The rule
		(def F lrn_some ((A class) (dummy x a set)) wff #"E. x E. a A = lm_pair x a")
		(def F lrn_holds ((K F A class)) wff
			(flat #"((K = Tb0 (Tb1 u1) /\ F = lr_open u1 A \/ K = Tb1 u1 /\ F = lr_open mz A) \/ (K = Tb1 u2 /\ (F = lr_open lt_c8 A /\ lrn_each A) \/
				K = u4 /\ (F = lr_tail A /\ lrn_some A))) \/ K = u8 /\ (F = lr_mark lr_quote /\ A = lm_pair lr_quote lm_nil)"))
		(def F lrn_held ((M B Q O X F class) (dummy k v a set)) wff
			(flat #"E. k E. v E. a ((lrn_slot M B O mz k /\ lrn_slot M B O u1 v) /\
				((pNat O /\ lrn_seg M B Q v (lrn_at B X) (ms O) X a) /\ lrn_holds k F a))"))
		(def F lrn_deep ((F class) (dummy a set)) wff #"~ E. a F = lr_open lt_c8 a")
		(def F lrn_around ((M B Q O X F class)) wff #"lrn_held M B Q O X F /\ lrn_deep F")
		(def F lrn_outerEdge ((M B Q class) (i y set) (dummy x o f k set)) wff
			(flat #"E. x (((pNat x /\ lrn_slot M B x mz (Tb0 (Tb1 u1))) /\ lrn_slot M B x u2 mz) /\ y = pr x mz) \/
				E. x E. o E. f E. k (((pNat x /\ lrn_slot M B x u2 (lrn_at B o)) /\ (lrn_around M B Q o x f /\ pr o k e. i)) /\ y = pr x (pr f k))"))
		(def F lrn_outerRule ((M B Q class) (dummy i y set)) class #"relationClass i y (lrn_outerEdge M B Q i y)")
		(def F lrn_outer ((M B Q X K class)) wff #"sx_ind (lrn_outerRule M B Q) (pr X K)")
		(theorem F lrnHoldsC ((K F A J G C class)) #"K = J /\ (F = G /\ A = C) -> (lrn_holds K F A <-> lrn_holds J G C)" (proof (by congr)))
		(theorem F lrnHeldC ((M B Q O X F P Y G class)) #"O = P /\ (X = Y /\ F = G) -> (lrn_held M B Q O X F <-> lrn_held M B Q P Y G)" (proof (by congr)))
		(theorem F lrnAroundC ((M B Q O X F P Y G class)) #"O = P /\ (X = Y /\ F = G) -> (lrn_around M B Q O X F <-> lrn_around M B Q P Y G)" (proof (by congr)))
		(theorem F lrnOuterEdgeC ((M B Q class) (i y j x set)) #"i = j /\ y = x -> (lrn_outerEdge M B Q i y <-> lrn_outerEdge M B Q j x)" (proof (by congr)))
		(theorem F lrnOuterAt ((M B Q class) (i y set)) #"iterEdge i y (lrn_outerRule M B Q) <-> lrn_outerEdge M B Q i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lrnOuterEdgeC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lrnOuterC ((M B Q X K Y J class)) #"X = Y /\ K = J -> (lrn_outer M B Q X K <-> lrn_outer M B Q Y J)" (proof (by congr)))
		(define same '(same lrnSlotC lrnAtC lrnAroundC lrnHoldsC lrnSegC lrnOuterC))
		(define (decided . more) `(:steps (by decide lrn_slot lrn_around ,@more ,same)))
		(theorem F lrnOuterGrows ((M B Q class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrn_outerEdge M B Q r y -> lrn_outerEdge M B Q s y" (decided))
		(theorem F lrnOuterMono ((M B Q class)) #"sx_mono (lrn_outerRule M B Q)" (grows 'lrnOuterAt 'lrnOuterGrows))
		(define root-facts #"(pNat x /\ lrn_slot M B x mz (Tb0 (Tb1 u1))) /\ lrn_slot M B x u2 mz")
		(theorem F lrnOuterRootStep ((M B Q class) (x y i set)) (str "(" root-facts #") /\ y = pr x mz -> lrn_outerEdge M B Q i y") (decided))
		(theorem F pub lrn_outerRoot ((M B Q class) (x set)) (str root-facts " -> lrn_outer M B Q x mz") (close-0 'lrnOuterAt 'lrnOuterRootStep '(x . 0)))
		(define more-facts #"(pNat x /\ lrn_slot M B x u2 (lrn_at B o)) /\ lrn_around M B Q o x f")
		(theorem F lrnOuterMoreStep ((M B Q class) (x o f k u z y i set))
			(str "(((((" more-facts #") /\ u = pr o k) /\ z = pr o k) /\ y = pr x (pr f k)) /\ u es. i) /\ z es. i -> lrn_outerEdge M B Q i y") (decided))
		(theorem F pub lrn_outerMore ((M B Q class) (x o f k set)) (str "(" more-facts #") /\ lrn_outer M B Q o k -> lrn_outer M B Q x (pr f k)")
			(close-1 'lrnOuterAt 'lrnOuterMoreStep '(x f . k) 'anl 'anr))

		# -- What is around a node stays where the nodes below it do, and what is next to it
		(def F lrn_stays ((M N B X J class) (dummy p set)) wff #"A. p (lrn_slot M B X J p -> lrn_slot N B X J p)")
		(def F lrn_fixed ((M N B X class)) wff
			#"lrn_kept M N B mz X X /\ (lrn_stays M N B X u2 /\ (lrn_slot M B X mz (Tb0 (Tb1 u1)) -> lrn_slot N B X mz (Tb0 (Tb1 u1))))")
		(def F local lrnStayOne ((M N B X J P class)) wff #"lrn_slot M B X J P -> lrn_slot N B X J P")
		(theorem F lrnStayOneC ((M N B X J P R class)) #"P = R -> (lrnStayOne M N B X J P <-> lrnStayOne M N B X J R)" (proof (by congr)))
		(theorem F lrnStaysSet ((M N B X J class) (p set)) #"lrn_stays M N B X J -> lrnStayOne M N B X J p" (use-all '(p1) '(p) 'lrnStayOneC))
		(theorem F lrnStays ((M N B X J P class)) #"lrn_stays M N B X J /\ lrn_slot M B X J P -> lrn_slot N B X J P"
			`(!! opsUse p (Lsyl lrtNatSet (Lsyl lrnSlotNat anr)) (Lmpd ,(down 'anr) (mpbid (Lsyl lrnStayOneC anr) (Lsyl lrnStaysSet ,(up 2))))))
		(theorem F lrnLtRightC ((O X Y class)) #"X = Y -> (paLT O X <-> paLT O Y)" (proof (by congr)))
		(theorem F lrnBoundsC ((S T C class)) #"S = T -> ((pNat S /\ pNat C) /\ ~ paLT C S <-> (pNat T /\ pNat C) /\ ~ paLT C T)" (proof (by congr)))
		(theorem F lrnKeptFromC ((M N B S T C Z class)) #"S = T -> (lrn_kept M N B S C Z <-> lrn_kept M N B T C Z)" (proof (by congr)))
		(theorem F lrnLtNe ((O X class)) #"pNat O /\ paLT O X -> ~ O = X"
			`(mtand (Lsyl ordIrrefl anl) (mpbird (Lsyl lrnLtRightC anr) ,(down 'anr))))
		(theorem F lrnBelowSlot ((M N B X O J P class) (hf #"lrn_field J"))
			#"(lrn_kept M N B mz X X /\ (pNat O /\ paLT O X)) /\ lrn_slot M B O J P -> lrn_slot N B O J P"
			`(Lmpd (Lsyl lrnKept (iand ,(fst 'anl) (iand (iand (iand (iand ,(fst (snd 'anl)) (Lsyl ordZeroLeast ,(fst (snd 'anl)))) ,(snd (snd 'anl))) (La1i hf)) anr)))
				(eord (Lsyl absurd (Lsyl (bi2i notan) (orld (Lsyl lrnLtNe ,(snd 'anl))))) (La1i Lid))))
		(theorem F lrnSuccSet ((o set)) #"xSet (ms o)" '(!! eximi y1 mSuccBridge successorExists))
		(theorem F lrnUnder ((O X class)) #"(pNat O /\ pNat X) /\ ~ paLT X (ms O) -> paLT O X" (proof (by lia :cert ((0 1)))))
		# the nodes of the list O up to the node X
		(define seg #"lrn_seg M B Q v (lrn_at B x) (ms o) x a")
		(theorem F lrnUpEnds ((M B Q class) (v x o a set)) (str "pNat o /\\ " seg " -> ((pNat (ms o) /\\ pNat x) /\\ ~ paLT x (ms o)) /\\ paLT o x")
			(let ((ends `(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet)
						(mpbid (Lsyl lrnBoundsC ,(at 2 2)) (Lsyl lrn_segEnds (mpbird (Lsyl lrnSegC (iand ,refl (iand ,(at 2 1) (iand ,(at 2 2) (iand ,refl ,refl))))) ,(snd (up 2)))))))))
				`(Lmpd ,ends (exp (iand anr (Lsyl lrnUnder (iand (iand (Lsyl anl anl) ,(snd (fst 'anr))) ,(snd 'anr))))))))
		(theorem F lrnUpStays ((M N B Q R class) (v x o a set)) (str "(pNat o /\\ " seg #") /\ (lrn_kept M N B (ms o) x x /\ lrn_less Q R) -> lrn_seg N B R v (lrn_at B x) (ms o) x a")
			`(!! opsUse r1 (La1i lqaAddSet) (!! opsUse s1 (La1i lrnSuccSet)
				,(let ((is `(iand ,refl (iand ,(at 2 1) (iand ,(at 2 2) (iand ,refl ,refl))))) (up2 (up 2)))
					`(mpbid (Lsyl lrnSegC ,is) (Lsyl lrn_segStays (iand (mpbird (Lsyl lrnSegC ,is) ,(snd (fst up2)))
						(iand (mpbird (Lsyl lrnKeptFromC ,(at 2 2)) ,(fst (snd up2))) ,(snd (snd up2))))))))))
		(theorem F lrnUpLow ((M N B Q R class) (v x o a set)) (str "(pNat o /\\ " seg #") /\ (lrn_kept M N B mz x x /\ lrn_less Q R) -> lrn_seg N B R v (lrn_at B x) (ms o) x a")
			(let* ((ends '(Lsyl anl (Lsyl lrnUpEnds anl))) (o1 (fst (fst ends))) (x (snd (fst ends))) (self `(Lsyl ordIrrefl ,x)))
				`(Lsyl lrnUpStays (iand anl (iand
					(Lsyl lrnNarrow (iand ,(fst 'anr) (iand (iand (iand (La1i ,(nat 0)) ,x) (iand ,o1 ,x)) (iand (iand (Lsyl ordZeroLeast ,o1) ,self) (orrd ,self)))))
					,(snd 'anr))))))
		(theorem F lrnHeldStays ((M N B Q R class) (o x f set) (bound k v a set))
			#"lrn_held M B Q o x f /\ (lrn_kept M N B mz x x /\ lrn_less Q R) -> lrn_held N B R o x f /\ (pNat o /\ (pNat x /\ paLT o x))"
			(open 'anl (list '(k v a)
				(let* ((nat-o (fst (fst (snd 'anr)))) (up `(iand ,nat-o ,(snd (fst (snd 'anr))))) (ends `(Lsyl lrnUpEnds ,up)) (kept (fst (down 'anr)))
						(slot (λ (j p) `(Lsyl (lrnBelowSlot ,(field j)) (iand (iand ,kept (iand ,nat-o ,(snd ends))) ,p)))))
					`(iand
						,(ex '(k v a) `(iand (iand ,(slot 0 (fst (fst 'anr))) ,(slot 1 (snd (fst 'anr))))
							(iand (iand ,nat-o (Lsyl lrnUpLow (iand ,up (iand ,kept ,(snd (down 'anr)))))) ,(snd (snd 'anr)))))
						(iand ,nat-o (iand ,(snd (fst (fst ends))) ,(snd ends))))))))
		(theorem F lrnFixedBelow ((M N B O X class)) #"lrn_kept M N B mz X X /\ (pNat O /\ (pNat X /\ paLT O X)) -> lrn_fixed M N B O"
			(let* ((o (fst 'anr)) (x (fst (snd 'anr))) (lt (snd (snd 'anr))) (not-x `(Lsyl lrnLtNot (iand (iand ,o ,x) ,lt)))
					(slot (λ (j) `(Lsyl (lrnBelowSlot ,(field j)) (iand (iand ,(fst 'anl) (iand ,(down o) ,(down lt))) anr)))))
				`(iand
					(Lsyl lrnNarrow (iand anl (iand (iand (iand (La1i ,(nat 0)) ,x) (iand (La1i ,(nat 0)) ,o)) (iand (iand (La1i ,(list 'ordIrrefl (nat 0))) ,not-x) (orrd ,not-x)))))
					(iand (!! iald p (exp ,(slot 2))) (exp ,(slot 0))))))
		(def F local lrnOuterKeep ((M N B Q R X K class)) wff #"lrn_fixed M N B X /\ lrn_less Q R -> lrn_outer N B R X K")
		(theorem F lrnOuterKeepC ((M N B Q R X K Y J class)) #"X = Y /\ K = J -> (lrnOuterKeep M N B Q R X K <-> lrnOuterKeep M N B Q R Y J)" (proof (by congr)))
		(theorem F lrnKeepRoot ((M N B Q R class) (x set)) (str root-facts " -> lrnOuterKeep M N B Q R x mz")
			`(exp (Lsyl lrn_outerRoot (iand (iand ,(fst (fst 'anl)) (Lmpd ,(snd (fst 'anl)) ,(snd (snd (fst 'anr)))))
				(Lsyl lrnStays (iand ,(fst (snd (fst 'anr))) ,(snd 'anl)))))))
		(theorem F lrnKeepOuter ((M N B Q R class) (x o f k set)) (str "(" more-facts #") /\ lrnOuterKeep M N B Q R o k -> lrnOuterKeep M N B Q R x (pr f k)")
			(let ((held `(Lsyl (!! lrnHeldStays k1 v1 a1) (iand ,(fst (snd (fst 'anl))) (iand ,(fst (fst 'anr)) ,(snd 'anr))))) (slot (fst (fst 'anl))))
				`(exp (Lsyl lrn_outerMore (iand
					(iand (iand ,(fst slot) (Lsyl lrnStays (iand ,(fst (snd (fst 'anr))) ,(snd slot)))) (iand ,(fst held) ,(snd (snd (fst 'anl)))))
					(Lmpd (iand (Lsyl lrnFixedBelow (iand ,(fst (fst 'anr)) ,(snd held))) ,(snd 'anr)) ,(snd 'anl)))))))
		(def F local lrnOuterIf ((M N B Q R Y X K class)) wff #"Y = pr X K -> lrnOuterKeep M N B Q R X K")
		(def F local lrnOutersOf ((M N B Q R Y class) (dummy x k set)) wff #"A. x A. k lrnOuterIf M N B Q R Y x k")
		(def F local lrnOuters ((M N B Q R class) (dummy y set)) class #"{y | lrnOutersOf M N B Q R y}")
		(theorem F lrnOuterIfC ((M N B Q R Y X K Z J class)) #"X = Z /\ K = J -> (lrnOuterIf M N B Q R Y X K <-> lrnOuterIf M N B Q R Y Z J)" (proof (by congr)))
		(theorem F lrnOutersOfC ((M N B Q R X Y class)) #"X = Y -> (lrnOutersOf M N B Q R X <-> lrnOutersOf M N B Q R Y)" (proof (by congr)))
		(theorem F lrnOutersAt ((M N B Q R class) (y set)) #"y ec. lrnOuters M N B Q R <-> lrnOutersOf M N B Q R y" '(!! mBeta y1 (Lsyl lrnOutersOfC (bi2i mSetEq))))
		(theorem F lrnOutersAll ((M N B Q R class) (y x k set)) #"lrnOutersOf M N B Q R y -> lrnOuterIf M N B Q R y x k" (use-all '(x1 k1) '(x k) 'lrnOuterIfC))
		(theorem F lrnOutersUse ((M N B Q R class) (x k set)) #"pr x k e. lrnOuters M N B Q R -> lrnOuterKeep M N B Q R x k"
			`(!! opsUse y1 (La1i ,(tset '(x . k))) (Lmpd anr (Lsyl lrnOutersAll (Lsyl (bi1i lrnOutersAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))
		(theorem F lrnOuterStep ((M N B Q R class) (i y x k set) (bound z set))
			#"(A. z (z es. i -> z ec. lrnOuters M N B Q R) /\ lrn_outerEdge M B Q i y) /\ y = pr x k -> lrnOuterKeep M N B Q R x k"
			`(:steps (by decide lrn_slot lrn_around lrnOuterKeep (through lrnOutersUse lrnKeepRoot lrnKeepOuter) (same lrnOuterKeepC ,@(cdr same)))))
		(theorem F lrnOutersAny ((M N B Q R X class)) #"sx_ind (lrn_outerRule M B Q) X -> X e. lrnOuters M N B Q R"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnOutersAt) (Lsyl (!! iald x1 (!! iald k1 (exp (!! lrnOuterStep z)))) (anim2 (bi1i lrnOuterAt)))))))
		(theorem F pub lrn_outerStays ((M N B Q R class) (x k set)) #"lrn_outer M B Q x k /\ (lrn_fixed M N B x /\ lrn_less Q R) -> lrn_outer N B R x k"
			'(Lmpd anr (Lsyl lrnOutersUse (Lsyl lrnOutersAny anl))))

		# -- What is around an open list is no list of octets
		(theorem F lrnNotOf ((p q wff) (X class) (h #"p /\ q -> ~ X = X")) #"p -> ~ q" (cases* '(La1i em) `(sylc absurd h ,refl) 'anr))
		(theorem F lrnHoldsNot5 ((k f a b set)) #"(lrn_holds k f a /\ ~ k = Tb1 u2) /\ f = lr_open lt_c8 b -> ~ b = b" '(:steps (by decide lrn_some lrn_each)))
		(def F local lrnOfOctets ((F class) (dummy b set)) wff #"E. b F = lr_open lt_c8 b")
		(theorem F lrnHoldsNone ((k f a set)) #"(lrn_holds k f a /\ ~ k = Tb1 u2) /\ lrnOfOctets f -> ~ f = f" (open 'anr (list '(b) `(sylc absurd (Lsyl lrnHoldsNot5 (iand ,(fst (up 1)) anr)) ,refl))))
		(theorem F lrnHoldsDeep ((k f a set)) #"lrn_holds k f a /\ ~ k = Tb1 u2 -> lrn_deep f" (with-dummies (b1) '(lrnNotOf lrnHoldsNone)))
		(theorem F pub lrn_aroundOf ((M B Q class) (o x f set)) #"lrn_held M B Q o x f /\ ~ lrn_slot M B o mz (Tb1 u2) -> lrn_around M B Q o x f"
			`(iand anl ,(open 'anl (list '(k v a)
				`(Lsyl lrnHoldsDeep (iand ,(snd (snd 'anr))
					(mtand ,(down 'anr) (mpbid (Lsyl lrnSlotC (iand ,refl (iand ,refl (iand ,refl (iand ,refl anr))))) ,(down (fst (fst 'anr)))))))))))
		(theorem F lrnHeldOctets ((f a set)) #"lrn_holds (Tb1 u2) f a -> f = lr_open lt_c8 a" '(:steps (by decide lrn_some lrn_each)))
		(theorem F lrnHoldsIsC ((K J F A class)) #"K = J -> (lrn_holds K F A <-> lrn_holds J F A)" (proof (by congr)))
		(theorem F lrnAroundKind ((M B Q class) (o x f set)) #"lrn_around M B Q o x f -> ~ lrn_slot M B o mz (Tb1 u2)"
			(open 'anl (list '(k v a)
				`(mtand ,(down 'anr) (!! xPut a1 xSetS ,(tr `(Lsyl lrnHeldOctets (mpbid (Lsyl lrnHoldsIsC (Lsyl lrnSlotOne (iand ,(downs 2 (fst (fst 'anr))) ,(down 'anr)))) ,(downs 2 (snd (snd 'anr)))))
					`(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))))))))
))
