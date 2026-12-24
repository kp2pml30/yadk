# The end of a spine: the machine of the meaning takes the values that wait 1 by 1, and the dialect all in 1 call
(define-library (frontend lisp push spine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source once) grows)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push intro) close-0 close-1)
		(prefix (only (frontend lisp push saves) F) frontend/lisp/push/saves:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/spine"))
		(import-unit F frontend/lisp/push/saves:F)
		(define (at-rule step)
			`(!! relationAt i1 y1 @ exp @ Lsyl ,step (iand ,(eqs 'anl) ,(eqs 'anr))))

		# -- Values that wait
		(def F local lpwStep ((M D K class) (i y set) (dummy l c x v w set)) wff
			#"y = pr mz (pr lm_kCall K) \/ E. l E. c E. x E. v E. w ((pr l c e. i /\ (yb_at D x ll_value v /\ lpr_value M v w)) /\ y = pr (pr l x) (pr (lm_kRest w) c))")
		(theorem F lpwStepC ((M D K class) (i y j x set)) #"i = j /\ y = x -> (lpwStep M D K i y <-> lpwStep M D K j x)" (proof (by congr)))
		(theorem F lpwAt ((M D K class) (i y set)) #"iterEdge i y (lpm_waitsRule M D K) <-> lpwStep M D K i y"
			(with-dummies (d1 d2 d3 d4 d5) (at-rule 'lpwStepC)))
		(theorem F lpwMore ((M D K class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lpwStep M D K r y -> lpwStep M D K s y"
			(proof (by decide yb_at lpr_value (same lptAtC lpoValueC))))
		(theorem F lpwMono ((M D K class)) #"sx_mono (lpm_waitsRule M D K)" (grows 'lpwAt 'lpwMore))
		(theorem F lpwInv ((M D K X class) (Q wff) (bound i u y set)
				(h #"(A. u (u es. i -> u ec. sxuOf (lpm_waitsRule M D K)) /\ lpwStep M D K i y) /\ y = X -> Q"))
			#"sx_ind (lpm_waitsRule M D K) X -> Q"
			'(!! sxuInv y i u lpwMono (Lsyl h (anim1 (anim2 (bi1i lpwAt))))))
		(define (last-step of out)
			(string-append "(A. u (u es. i -> u ec. sxuOf (lpm_waitsRule M D k)) /\\ lpwStep M D k i z) /\\ z = pr " of " c -> " out))
		(def F local lpwRest ((M D L K X C class) (dummy d v w set)) wff
			#"E. d E. v E. w (C = pr (lm_kRest w) d /\ ((yb_at D X ll_value v /\ lpr_value M v w) /\ lpm_waits M D L K d))")
		(define by-step '(:steps (by decide yb_at lpr_value (same lptAtC lpoValueC))))
		(theorem F lpwFirstStep ((M D class) (c k i z set) (bound u set)) (last-step "mz" "c = pr lm_kCall k") by-step)
		(theorem F lpwFirst ((M D class) (c k set)) #"lpm_waits M D mz k c -> c = pr lm_kCall k" '(!! lpwInv i u z lpwFirstStep))
		(theorem F lpwOutStep ((M D class) (l x c k i z set) (bound u set)) (last-step "(pr l x)" "lpwRest M D l k x c") by-step)
		(theorem F lpwOut ((M D class) (l x c k set)) #"lpm_waits M D (pr l x) k c -> lpwRest M D l k x c" '(!! lpwInv i u z lpwOutStep))
		(theorem F lpwInStep ((M D K class) (l e v w c x z y i set))
			#"(((((yb_at D e ll_value v /\ lpr_value M v w) /\ x = pr l c) /\ z = pr l c) /\ y = pr (pr l e) (pr (lm_kRest w) c)) /\ x es. i) /\ z es. i -> lpwStep M D K i y"
			by-step)
		(theorem F lpwIn ((M D K class) (l e v w c set))
			#"(yb_at D e ll_value v /\ lpr_value M v w) /\ lpm_waits M D l K c -> lpm_waits M D (pr l e) K (pr (lm_kRest w) c)"
			(close-1 'lpwAt 'lpwInStep '((l . e) (3 . w) . c) 'anl 'anr))
		(theorem F lpwNoneStep ((M D class) (k y i set)) #"mz = mz /\ y = pr mz (pr lm_kCall k) -> lpwStep M D k i y" by-step)
		(theorem F lpwNone ((M D class) (k set)) #"lpm_waits M D mz k (pr lm_kCall k)" `(ax_mp mEqId ,(close-0 'lpwAt 'lpwNoneStep '(0 (0 . 0) . k))))
		# they wait too where there is 1 name more
		(theorem F lpwGrowStep ((M D F V class) (k i y set) (bound z set))
			#"(A. z (z es. i -> z ec. sxuOf (lpm_waitsRule M (yb_set D F V) k)) /\ iterEdge i y (lpm_waitsRule M D k)) /\ lpm_new D F -> sx_ind (lpm_waitsRule M (yb_set D F V) k) y"
			`(Lmpd (Lsyl (bi1i lpwAt) ,(snd 'anl))
				(eord (exp (mpbird (Lsyl sx_indCong anr) (La1i lpwNone)))
					(Lcom12 ,(el-ex '(l c x v w)
						(leaf
							(let ((at-x (fst (snd (fst 'anr)))) (value (snd (snd (fst 'anr)))))
								`(mpbird (Lsyl sx_indCong ,(snd 'anr))
									(Lsyl lpwIn
										(iand (iand (Lsyl (lpnStays xSetS (xSetP ,(tset '(3 . 0)) xSetS)) (iand ,(snd (up 1)) ,at-x)) ,value)
											(Lsyl sxuOfAt (sylc (!! sxuSub z) ,(fst (fst (up 1))) ,(fst (fst 'anr))))))))))))))
		(theorem F lpwGrow ((M D F V class) (l k c set)) #"lpm_waits M D l k c /\ lpm_new D F -> lpm_waits M (yb_set D F V) l k c"
			'(!! lpnInd i y z lpwGrowStep))

		# -- A list of names with 1 more
		(def F local lplStep ((D class) (i y set) (dummy x l v a set)) wff
			#"y = pr mz lm_nil \/ E. x E. l E. v E. a ((pr l a e. i /\ yb_at D x ll_value v) /\ y = pr (pr x l) (lm_pair v a))")
		(theorem F lplStepC ((D class) (i y j x set)) #"i = j /\ y = x -> (lplStep D i y <-> lplStep D j x)" (proof (by congr)))
		(theorem F lplAt ((D class) (i y set)) #"iterEdge i y (ll_listRule D) <-> lplStep D i y"
			(with-dummies (d1 d2 d3 d4) (at-rule 'lplStepC)))
		(theorem F lplMoreStep ((D class) (e n v a x z y i set))
			#"((((yb_at D e ll_value v /\ x = pr n a) /\ z = pr n a) /\ y = pr (pr e n) (lm_pair v a)) /\ x es. i) /\ z es. i -> lplStep D i y" by-step)
		(theorem F lplMore ((D class) (e n v a set)) #"yb_at D e ll_value v /\ ll_list D n a -> ll_list D (pr e n) (lm_pair v a)"
			(close-1 'lplAt 'lplMoreStep '((e . n) 2 v . a) 'anl 'anr))

		# -- From the values that wait for L, and A for N, to the whole list for R
		(def F local lpeRun ((Q O M D S N A B C class)) wff #"ll_list D N A /\ (lpr_value M A B /\ lpuTo Q O S (lm_rt (lm_one B) C))")
		(theorem F lpeRunC ((Q O M D S N I A E B G C H class)) #"N = I /\ (A = E /\ (B = G /\ C = H)) -> (lpeRun Q O M D S N A B C <-> lpeRun Q O M D S I E G H)"
			(proof (by congr)))
		(def F local lpeEnds ((Q O M D S R K class) (dummy a b set)) wff #"E. a E. b lpeRun Q O M D S R a b (pr lm_kCall K)")
		(theorem F lpeEndsC ((Q O M D S R T K L class)) #"R = T /\ K = L -> (lpeEnds Q O M D S R K <-> lpeEnds Q O M D S T L)" (proof (by congr)))
		(theorem F lpeWaitsC ((M D L N K H C E class)) #"L = N /\ (K = H /\ C = E) -> (lpm_waits M D L K C <-> lpm_waits M D N H E)" (proof (by congr)))
		(theorem F lpeMoved ((Q O M D S class) (l e n a b c d v w k set))
			#"(c = pr (lm_kRest w) d /\ ((yb_at D e ll_value v /\ lpr_value M v w) /\ lpm_waits M D l k d)) /\ lpeRun Q O M D S n a b c -> lpeRun Q O M D S (pr e n) (lm_pair v a) (lm_pair w b) d"
			(let ((at-e (fst (fst (snd 'anl)))) (value (snd (fst (snd 'anl)))) (run '(Lsyl anr (Lsyl anr anr))))
				`(iand (Lsyl lplMore (iand ,at-e ,(fst 'anr)))
					(iand (Lsyl lpiPair (iand ,value ,(fst (snd 'anr))))
						(Lsyl lpuRtRest (iand
							(mpbid (Lsyl lpuToC (iand ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst 'anl))))) ,run) ,refl))))))
		(def F local lpeTake ((Q O M D S K T L N R A B C class)) wff
			#"T = pr L (pr N R) -> lpm_waits M D L K C /\ lpeRun Q O M D S N A B C -> lpeEnds Q O M D S R K")
		(def F local lpeAll ((Q O M D S K T class) (dummy l n r a b c set)) wff #"A. l A. n A. r A. a A. b A. c lpeTake Q O M D S K T l n r a b c")
		(def F local lpeAlls ((Q O M D S K class) (dummy t set)) class #"{t | lpeAll Q O M D S K t}")
		(theorem F lpeAllC ((Q O M D S K T U class)) #"T = U -> (lpeAll Q O M D S K T <-> lpeAll Q O M D S K U)" (proof (by congr)))
		(theorem F lpeTakeC ((Q O M D S K T L N R A B C J P I E G H class))
			#"L = J /\ (N = P /\ (R = I /\ (A = E /\ (B = G /\ C = H)))) -> (lpeTake Q O M D S K T L N R A B C <-> lpeTake Q O M D S K T J P I E G H)" (proof (by congr)))
		(theorem F lpeAt ((Q O M D S K T class)) #"T e. lpeAlls Q O M D S K -> lpeAll Q O M D S K T" '(!! sx_abE t v lpeAllC))
		(theorem F lpeIn ((Q O M D S K class) (y set)) #"lpeAll Q O M D S K y -> y ec. lpeAlls Q O M D S K" '(bi2i (ax_mp mEqId (!! indBeta t lpeAllC))))
		(define (use ts) (use-all '(l1 n1 r1 a1 b1 c1) ts 'lpeTakeC))
		(theorem F lpeTakeAt ((Q O M D S K T class) (l n r a b c set)) #"lpeAll Q O M D S K T -> lpeTake Q O M D S K T l n r a b c" (use '(l n r a b c)))
		(theorem F lpeUse ((Q O M D S K T class) (l e n r v a w b c set))
			#"lpeAll Q O M D S K T -> lpeTake Q O M D S K T l (pr e n) r (lm_pair v a) (lm_pair w b) c" (use '(l (e . n) r (2 v . a) (2 w . b) c)))
		(def F local lpeStep ((i y set) (dummy l x n r set)) wff
			#"E. n y = pr mz (pr n n) \/ E. l E. x E. n E. r (pr l (pr (pr x n) r) e. i /\ y = pr (pr l x) (pr n r))")
		(theorem F lpeStepC ((i y j x set)) #"i = j /\ y = x -> (lpeStep i y <-> lpeStep j x)" (proof (by congr)))
		(theorem F lpeStepAt ((i y set)) #"iterEdge i y lpg_orderRule <-> lpeStep i y" (with-dummies (d1 d2 d3 d4) (at-rule 'lpeStepC)))
		(theorem F lpeFirst ((Q O M D S class) (n a b c k set)) #"lpm_waits M D mz k c /\ lpeRun Q O M D S n a b c -> lpeEnds Q O M D S n k"
			`(!! xPut a1 xSetS (!! xPut b1 xSetS (mpbird (Lsyl lpeRunC (iand ,refl (iand ,(at 2 1) (iand ,(at 2 2) (opsSym (Lsyl lpwFirst ,(fst (up 2))))))))
				,(snd (up 2))))))
		(theorem F lpeNext ((Q O M D S class) (l e n r a b c k set))
			#"(lpeAll Q O M D S k (pr l (pr (pr e n) r)) /\ lpm_waits M D (pr l e) k c) /\ lpeRun Q O M D S n a b c -> lpeEnds Q O M D S r k"
			(el `(Lsyl lpwOut ,(snd 'anl))
				(el-ex '(d v w)
					(leaf
						`(Lmpd (iand ,(snd (snd 'anr)) (Lsyl lpeMoved (iand anr ,(snd 'anl)))) (Lmpd ,refl (Lsyl lpeUse ,(fst (fst 'anl)))))))))
		(theorem F lpeOne ((Q O M D S class) (i y l n r a b c k set) (bound z set))
			#"((A. z (z es. i -> z ec. lpeAlls Q O M D S k) /\ lpeStep i y) /\ y = pr l (pr n r)) /\ (lpm_waits M D l k c /\ lpeRun Q O M D S n a b c) -> lpeEnds Q O M D S r k"
			(proof (by decide lpeAt lpeAll lpm_waits lpeRun lpeEnds yb_at (through lpeFirst lpeNext) (same lpeRunC lpeEndsC lpeAllC lpeWaitsC))))
		(theorem F lpeOrderAll ((Q O M D S X class) (k set)) #"sx_ind lpg_orderRule X -> X e. lpeAlls Q O M D S k"
			`(!! sx_indInd2 i y z (exp (Lsyl lpeIn
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (exp (Lsyl (!! lpeOne z) (iand (iand (iand ,(fst (up 2)) (Lsyl (bi1i lpeStepAt) ,(snd (up 2)))) ,(at 2 1)) anr))))
					'(l n r a b c))))))
		(theorem F lpeOrder ((Q O M D S class) (l n r a b c k set)) #"lpg_order l n r /\ (lpm_waits M D l k c /\ lpeRun Q O M D S n a b c) -> lpeEnds Q O M D S r k"
			`(Lmpd anr (Lmpd ,refl (Lsyl lpeTakeAt (Lsyl lpeAt (Lsyl lpeOrderAll anl))))))))
