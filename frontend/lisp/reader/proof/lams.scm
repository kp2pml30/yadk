# The lambdas of a group, 1 after another: when all of them are read, the group is what its text says
(define-library (frontend lisp reader proof lams)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend sx source tac) tset)
		(only (frontend lisp reader proof acts) which-rule lams-rule)
		(only (frontend lisp reader proof scopes) step-at grown last-of)
		(only (frontend lisp reader proof tasks) form)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp reader proof ops) F) frontend/lisp/reader/proof/ops:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/lams"))
		(import-unit F frontend/lisp/reader/proof/ops:F)
		(import-unit F logic/word/lia:F)
		(define (inverse rule step y out) (str "((A. z (z es. i -> z ec. sxuOf " rule ") /\\ " step " i y) /\\ y = " y ") -> " out))

		# -- Which lambda of a list has a name
		(def F local lraWhichStep ((i y set) (dummy d x a z c j set)) wff which-rule)
		(theorem F lraWhichStepC ((i y j x set)) #"i = j /\ y = x -> (lraWhichStep i y <-> lraWhichStep j x)" (proof (by congr)))
		(theorem F lraWhichAt ((i y set)) #"iterEdge i y lra_whichRule <-> lraWhichStep i y" (with-dummies (n1 n2 n3 n4 n5) (step-at 'lraWhichStepC)))
		(theorem F lraWhichGrows ((r s y set) (bound z set)) (grown "lraWhichStep") (proof (by decide)))
		(theorem F lraWhichMono () #"sx_mono lra_whichRule" (grows 'lraWhichAt 'lraWhichGrows))
		(define (which-last step) (last-of 'lraWhichMono 'lraWhichAt step))
		(define (which-step y out) (inverse "lra_whichRule" "lraWhichStep" y out))
		(theorem F lraWhichNoneStep ((i y x j set) (bound z set)) (which-step "pr lm_nil (pr x j)" "mz = u1") (proof (by decide (sets lpqMsSet))))
		(theorem F lraWhichNone ((x j set)) #"lra_which lm_nil x j -> mz = u1" (which-last 'lraWhichNoneStep))
		(def F local lraWhichPast ((D Z X J class) (dummy k set)) wff #"E. k ((lra_which D X k /\ (pNat k /\ ~ Z = X)) /\ J = ms k)")
		(theorem F lraWhichConsStep ((i y x j v a d set) (bound z set))
			(which-step "pr (lm_pair (lp_two v a) d) (pr x j)" #"(x = v /\ j = mz) \/ lraWhichPast d v x j") (proof (by decide (sets lpqMsSet))))
		(theorem F lraWhichCons ((x j v a d set)) #"lra_which (lm_pair (lp_two v a) d) x j -> (x = v /\ j = mz) \/ lraWhichPast d v x j"
			(which-last 'lraWhichConsStep))
		(def F local lraNumber ((J class) (dummy k set)) wff #"J = mz \/ E. k (pNat k /\ J = ms k)")
		(theorem F lraWhichNumStep ((i y x j d set) (bound z set)) (which-step "pr d (pr x j)" "lraNumber j") (proof (by decide (sets lpqMsSet))))
		(theorem F lraWhichNat ((x j d set)) #"lra_which d x j -> pNat j"
			`(Lsyl (eori (mpbird lgNatC (La1i pZeroNat)) (!! eex k1 (mpbird (Lsyl lgNatC anr) (Lsyl pSuccNat anl)))) ,(which-last 'lraWhichNumStep)))
		(define (cons-tree x) `(2 (2 ,x 2 a 0 . 0) . d))
		(theorem F lraWhichHereStep ((x a d y i set)) #"mz = mz /\ y = pr (lm_pair (lp_two x a) d) (pr x mz) -> lraWhichStep i y" (proof (by decide)))
		(theorem F lraWhichHere ((x a d set)) #"lra_which (lm_pair (lp_two x a) d) x mz"
			`(ax_mp mEqId ,(close-0 'lraWhichAt 'lraWhichHereStep `(,(cons-tree 'x) x . 0))))
		(theorem F lraWhichMoreStep ((v a d x j x1 z1 y i set))
			#"(((((pNat j /\ ~ v = x) /\ x1 = pr d (pr x j)) /\ z1 = pr d (pr x j)) /\ y = pr (lm_pair (lp_two v a) d) (pr x (ms j))) /\ x1 es. i) /\ z1 es. i -> lraWhichStep i y"
			(proof (by decide (sets lpqMsSet))))
		(theorem F lraWhichMore ((v a d x j set)) #"(pNat j /\ ~ v = x) /\ lra_which d x j -> lra_which (lm_pair (lp_two v a) d) x (ms j)"
			`(Lsyl (!! lpiClose x1 z1 y1 i1 (Lsyl (bi2i lraWhichAt) lraWhichMoreStep)) (iand (iand anl (iand anr anr)) (La1i (xSetP ,(tset (cons-tree 'v)) (xSetP xSetS smMsSet))))))

		# -- The same with places from J on
		(def F local lraFrom ((D J X I class) (dummy k set)) wff #"E. k ((lra_which D X k /\ pNat k) /\ I = pAdd J k)")
		(theorem F lraSumC ((I J K L class)) #"K = L -> (I = pAdd J K <-> I = pAdd J L)" (proof (by congr)))
		(theorem F lraFromIn ((D J X I class) (k set)) #"(lra_which D X k /\ pNat k) /\ I = pAdd J k -> lraFrom D J X I"
			`(!! xPut k1 xSetS (iand (iand (mpbird (Lsyl lraWhichC (iand ,refl (iand ,refl anr))) ,(down (fst 'anl))) (mpbird (Lsyl lgNatC anr) ,(down (snd 'anl))))
				(mpbird (Lsyl lraSumC anr) ,(down 'anr)))))
		(theorem F lraAtZero ((J I class)) #"pNat J /\ I = pAdd J mz -> I = J" (proof (by lia :cert ((0 1)))))
		(theorem F lraAtNext ((J K I class)) #"(pNat J /\ pNat K) /\ I = pAdd J (ms K) -> I = pAdd (ms J) K" (proof (by lia :cert ((0 1)))))
		(theorem F lraAtBack ((J K I class)) #"(pNat J /\ pNat K) /\ I = pAdd (ms J) K -> I = pAdd J (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F lraNotHere ((J K I class)) #"(pNat J /\ pNat K) /\ I = pAdd J (ms K) -> ~ I = J" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F lraFromZero ((J class)) #"pNat J -> J = pAdd J mz" (proof (by lia)))
		(theorem F lraZeroFrom ((J class)) #"pNat J -> J = pAdd mz J" (proof (by lia)))
		(theorem F lraZeroBack ((J I class)) #"pNat J /\ I = pAdd mz J -> J = I" (proof (by lia :cert ((0 -1)))))
		(theorem F lraFromCons ((v a d x i j set))
			#"pNat j /\ lraFrom (lm_pair (lp_two v a) d) j x i -> (x = v /\ i = j) \/ (lraFrom d (ms j) x i /\ (~ i = j /\ ~ v = x))"
			(open 'anr (list '(k1)
				(cases* `(Lsyl lraWhichCons ,(fst (fst 'anr)))
					`(orld (iand ,(fst 'anr) (Lsyl lraAtZero (iand ,(fst (up 2)) (mpbid (Lsyl lraSumC ,(snd 'anr)) ,(snd (at 2 1)))))))
					(open 'anr (list '(k2)
						(let ((nats `(iand ,(fst (up 3)) ,(fst (snd (fst 'anr))))) (is `(mpbid (Lsyl lraSumC ,(snd 'anr)) ,(snd (at 3 1)))))
							`(orrd (iand (Lsyl lraFromIn (iand(iand ,(fst (fst 'anr)) ,(fst (snd (fst 'anr)))) (Lsyl lraAtNext (iand ,nats ,is))))
								(iand (Lsyl lraNotHere (iand ,nats ,is)) ,(snd (snd (fst 'anr)))))))))))))
		(theorem F lraFromHere ((x a d j set)) #"pNat j -> lraFrom (lm_pair (lp_two x a) d) j x j"
			`(!! xPut k1 ,(num-set 0) (iand (iand
				(mpbird (Lsyl lraWhichC (iand ,refl (iand ,refl anr))) (La1i lraWhichHere))
				(mpbird (Lsyl lgNatC anr) (La1i pZeroNat))) (mpbird (Lsyl lraSumC anr) ,(down 'lraFromZero)))))
		(theorem F lraFromPast ((v a d x i j set)) #"(pNat j /\ ~ v = x) /\ lraFrom d (ms j) x i -> lraFrom (lm_pair (lp_two v a) d) j x i"
			(open 'anr (list '(k2)
				(let ((nat (snd (fst 'anr))))
					`(!! xPut k1 smMsSet (iand (iand
						(mpbird (Lsyl lraWhichC (iand ,refl (iand ,refl anr))) ,(down `(Lsyl lraWhichMore (iand (iand ,nat ,(snd (fst (up 1)))) ,(fst (fst 'anr))))))
						(mpbird (Lsyl lgNatC anr) ,(down `(Lsyl pSuccNat ,nat))))
						(mpbird (Lsyl lraSumC anr) ,(down `(Lsyl lraAtBack (iand (iand ,(fst (fst (up 1))) ,nat) ,(snd 'anr)))))))))))

		# -- Maps with 1 entry more
		(theorem F lraOnlySet ((J R V class) (k set)) #"lwxOnly J R V -> lwxOnlyAt J R V k" (use-all '(k1) '(k) 'lwxOnlyAtC))
		(theorem F lraOnlyKeyC ((I J R V class)) #"I = J -> (lwxOnly I R V <-> lwxOnly J R V)" (proof (by congr)))
		(theorem F lraOnlyHere ((I J R V class) (h #"xSet J")) #"I = J -> lwxOnly I (yb_set R J V) V"
			`(mpbird lraOnlyKeyC (La1i (!! ax_gen k1
				(ibii (Lsyl (eori anr (sylc absurd anl ,refl)) (bi1i (smSetAt h xSetS))) (Lsyl (bi2i (smSetAt h xSetS)) (orld (iand ,refl Lid))))))))
		(theorem F lraOnlyMiss ((X Y R V W class) (h #"xSet X")) #"~ X = Y /\ lwxOnly X R V -> lwxOnly X (yb_set R Y W) V"
			`(!! iald k1 (bitrd (La1i (smSetAt h xSetS))
				(bitrd (ibid (exp ,(cases* 'anr `(sylc absurd ,(fst (up 2)) ,(fst 'anr)) (snd 'anr))) (exp (orrd (iand ,(fst 'anl) anr)))) (Lsyl lraOnlySet anr)))))
		(theorem F lraOnlyNamed ((R class) (x q e set)) #"lwxOnly x R (pr q e) -> x ec. lt_names R"
			`(Lsyl sx_elAt (Lsyl (bi2i (!! lnNamesAt v1 xSetS)) (!! xPut v1 (xSetP xSetS xSetS)
				(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(down `(mpbird lwxOnlyOf ,refl)))))))
		(theorem F lraNoNames () #"mz = lt_names mz"
			'(!! ax_gen x (ibii (Lsyl (ax_mp lnNot0 absurd) sx_elOf) (Lsyl (ax_mp (lnNames0 xSetS) absurd) sx_elOf))))

		# -- Of the lambdas D, which begin at place J of the group R, each was read
		(def F local lraReadAs ((B N S R T X I C K Q U D E class)) wff
			(flat #"(lwxOnly I R (pr C K) /\ lwxOnly X T (pr Q E)) /\
				(pr K (lra_read C Q D (lt_both N U) S) e. B /\ lt_expr (lt_both N U) D E)"))
		(theorem F lraReadAsC ((B N S R T X I C K Q U D E A L M V G H class))
			#"C = A /\ (K = L /\ (Q = M /\ (U = V /\ (D = G /\ E = H)))) -> (lraReadAs B N S R T X I C K Q U D E <-> lraReadAs B N S R T X I A L M V G H)" (proof (by congr)))
		(def F local lraRead1 ((B N S R T X I class) (dummy c b q t d e set)) wff "E. c E. b E. q E. t E. d E. e lraReadAs B N S R T X I c b q t d e")
		(theorem F lraRead1C ((B N S R T X I Y J class)) #"X = Y /\ I = J -> (lraRead1 B N S R T X I <-> lraRead1 B N S R T Y J)" (proof (by congr)))
		(def F local lraReadIf ((B N S D J R T X I class)) wff #"lraFrom D J X I -> lraRead1 B N S R T X I")
		(theorem F lraReadIfC ((B N S D J R T X I Y K class)) #"X = Y /\ I = K -> (lraReadIf B N S D J R T X I <-> lraReadIf B N S D J R T Y K)" (proof (by congr)))
		(def F local lraReadAll ((B N S D J R T class) (dummy x i set)) wff #"A. x A. i lraReadIf B N S D J R T x i")
		(theorem F lraReadOf ((B N S D J R T class) (x i set)) #"lraReadAll B N S D J R T -> lraReadIf B N S D J R T x i" (use-all '(x1 i1) '(x i) 'lraReadIfC))
		(theorem F lraFromNameC ((D J X I Y class)) #"X = Y -> (lraFrom D J X I <-> lraFrom D J Y I)" (proof (by congr)))
		(theorem F lraFromIC ((D J X I K class)) #"I = K -> (lraFrom D J X I <-> lraFrom D J X K)" (proof (by congr)))
		(def F local lraIn ((D J I class) (dummy x set)) wff #"E. x lraFrom D J x I")
		(theorem F lraInBy ((D J I class) (x set)) #"lraFrom D J x I -> lraIn D J I" '(!! xPut x1 xSetS (mpbird (Lsyl lraFromNameC anr) anl)))
		(def F local lraKeyIf ((D J R I W class)) wff #"pr I W e. R -> lraIn D J I")
		(theorem F lraKeyIfC ((D J R I W K V class)) #"I = K /\ W = V -> (lraKeyIf D J R I W <-> lraKeyIf D J R K V)" (proof (by congr)))
		(def F local lraKeys ((D J R class) (dummy i w set)) wff #"A. i A. w lraKeyIf D J R i w")
		(theorem F lraKeysOf ((D J R class) (i w set)) #"lraKeys D J R -> lraKeyIf D J R i w" (use-all '(i1 w1) '(i w) 'lraKeyIfC))
		# the new lambda, and those before it
		(theorem F lraNewName ((T class) (x v q e set)) #"~ x ec. lt_names T /\ lwxOnly v T (pr q e) -> ~ x = v"
			`(Lsyl inot (exp (sylc absurd ,(fst (up 1)) (mpbird (Lsyl (Lsyl xClel (bi1i mSetEq)) anr) ,(down '(Lsyl lraOnlyNamed anr)))))))
		(theorem F lraReadPut ((B N S R T V W class) (x v i j set))
			#"(~ i = j /\ ~ x = v) /\ lraRead1 B N S R T x i -> lraRead1 B N S (yb_set R j V) (yb_set T v W) x i"
			`(Lmpd anr ,(foldr (λ (x p) `(!! eximd ,x ,p))
				`(exp (iand (iand (Lsyl (lraOnlyMiss xSetS) (iand ,(fst (fst (up 1))) ,(fst (fst 'anr)))) (Lsyl (lraOnlyMiss xSetS) (iand ,(snd (fst (up 1))) ,(snd (fst 'anr))))) ,(snd 'anr)))
				'(c1 b1 q1 t1 d1 e1))))
		(theorem F lraReadNamed ((B N S R T class) (x i set)) #"lraRead1 B N S R T x i -> x ec. lt_names T"
			(open 'Lid (list '(c1 b1 q1 t1 d1 e1) `(Lsyl lraOnlyNamed ,(snd (fst 'anr))))))
		(theorem F lraReadNew ((B R T class) (n s x v i j c b q t d e set))
			#"(x = v /\ i = j) /\ (pr b (lra_read c q d (lt_both n t) s) e. B /\ lt_expr (lt_both n t) d e) -> lraRead1 B n s (yb_set R j (pr c b)) (yb_set T v (pr q e)) x i"
			(foldr (λ (x p) `(!! xPut ,x xSetS ,p))
				`(mpbird (Lsyl lraReadAsC (iand ,(at 6 1) (iand ,(at 6 2) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6)))))))
					,(downs 6 `(iand (iand (Lsyl (lraOnlyHere xSetS) ,(snd 'anl)) (Lsyl (lraOnlyHere xSetS) ,(fst 'anl))) anr)))
				'(c1 b1 q1 t1 d1 e1)))

		# -- What the lambdas D are, when all that waits means something
		(def F local lraGoodAs ((P B O N S D J R V I G class)) wff
			#"((lraNamed V G /\ lt_lambdas N D G) /\ (lraReadAll B N S D J R G /\ lraKeys D J R)) /\ lraSays P B (lraAt I O N S)")
		(theorem F lraGoodAsC ((P B O N S D J R V I G H class)) #"G = H -> (lraGoodAs P B O N S D J R V I G <-> lraGoodAs P B O N S D J R V I H)" (proof (by congr)))
		(def F local lraGood ((P B O N S D J R V I class) (dummy g set)) wff #"E. g lraGoodAs P B O N S D J R V I g")
		(theorem F lraLamsNone ((P B class) (o n s j p set)) #"pNat j /\ lraSays P B (lraAt p o n s) -> lraGood P B o n s lm_nil j mz mz p"
			`(!! xPut g1 ,(num-set 0) (mpbird (Lsyl lraGoodAsC anr) ,(down
				`(iand (iand (La1i (iani lraNoNames lraNoLambdas))
						(iand (!! iald x1 (!! iald i1 (exp ,(open 'anr (list '(k1) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lraWhichNone ,(fst (fst 'anr)))))))))
							(!! iald i1 (!! iald w1 (exp (sylc absurd (La1i lnNot0) anr))))))
					anr)))))
		(theorem F lraLamsMore ((P B class) (o n s d j r v x a k c q m t e p set))
			(str #"((pNat j /\ (lt_free x /\ ~ x e. v)) /\ lra_lam a c q m t e) /\ lraGood P B o n s d (ms j) r v (pr (lra_body k c q m t e) p) -> "
				"lraGood P B o n s (lm_pair (lp_two x a) d) j (yb_set r j (pr c k)) (lt_add v x) p")
			(open 'anr (list '(g1)
				(let ((item `(Lsyl lraBodyItem ,(snd 'anr))))
					(open (snd (fst item)) (list '(e1 j1)
						(open (snd (fst (up 2))) (list '(p1)
							(let*
								((side (fst (fst (up 3)))) (nat (fst side)) (good (fst (at 3 1))) (named (fst (fst good))) (all (fst (snd good)))
									(read (downs 2 (fst (fst item)))) (text (snd (fst (at 3 2))))
									(new `(Lsyl inot (exp (sylc absurd ,(down (snd (snd side))) (sylc xElR ,(sym (down named)) (Lsyl sx_elOf anr)))))))
								`(!! xPut g2 (smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS))) (mpbird (Lsyl lraGoodAsC anr) ,(down
									`(iand (iand
											(iand ,(tr `(Lsyl lnAddC (iand ,named ,refl)) (sym `(La1i (loNamesPut (xSetP xSetS xSetS)))))
												(Lsyl lraMoreLambdas (iand (iand ,(fst (snd side)) ,new)
													(iand (mpbird (Lsyl lraExprC (iand ,refl (iand ,(fst 'anr) ,refl))) (Lsyl lraLambda (iand ,(fst (snd 'anr)) ,text)))
														,(snd (fst good))))))
											(iand
												(!! iald x2 (!! iald i2 (exp ,(cases* `(Lsyl lraFromCons (iand ,(down nat) anr))
													`(Lsyl lraReadNew (iand anr ,(downs 2 `(iand ,read ,text))))
													`(Lsyl lraReadPut (iand (iand ,(fst (snd 'anr)) (Lsyl (con3 Teqcom) ,(snd (snd 'anr))))
														(Lmpd ,(fst 'anr) (Lsyl lraReadOf ,(downs 2 all)))))))))
												(!! iald i2 (!! iald w2 (exp ,(cases* `(Lsyl (bi1i (smSetAt xSetS xSetS)) anr)
													`(Lsyl lraInBy (mpbird (Lsyl lraFromIC ,(fst 'anr)) (Lsyl lraFromHere ,(downs 2 nat))))
													(open `(Lmpd ,(snd 'anr) (Lsyl lraKeysOf ,(downs 2 (snd (snd good))))) (list '(x2)
														`(Lsyl lraInBy (Lsyl lraFromPast (iand (iand ,(downs 3 nat)
																(Lsyl inot (exp (sylc absurd ,(downs 4 new) (mpbird (Lsyl (Lsyl xClel (bi1i mSetEq)) anr)
																	,(down `(Lsyl lraReadNamed (Lmpd anr (Lsyl lraReadOf ,(downs 3 all))))))))))
															anr)))))))))))
										,(downs 2 (snd item)))))))))))))))

		# -- By induction over the list
		(def F local lraLamsStep ((i y set) (dummy d j r v p q x a n c e t s o set)) wff lams-rule)
		(theorem F lraLamsStepC ((i y j x set)) #"i = j /\ y = x -> (lraLamsStep i y <-> lraLamsStep j x)" (proof (by congr)))
		(theorem F lraLamsAt ((i y set)) #"iterEdge i y lra_lamsRule <-> lraLamsStep i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14) (step-at 'lraLamsStepC)))
		(def F local lraLamsIf ((P B O N S Y D J R V I Q class)) wff
			#"Y = pr (pr D J) (pr (pr R V) (pr I Q)) /\ lraSays P B (lraAt Q O N S) -> lraGood P B O N S D J R V I")
		(theorem F lraLamsIfC ((P B O N S Y D J R V I Q C K T W U X class))
			#"D = C /\ (J = K /\ (R = T /\ (V = W /\ (I = U /\ Q = X)))) -> (lraLamsIf P B O N S Y D J R V I Q <-> lraLamsIf P B O N S Y C K T W U X)" (proof (by congr)))
		(def F local lraLamsIfs ((P B O N S Y class) (dummy d j r v i q set)) wff "A. d A. j A. r A. v A. i A. q lraLamsIf P B O N S Y d j r v i q")
		(def F local lraLamsAre ((P B O N S class) (dummy y set)) class "{y | lraLamsIfs P B O N S y}")
		(theorem F lraLamsIfsC ((P B O N S Y X class)) #"Y = X -> (lraLamsIfs P B O N S Y <-> lraLamsIfs P B O N S X)" (proof (by congr)))
		(theorem F lraLamsIfsAt ((P B O N S Y class) (d j r v i q set)) #"lraLamsIfs P B O N S Y -> lraLamsIf P B O N S Y d j r v i q"
			(use-all '(d1 j1 r1 v1 i1 q1) '(d j r v i q) 'lraLamsIfC))
		(theorem F lraLamsOf ((P B O N S Y class)) #"Y e. lraLamsAre P B O N S -> lraLamsIfs P B O N S Y" '(!! sx_abE y v lraLamsIfsC))
		(theorem F lraLamsIn ((P B O N S class) (y set)) #"lraLamsIfs P B O N S y -> y ec. lraLamsAre P B O N S" '(bi2i (ax_mp mEqId (!! indBeta y1 lraLamsIfsC))))
		(theorem F lraLamsOne ((P B class) (o n s d j r v i q set))
			#"pr (pr d j) (pr (pr r v) (pr i q)) e. lraLamsAre P B o n s /\ lraSays P B (lraAt q o n s) -> lraGood P B o n s d j r v i"
			`(Lmpd (iand ,refl anr) (Lsyl lraLamsIfsAt (Lsyl lraLamsOf anl))))
		(define F
			(fold (over-classes '(P B)) F
				(list (list 'lraLamsOne '(o n s d j r v i q)
					#"pr (pr d j) (pr (pr r v) (pr i q)) e. lraLamsAre P B o n s /\ lraSays P B (lraAt q o n s) -> lraGood P B o n s d j r v i"))))
		(theorem F lraLamsRest ((P B class) (o n s d j r v k c q m t e p w set))
			(str #"pr (pr d (ms j)) (pr (pr r v) (pr (pr (lra_body k c q m t e) p) w)) e. lraLamsAre P B o n s /\ lraSays P B (lraAt w o n s) -> "
				"lraGood P B o n s d (ms j) r v (pr (lra_body k c q m t e) p)")
			`(lraLamsOneAt xSetS xSetS xSetS xSetS smMsSet xSetS xSetS ,(tset '((5 k (c . q) (m . t) . e) . p)) xSetS))
		(theorem F lraLamC ((A C Q R T D B E U V W H class)) #"A = B /\ (C = E /\ (Q = U /\ (R = V /\ (T = W /\ D = H)))) -> (lra_lam A C Q R T D <-> lra_lam B E U V W H)" (proof (by congr)))
		(theorem F lraSaysC ((P B Y X class)) #"Y = X -> (lraSays P B Y <-> lraSays P B X)" (proof (by congr)))
		(theorem F lraGoodC ((P B O N S D J R V I C K T W U class))
			#"D = C /\ (J = K /\ (R = T /\ (V = W /\ I = U))) -> (lraGood P B O N S D J R V I <-> lraGood P B O N S C K T W U)" (proof (by congr)))
		(theorem F lraLamsNext ((P B class) (i y o n s d j r v p q set) (bound z set))
			#"(A. z (z es. i -> z ec. lraLamsAre P B o n s) /\ lraLamsStep i y) /\ (y = pr (pr d j) (pr (pr r v) (pr p q)) /\ lraSays P B (lraAt q o n s)) -> lraGood P B o n s d j r v p"
			(proof (by decide lraGood lraSays lra_lam lt_free (through lraLamsRest lraLamsMore) (back lraLamsNone) (sets lpqMsSet) (same lraGoodC lraSaysC lraLamC))))
		(theorem F lraLamsAll ((P B Y class) (o n s set)) #"sx_ind lra_lamsRule Y -> Y e. lraLamsAre P B o n s"
			`(!! sx_indInd2 i y z (exp (Lsyl lraLamsIn (!! iald d (!! iald j (!! iald r (!! iald v (!! iald p (!! iald q (exp
				(Lsyl (!! lraLamsNext z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lraLamsAt) ,(snd 'anl))) anr)))))))))))))
		(theorem F lraLamsGood ((P B class) (d j r v i q o n s set)) #"lra_lams d j r v i q /\ lraSays P B (lraAt q o n s) -> lraGood P B o n s d j r v i"
			'(Lsyl lraLamsOne (anim1 lraLamsAll)))
		(define F
			(fold (over-classes '(P B)) F
				(list (list 'lraLamsGood '(d j r v i q o n s) #"lra_lams d j r v i q /\ lraSays P B (lraAt q o n s) -> lraGood P B o n s d j r v i"))))

		# -- The group that the loop goes on in
		(def F local lraGroupHas ((P B R D N V S I O class) (dummy g set)) wff
			(flat #"E. g (((lraNamed V g /\ lt_lambdas (lt_both N V) D g) /\ (lraMates B R D N V S g /\ lraAll D R)) /\
				lraSays P B (lraAt I O (lt_both N V) (lra_group R D N V S)))"))
		(theorem F lraGroupGood ((P B class) (r d n v s i q o set))
			#"lra_lams d mz r v i q /\ lraSays P B (lraAt q o (lt_both n v) (lra_group r d n v s)) -> lraGroupHas P B r d n v s i o"
			(let ((nat '(Lsyl lraWhichNat anr)))
				`(Lmpd (lraLamsGoodAt xSetS ,(num-set 0) xSetS xSetS xSetS xSetS xSetS (lnBothSet xSetS xSetS) ,(tset '((2 (r . d) n . v) . s)))
					(!! eximd g1 (exp (iand (iand ,(fst (fst 'anr)) (iand
							(!! iald x1 (!! iald j1 (exp (Lmpd (Lsyl lraFromIn (iand (iand anr ,nat) (Lsyl lraZeroFrom ,nat))) (Lsyl lraReadOf ,(down (fst (snd (fst 'anr)))))))))
							(!! iald i1 (!! iald w1 (exp ,(open `(Lmpd anr (Lsyl lraKeysOf ,(down (snd (snd (fst 'anr)))))) (list '(x1)
								(open 'anr (list '(k1)
									`(!! xPut x2 xSetS (mpbird (Lsyl lraWhichC (iand ,refl (iand anr ,(sym (down `(Lsyl lraZeroBack (iand ,(snd (fst 'anr)) ,(snd 'anr))))))))
										,(down (fst (fst 'anr)))))))))))))) ,(snd 'anr)))))))
	))
