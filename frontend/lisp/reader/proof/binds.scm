# The names of the second loop: the level and the place of each symbol are those that the scope has for it
(define-library (frontend lisp reader proof binds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp reader proof rounds) ruled with-class in-class)
		(prefix (only (frontend lisp reader proof lams) F) frontend/lisp/reader/proof/lams:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/binds"))
		(import-unit F frontend/lisp/reader/proof/lams:F)
		(def F lrl_named ((L N S X K J class) (dummy i set)) wff
			#"(K = mz /\ ~ X e. N) \/ ((~ K = mz /\ X e. N) /\ E. i ((pNat i /\ pNat K) /\ (pAdd K i = L /\ lra_at S X i J)))")
		(def F lrl_names ((B L N S class) (dummy x k j set)) wff #"A. x A. k A. j (pr x (pr k j) e. B -> lrl_named L N S x k j)")
		(def F lrl_after ((A B L W class) (dummy x k j set)) wff
			#"A. x A. k A. j (pr x (pr k j) e. A -> (k = L /\ pr x j e. W) \/ (pr x (pr k j) e. B /\ ~ x e. lt_names W))")
		(def F lrl_bound ((D J Q C R T W class)) class "pr (pr D J) (pr (pr Q (pr C R)) (pr T W))")
		(define bound-rule
			(flat #"E. j (pNat j /\ y = lrl_bound lm_nil j lm_qEnd (ll_count mz mz) lm_qEnd mz mz) \/
				E. j E. x ((pNat j /\ lt_free x) /\ y = lrl_bound x j (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) (lt_add mz x) (yb_set mz x j)) \/
				E. j E. x E. d E. q E. o E. n E. r E. t E. w ((lrl_bound d (ms j) q (ll_count o n) r t w e. i /\ ((pNat j /\ pNat n) /\ (lt_free x /\ ~ x e. t))) /\
					y = lrl_bound (lm_pair x d) j (lm_qArg x q) (ll_count o (ms n)) (lm_qArg x r) (lt_add t x) (yb_set w x j))"))
		(def F lrl_boundRule ((dummy i y j x d q o n r t w set)) class (str "relationClass i y (" bound-rule ")"))
		(def F local lrlBoundEdge ((i y set) (dummy j x d q o n r t w set)) wff bound-rule)
		(def F lrl_binds ((D J Q C R T W class)) wff "sx_ind lrl_boundRule (lrl_bound D J Q C R T W)")
		(def F lrl_mate ((D J V W class)) class "pr (pr D J) (pr V W)")
		(define mate-rule
			(flat #"E. j (pNat j /\ y = lrl_mate lm_nil j mz mz) \/
				E. j E. x E. a E. d E. v E. w ((lrl_mate d (ms j) v w e. i /\ (pNat j /\ (lt_free x /\ ~ x e. v))) /\
					y = lrl_mate (lm_pair (lp_two x a) d) j (lt_add v x) (yb_set w x j))"))
		(def F lrl_mateRule ((dummy i y j x a d v w set)) class (str "relationClass i y (" mate-rule ")"))
		(def F local lrlMateEdge ((i y set) (dummy j x a d v w set)) wff mate-rule)
		(def F lrl_mates ((D J V W class)) wff "sx_ind lrl_mateRule (lrl_mate D J V W)")
		(define F (ruled F "lrlBound" '() "lrlBoundEdge" "lrl_boundRule" '(lt_free) '() 'd1 'd2 'd3 'd4 'd5 'd6 'd7 'd8 'd9))
		(define F (ruled F "lrlMate" '() "lrlMateEdge" "lrl_mateRule" '(lt_free) '() 'd1 'd2 'd3 'd4 'd5 'd6))

		# -- A scope finds a name
		(define at-step '(:steps (by decide lra_gives lra_keeps lra_which (sets lpqMsSet) (same lraGivesC lraKeepsC lraWhichC))))
		(theorem F lrlGivesStep ((q s x j y i set)) #"lra_gives q x j /\ y = pr (pr (lpr_args q s) x) (pr mz j) -> lraAtStep i y" at-step)
		(theorem F lrlAtGives ((q s x j set)) "lra_gives q x j -> lra_at (lpr_args q s) x mz j" (close-0 'lraAtAt 'lrlGivesStep '((((0 . q) . s) . x) 0 . j)))
		(theorem F lrlWhichStep ((r d n v s x j y i set)) #"lra_which d x j /\ y = pr (pr (lra_group r d n v s) x) (pr mz j) -> lraAtStep i y" at-step)
		(theorem F lrlAtWhich ((r d n v s x j set)) "lra_which d x j -> lra_at (lra_group r d n v s) x mz j"
			(close-0 'lraAtAt 'lrlWhichStep '((((2 (r . d) n . v) . s) . x) 0 . j)))
		(theorem F lrlKeepsStep ((q s x j k m u z y i set))
			(flat #"(((((lra_keeps q x /\ (pNat k /\ m = ms k)) /\ u = pr (pr s x) (pr k j)) /\ z = pr (pr s x) (pr k j)) /\ y = pr (pr (lpr_args q s) x) (pr m j)) /\ u es. i) /\ z es. i ->
				lraAtStep i y") at-step)
		(theorem F lrlAtKeeps ((q s x j k m set)) #"lra_at s x k j /\ (lra_keeps q x /\ (pNat k /\ m = ms k)) -> lra_at (lpr_args q s) x m j"
			(close-1 'lraAtAt 'lrlKeepsStep '((((0 . q) . s) . x) m . j) 'anr 'anl))
		(theorem F lrlPastStep ((r d n v s x j k m u z y i set))
			(flat #"(((((~ x e. v /\ (pNat k /\ m = ms k)) /\ u = pr (pr s x) (pr k j)) /\ z = pr (pr s x) (pr k j)) /\ y = pr (pr (lra_group r d n v s) x) (pr m j)) /\ u es. i) /\ z es. i ->
				lraAtStep i y") at-step)
		(theorem F lrlAtPast ((r d n v s x j k m set)) #"lra_at s x k j /\ (~ x e. v /\ (pNat k /\ m = ms k)) -> lra_at (lra_group r d n v s) x m j"
			(close-1 'lraAtAt 'lrlPastStep '((((2 (r . d) n . v) . s) . x) m . j) 'anr 'anl))

		# -- Places from J on, for the parameters R as for the list D of lambdas
		(def F local lrlFrom ((J R X K class) (dummy i set)) wff #"E. i (pNat i /\ (K = pAdd J i /\ lra_gives R X i))")
		(def F local lrlFromAt ((J R X K I class)) wff #"pNat I /\ (K = pAdd J I /\ lra_gives R X I)")
		(theorem F lrlFromC ((J R X K I H class)) "I = H -> (lrlFromAt J R X K I <-> lrlFromAt J R X K H)" (proof (by congr)))
		(theorem F lrlFromIn ((J R X K I class) (h "xSet I")) "lrlFromAt J R X K I -> lrlFrom J R X K" `(!! xPut i1 h (mpbird (Lsyl lrlFromC anr) anl)))
		(def F local lrlHas ((W X class) (dummy k set)) wff "E. k pr X k e. W")
		(def F local lrlPlacedAt ((J R T W X K class)) wff
			#"((X e. T -> lrlHas W X) /\ (~ X e. T -> lra_keeps R X)) /\ (pr X K e. W -> X e. T /\ lrlFrom J R X K)")
		(def F local lrlPlaced ((J R T W class) (dummy x k set)) wff "A. x A. k lrlPlacedAt J R T W x k")
		(theorem F lrlPlacedC ((J R T W X K Y L class)) #"X = Y /\ K = L -> (lrlPlacedAt J R T W X K <-> lrlPlacedAt J R T W Y L)" (proof (by congr)))
		(theorem F lrlPlacedOf ((J R T W class) (x k set)) "lrlPlaced J R T W -> lrlPlacedAt J R T W x k" (use-all '(x1 k1) '(x k) 'lrlPlacedC))
		(theorem F lrlPlacedSame ((J R T W class) (x set)) "lrlPlaced J R T W -> lrlPlacedAt J R T W x x" (use-all '(x1 k1) '(x x) 'lrlPlacedC))
		(theorem F lrlPlacedKeeps ((J R T W class) (x set)) #"lrlPlaced J R T W /\ ~ x e. T -> lra_keeps R x" '(Lmpd anr (Lsyl anr (Lsyl anl (Lsyl lrlPlacedSame anl)))))
		(define none '(sylc absurd (La1i lnNot0) Lid))
		(theorem F lrlPlacedNone ((J class)) "lrlPlaced J lm_qEnd mz mz" `(!! ax_gen x (!! ax_gen k (iani (iani ,none (La1i lwxKeepsEnd)) ,none))))
		(define (no-more eq) `(sylc absurd ,(downs 2 'anr) ,eq))
		(define in-set '(bi2i (smSetAt xSetS xSetS)))
		(define out-set '(bi1i (smSetAt xSetS xSetS)))
		(define in-names '(bi2i (lnAddAt xSetS)))
		(define out-names '(bi1i (lnAddAt xSetS)))
		(define (absent p) `(mtand ,p (Lsyl ,in-names (orld anr))))
		(theorem F lrlHereC ((X Y R class)) "X = Y -> (lra_gives R X mz <-> lra_gives R Y mz)" (proof (by congr)))
		(theorem F lrlPlacedMore ((r t w x j a k set)) #"(lrlPlaced (ms j) r t w /\ pNat j) /\ ~ x e. t -> lrlPlacedAt j (lm_qArg x r) (lt_add t x) (yb_set w x j) a k"
			(let ((there `(Lsyl lrlPlacedOf ,(fst (fst 'anl)))) (names `(Lsyl lrlPlacedSame ,(fst (fst 'anl)))))
				`(casesda
					(iand
						(iand
							(exp (!! xPut k1 xSetS (Lsyl ,in-set (orld (iand ,(downs 2 'anr) anr)))))
							(exp (sylc absurd anr (Lsyl ,in-names (orrd ,(down 'anr))))))
						(exp ,(cases* `(Lsyl ,out-set anr)
							`(iand (Lsyl ,in-names (orrd ,(downs 2 'anr)))
								(Lsyl (lrlFromIn ,(num-set 0)) (iand (La1i pZeroNat) (iand
									,(tr (snd 'anr) (downs 3 '(Lsyl lraFromZero (Lsyl anr anl))))
									(mpbird (Lsyl lrlHereC ,(downs 2 'anr)) ,(downs 3 '(Lsyl (!! lwqReadFirst a1 g1 h1) (Lsyl lrlPlacedKeeps (anim1 anl)))))))))
							`(sylc absurd ,(fst 'anr) ,(downs 2 'anr)))))
					(iand
						(iand
							(exp ,(cases* `(Lsyl ,out-names anr)
								(open `(Lmpd anr ,(downs 2 (fst (fst names))))
									(list '(k1) (ex '(k1) `(Lsyl ,in-set (orrd (iand ,(downs 3 'anr) anr))))))
								(no-more 'anr)))
							(exp (Lsyl (lwxKeepsArg xSetS) (iand ,(down 'anr) (Lmpd ,(absent 'anr) ,(down (snd (fst names))))))))
						(exp ,(cases* `(Lsyl ,out-set anr)
							(no-more (fst 'anr))
							(let ((old `(Lmpd ,(snd 'anr) ,(downs 2 (snd there)))))
								`(iand (Lsyl ,in-names (orld ,(fst old)))
									,(open (snd old) (list '(i1)
										`(Lsyl (lrlFromIn smMsSet) (iand (Lsyl pSuccNat ,(fst 'anr)) (iand
											(Lsyl lraAtBack (iand (iand ,(downs 4 '(Lsyl anr anl)) ,(fst 'anr)) ,(fst (snd 'anr))))
											(Lsyl (!! lwqReadNext a1 g1 h1) (iand ,(fst 'anr) ,(snd (snd 'anr)))))))))))))))))
		(def F local lrlMatedFrom ((J D X K class) (dummy i set)) wff #"E. i (pNat i /\ (K = pAdd J i /\ lra_which D X i))")
		(def F local lrlMatedBy ((J D X K I class)) wff #"pNat I /\ (K = pAdd J I /\ lra_which D X I)")
		(theorem F lrlMatedByC ((J D X K I H class)) "I = H -> (lrlMatedBy J D X K I <-> lrlMatedBy J D X K H)" (proof (by congr)))
		(theorem F lrlMatedIn ((J D X K I class) (h "xSet I")) "lrlMatedBy J D X K I -> lrlMatedFrom J D X K" `(!! xPut i1 h (mpbird (Lsyl lrlMatedByC anr) anl)))
		(def F local lrlMatedAt ((J D V W X K class)) wff #"(X e. V -> lrlHas W X) /\ (pr X K e. W -> X e. V /\ lrlMatedFrom J D X K)")
		(def F local lrlMated ((J D V W class) (dummy x k set)) wff "A. x A. k lrlMatedAt J D V W x k")
		(theorem F lrlMatedC ((J D V W X K Y L class)) #"X = Y /\ K = L -> (lrlMatedAt J D V W X K <-> lrlMatedAt J D V W Y L)" (proof (by congr)))
		(theorem F lrlMatedOf ((J D V W class) (x k set)) "lrlMated J D V W -> lrlMatedAt J D V W x k" (use-all '(x1 k1) '(x k) 'lrlMatedC))
		(theorem F lrlMatedSame ((J D V W class) (x set)) "lrlMated J D V W -> lrlMatedAt J D V W x x" (use-all '(x1 k1) '(x x) 'lrlMatedC))
		(theorem F lrlMatedNone ((J class)) "lrlMated J lm_nil mz mz" `(!! ax_gen x (!! ax_gen k (iani ,none ,none))))
		(theorem F lrlFirstC ((X Y D class)) "X = Y -> (lra_which D X mz <-> lra_which D Y mz)" (proof (by congr)))
		(theorem F lrlMatedMore ((d v w x b j a k set))
			#"(lrlMated (ms j) d v w /\ pNat j) /\ ~ x e. v -> lrlMatedAt j (lm_pair (lp_two x b) d) (lt_add v x) (yb_set w x j) a k"
			(let ((there `(Lsyl lrlMatedOf ,(fst (fst 'anl)))) (names `(Lsyl lrlMatedSame ,(fst (fst 'anl)))))
				`(casesda
					(iand
						(exp (!! xPut k1 xSetS (Lsyl ,in-set (orld (iand ,(downs 2 'anr) anr)))))
						(exp ,(cases* `(Lsyl ,out-set anr)
							`(iand (Lsyl ,in-names (orrd ,(downs 2 'anr)))
								(Lsyl (lrlMatedIn ,(num-set 0)) (iand (La1i pZeroNat) (iand
									,(tr (snd 'anr) (downs 3 '(Lsyl lraFromZero (Lsyl anr anl))))
									(mpbird (Lsyl lrlFirstC ,(downs 2 'anr)) (La1i lraWhichHere))))))
							`(sylc absurd ,(fst 'anr) ,(downs 2 'anr)))))
					(iand
						(exp ,(cases* `(Lsyl ,out-names anr)
							(open `(Lmpd anr ,(downs 2 (fst names)))
								(list '(k1) (ex '(k1) `(Lsyl ,in-set (orrd (iand ,(downs 3 'anr) anr))))))
							(no-more 'anr)))
						(exp ,(cases* `(Lsyl ,out-set anr)
							(no-more (fst 'anr))
							(let ((old `(Lmpd ,(snd 'anr) ,(downs 2 (snd there)))))
								`(iand (Lsyl ,in-names (orld ,(fst old)))
									,(open (snd old) (list '(i1)
										`(Lsyl (lrlMatedIn smMsSet) (iand (Lsyl pSuccNat ,(fst 'anr)) (iand
											(Lsyl lraAtBack (iand (iand ,(downs 4 '(Lsyl anr anl)) ,(fst 'anr)) ,(fst (snd 'anr))))
											(Lsyl lraWhichMore (iand (iand ,(fst 'anr) (mtand ,(downs 3 'anr) ,(sym 'anr))) ,(snd (snd 'anr)))))))))))))))))

		# -- By induction, all parameters and all lambdas
		(define F (fold (over-classes '()) F (list (list 'lrlPlacedMore '(r t w x j a k)
			#"(lrlPlaced (ms j) r t w /\ pNat j) /\ ~ x e. t -> lrlPlacedAt j (lm_qArg x r) (lt_add t x) (yb_set w x j) a k"))))
		(def F local lrlBoundIs ((D J Q C R T W class)) wff #"(lt_params D Q T /\ lpg_takes Q C R) /\ lrlPlaced J R T W")
		(theorem F lrlBoundIsC ((D J Q C R T W D2 J2 Q2 C2 R2 T2 W2 class))
			#"D = D2 /\ (J = J2 /\ (Q = Q2 /\ (C = C2 /\ (R = R2 /\ (T = T2 /\ W = W2))))) -> (lrlBoundIs D J Q C R T W <-> lrlBoundIs D2 J2 Q2 C2 R2 T2 W2)" (proof (by congr)))
		(theorem F lrlBoundNone ((j set)) "pNat j -> lrlBoundIs lm_nil j lm_qEnd (ll_count mz mz) lm_qEnd mz mz"
			'(La1i (iani (iani lwqParamsNone lwcTakesEnd) lrlPlacedNone)))
		(define mz-set (tset 0))
		(theorem F lrlBoundRest ((j x set)) #"pNat j /\ lt_free x -> lrlBoundIs x j (lm_qRest x) (ll_count u1 mz) (lm_qArg x lm_qEnd) (lt_add mz x) (yb_set mz x j)"
			`(iand (iand (Lsyl lwqParamsRest anr) (La1i lwcTakesRest)) (!! iald x1 (!! iald k1 (Lsyl
				(lrlPlacedMoreAt ,(tset '(0 . 0)) ,mz-set ,mz-set xSetS xSetS xSetS xSetS) (iand (iand (La1i lrlPlacedNone) anl) (La1i lnNot0)))))))
		(define more-side #"((pNat j /\ pNat n) /\ (lt_free x /\ ~ x e. t))")
		(theorem F lrlBoundMore ((j x d q o n r t w set)) (str "lrlBoundIs d (ms j) q (ll_count o n) r t w /\\ " more-side
				" -> lrlBoundIs (lm_pair x d) j (lm_qArg x q) (ll_count o (ms n)) (lm_qArg x r) (lt_add t x) (yb_set w x j)")
			`(iand
				(iand (Lsyl lwqParamsMore (iand ,(snd 'anr) ,(fst (fst 'anl)))) (Lsyl lwcTakesArg (iand ,(snd (fst 'anr)) ,(snd (fst 'anl)))))
				(!! iald x1 (!! iald k1 (Lsyl lrlPlacedMore (iand (iand ,(snd 'anl) ,(fst (fst 'anr))) ,(snd (snd 'anr))))))))
		(define bound-tuple (λ (vs) (str "lrl_bound" (foldr (λ (v s) (str " " v s)) "" vs))))
		(define bound-is (λ (vs) (str "lrlBoundIs" (foldr (λ (v s) (str " " v s)) "" vs))))
		(define F (with-class F "lrlBounds" '() '(d j q c r t w) bound-tuple '((d . j) (q c . r) t . w) bound-is))
		(theorem F lrlBoundNext ((d j q o n r t w set)) #"lrl_bound d (ms j) q (ll_count o n) r t w e. lrlBoundsAll -> lrlBoundIs d (ms j) q (ll_count o n) r t w"
			`(!! opsUse k (La1i smMsSet) (!! opsUse c (La1i ,(tset '(o . n)))
				(mpbid (Lsyl lrlBoundIsC (iand ,refl (iand ,(at 2 1) (iand ,refl (iand ,(at 2 2) (iand ,refl (iand ,refl ,refl)))))))
					(Lsyl lrlBoundsUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl ,(at 2 1)) (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(at 2 2) ,refl)) ,refl)) ,refl)) ,(up 2)))))))
		(theorem F lrlBoundsStep ((i y d j q c r t w set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlBoundsAll) /\ lrlBoundEdge i y) /\ y = lrl_bound d j q c r t w -> lrlBoundIs d j q c r t w"
			'(:steps (by decide lrlBoundIs lrlBoundsAll lt_free (through lrlBoundNext lrlBoundMore lrlBoundRest) (back lrlBoundNone) (sets lpqMsSet) (same lrlBoundIsC))))
		(define F (in-class F "lrlBounds" '() '(d j q c r t w) bound-tuple bound-is "lrl_boundRule" 'lrlBoundAt))
		(theorem F pub lrl_bindsAre ((d j q c r t w set)) #"lrl_binds d j q c r t w -> lt_params d q t /\ lpg_takes q c r" '(Lsyl anl lrlBoundsEach))
		(theorem F lrlMatedCs ((J D V W K C B A class)) #"J = K /\ (D = C /\ (V = B /\ W = A)) -> (lrlMated J D V W <-> lrlMated K C B A)" (proof (by congr)))
		(theorem F lrlMatedStart ((j set)) "pNat j -> lrlMated j lm_nil mz mz" '(La1i lrlMatedNone))
		(theorem F lrlMatedNext ((j x a d v w set)) #"lrlMated (ms j) d v w /\ (pNat j /\ (lt_free x /\ ~ x e. v)) -> lrlMated j (lm_pair (lp_two x a) d) (lt_add v x) (yb_set w x j)"
			`(!! iald x1 (!! iald k1 (Lsyl lrlMatedMore (iand (iand anl ,(fst 'anr)) ,(snd (snd 'anr)))))))
		(define mate-tuple (λ (vs) (str "lrl_mate" (foldr (λ (v s) (str " " v s)) "" vs))))
		(define mate-is (λ (vs) (str "lrlMated " (cadr vs) " " (car vs) " " (caddr vs) " " (cadddr vs))))
		(define F (with-class F "lrlMates" '() '(d j v w) mate-tuple '((d . j) v . w) mate-is))
		(theorem F lrlMateNext ((d j v w set)) "lrl_mate d (ms j) v w e. lrlMatesAll -> lrlMated (ms j) d v w"
			`(!! opsUse k (La1i smMsSet) (mpbid (Lsyl lrlMatedCs (iand anr (iand ,refl (iand ,refl ,refl))))
				(Lsyl lrlMatesUse (mpbird (Lsyl lnInC (iand (sylc xPairEq (sylc xPairEq ,refl anr) ,refl) ,refl)) anl)))))
		(theorem F lrlMatesStep ((i y d j v w set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlMatesAll) /\ lrlMateEdge i y) /\ y = lrl_mate d j v w -> lrlMated j d v w"
			'(:steps (by decide lrlMated lrlMatesAll lt_free (through lrlMateNext) (back lrlMatedStart lrlMatedNext) (sets lpqMsSet) (same lrlMatedCs))))
		(define F (in-class F "lrlMates" '() '(d j v w) mate-tuple mate-is "lrl_mateRule" 'lrlMateAt))

		# -- The scope Z is S behind the names T, whose places are W
		(def F local lrlNewAt ((Z T W X J class)) wff #"(X e. T -> lrlHas W X) /\ (pr X J e. W -> X e. T /\ lra_at Z X mz J)")
		(def F local lrlNew ((Z T W class) (dummy x j set)) wff "A. x A. j lrlNewAt Z T W x j")
		(def F local lrlOldAt ((S Z T X I J class)) wff #"(~ X e. T /\ pNat I) /\ lra_at S X I J -> lra_at Z X (ms I) J")
		(def F local lrlOld ((S Z T class) (dummy x i j set)) wff "A. x A. i A. j lrlOldAt S Z T x i j")
		(theorem F lrlNewC ((Z T W X J Y K class)) #"X = Y /\ J = K -> (lrlNewAt Z T W X J <-> lrlNewAt Z T W Y K)" (proof (by congr)))
		(theorem F lrlNewOf ((Z T W class) (x j set)) "lrlNew Z T W -> lrlNewAt Z T W x j" (use-all '(x1 j1) '(x j) 'lrlNewC))
		(theorem F lrlOldC ((S Z T X I J Y K L class)) #"X = Y /\ (I = K /\ J = L) -> (lrlOldAt S Z T X I J <-> lrlOldAt S Z T Y K L)" (proof (by congr)))
		(theorem F lrlOldOf ((S Z T class) (x i j set)) "lrlOld S Z T -> lrlOldAt S Z T x i j" (use-all '(x1 i1 j1) '(x i j) 'lrlOldC))
		(def F local lrlNamesAt ((B L N S X K J class)) wff "pr X (pr K J) e. B -> lrl_named L N S X K J")
		(theorem F lrlNamesC ((B L N S X K J Y H I class)) #"X = Y /\ (K = H /\ J = I) -> (lrlNamesAt B L N S X K J <-> lrlNamesAt B L N S Y H I)" (proof (by congr)))
		(theorem F lrlNamesOf ((B L N S class) (x k j set)) "lrl_names B L N S -> lrlNamesAt B L N S x k j" (use-all '(x1 k1 j1) '(x k j) 'lrlNamesC))
		(def F local lrlAfterAt ((A B L W X K J class)) wff #"pr X (pr K J) e. A -> (K = L /\ pr X J e. W) \/ (pr X (pr K J) e. B /\ ~ X e. lt_names W)")
		(theorem F lrlAfterC ((A B L W X K J Y H I class)) #"X = Y /\ (K = H /\ J = I) -> (lrlAfterAt A B L W X K J <-> lrlAfterAt A B L W Y H I)" (proof (by congr)))
		(theorem F lrlAfterOf ((A B L W class) (x k j set)) "lrl_after A B L W -> lrlAfterAt A B L W x k j" (use-all '(x1 k1 j1) '(x k j) 'lrlAfterC))
		(def F local lrlNamedBy ((L S X K J I class)) wff #"(pNat I /\ pNat K) /\ (pAdd K I = L /\ lra_at S X I J)")
		(theorem F lrlNamedByC ((L S X K J I H class)) "I = H -> (lrlNamedBy L S X K J I <-> lrlNamedBy L S X K J H)" (proof (by congr)))
		(theorem F lrlNamedIn ((L N S X K J I class) (h "xSet I")) #"(~ K = mz /\ X e. N) /\ lrlNamedBy L S X K J I -> lrl_named L N S X K J"
			`(orrd (iand anl (!! xPut i1 h (mpbird (Lsyl lrlNamedByC anr) ,(down 'anr))))))
		(def F local lrlDeep ((L S X K J class) (dummy i set)) wff #"E. i ((pNat i /\ pNat K) /\ (pAdd K i = L /\ lra_at S X i J))")
		(theorem F lrlNamedCases ((L N S X K J class)) #"lrl_named L N S X K J -> (K = mz /\ ~ X e. N) \/ ((~ K = mz /\ X e. N) /\ lrlDeep L S X K J)" 'Lid)
		(theorem F lrlNamedNot ((L N S X K J class)) #"K = mz /\ ~ X e. N -> lrl_named L N S X K J" (with-dummies (i1) 'orl))
		(theorem F lrlTop ((K L class)) #"pNat L /\ K = ms L -> pAdd K mz = ms L" (proof (by lia :cert ((0 1)))))
		(theorem F lrlUp ((K L I class)) #"(pNat I /\ pNat K) /\ pAdd K I = L -> pAdd K (ms I) = ms L" (proof (by lia :cert ((0 1)))))
		(theorem F lrlNewSame ((Z T W class) (x set)) "lrlNew Z T W -> lrlNewAt Z T W x x" (use-all '(x1 j1) '(x x) 'lrlNewC))
		(theorem F lrlNotNew ((Z T W class) (x set) (bound k set)) #"lrlNew Z T W /\ ~ x e. lt_names W -> ~ x e. T"
			`(mtand anr (Lsyl (bi2i (!! lnNamesAt k xSetS)) (Lmpd anr (Lsyl anl (Lsyl lrlNewSame ,(fst 'anl)))))))
		(define in-both '(bi2i (lnBothAt xSetS)))
		(theorem F lrlNamesMore ((A B L N S Z T W class) (x k j set))
			#"((lrl_names B L N S /\ pNat L) /\ (lrlNew Z T W /\ lrlOld S Z T)) /\ lrl_after A B (ms L) W -> lrlNamesAt A (ms L) (lt_both N T) Z x k j"
			`(exp ,(cases* `(Lmpd anr (Lsyl lrlAfterOf (Lsyl anr anl)))
				(let* ((nat-l (downs 2 (snd (fst 'anl)))) (new `(Lmpd ,(snd 'anr) (Lsyl anr (Lsyl lrlNewOf ,(downs 2 (fst (snd 'anl))))))))
					`(Lsyl (lrlNamedIn ,mz-set) (iand
						(iand (mtand (Lsyl pPeano1 ,nat-l) ,(tr (sym (down (fst 'anr))) 'anr)) (Lsyl ,in-both (orrd ,(fst new))))
						(iand (iand (La1i pZeroNat) (mpbird (Lsyl lgNatC ,(fst 'anr)) (Lsyl pSuccNat ,nat-l)))
							(iand (Lsyl lrlTop (iand ,nat-l ,(fst 'anr))) ,(snd new))))))
				(let ((out `(Lsyl (!! lrlNotNew k1) (iand ,(downs 2 (fst (snd 'anl))) ,(snd 'anr)))))
					(open `(Lsyl lrlNamedCases (Lmpd ,(fst 'anr) (Lsyl lrlNamesOf ,(downs 2 (fst (fst 'anl))))))
						(list '() `(Lsyl lrlNamedNot (iand ,(fst 'anr)
							(mtand ,(snd 'anr) ,(cases* '(Lsyl (bi1i (lnBothAt xSetS)) anr) 'anr `(sylc absurd ,(downs 3 out) anr))))))
						(list '() (open (snd 'anr) (list '(i1)
							(let ((nats (fst 'anr)) (is (snd 'anr)))
								`(Lsyl (lrlNamedIn smMsSet) (iand
									(iand ,(down (fst (fst 'anr))) (Lsyl ,in-both (orld ,(down (snd (fst 'anr))))))
									(iand (iand (Lsyl pSuccNat ,(fst nats)) ,(snd nats))
										(iand (Lsyl lrlUp (iand ,nats ,(fst is)))
											(Lmpd (iand (iand ,(downs 2 out) ,(fst nats)) ,(snd is)) (Lsyl lrlOldOf ,(downs 4 (snd (snd 'anl))))))))))))))))))
		(theorem F lrlNamesAll ((A B L N S Z T W class))
			#"((lrl_names B L N S /\ pNat L) /\ (lrlNew Z T W /\ lrlOld S Z T)) /\ lrl_after A B (ms L) W -> lrl_names A (ms L) (lt_both N T) Z"
			'(!! iald x1 (!! iald k1 (!! iald j1 lrlNamesMore))))
		(define F (fold (over-classes '()) F (list
			(list 'lrlAtKeeps '(q s x j k m) #"lra_at s x k j /\ (lra_keeps q x /\ (pNat k /\ m = ms k)) -> lra_at (lpr_args q s) x m j")
			(list 'lrlAtPast '(r d n v s x j k m) #"lra_at s x k j /\ (~ x e. v /\ (pNat k /\ m = ms k)) -> lra_at (lra_group r d n v s) x m j"))))
		(define zero-from `(Lsyl lraZeroBack (iand ,(fst 'anr) ,(fst (snd 'anr)))))
		(theorem F lrlNewArgs ((r s t w set)) "lrlPlaced mz r t w -> lrlNew (lpr_args r s) t w"
			`(!! iald x (!! iald j (iand (Lsyl anl (Lsyl anl lrlPlacedSame)) (exp
				(iand ,(fst '(Lmpd anr (Lsyl anr (Lsyl lrlPlacedOf anl)))) ,(open (snd '(Lmpd anr (Lsyl anr (Lsyl lrlPlacedOf anl)))) (list '(i1)
					`(Lsyl lrlAtGives (mpbid (Lsyl lraGivesC (iand ,refl (iand ,refl ,zero-from))) ,(snd (snd 'anr))))))))))))
		(theorem F lrlOldArgs ((r s t w set)) "lrlPlaced mz r t w -> lrlOld s (lpr_args r s) t"
			`(!! iald x (!! iald i (!! iald j (exp (Lsyl (lrlAtKeepsAt xSetS xSetS xSetS xSetS xSetS smMsSet) (iand ,(snd 'anr)
				(iand (Lsyl lrlPlacedKeeps (iand anl ,(fst (fst 'anr)))) (iand ,(snd (fst 'anr)) ,refl)))))))))
		(theorem F lrlNewGroup ((r d m v s w set)) "lrlMated mz d v w -> lrlNew (lra_group r d m v s) v w"
			`(!! iald x (!! iald j (iand (Lsyl anl lrlMatedSame) (exp
				(iand ,(fst '(Lmpd anr (Lsyl anr (Lsyl lrlMatedOf anl)))) ,(open (snd '(Lmpd anr (Lsyl anr (Lsyl lrlMatedOf anl)))) (list '(i1)
					`(Lsyl lrlAtWhich (mpbid (Lsyl lraWhichC (iand ,refl (iand ,refl ,zero-from))) ,(snd (snd 'anr))))))))))))
		(theorem F lrlOldGroup ((r d m v s set)) "lrlOld s (lra_group r d m v s) v"
			`(!! ax_gen x (!! ax_gen i (!! ax_gen j (Lsyl (lrlAtPastAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet)
				(iand anr (iand ,(fst 'anl) (iand ,(snd 'anl) ,refl))))))))
		(define F (fold (over-classes '()) F (list
			(list 'lrlBoundsEach '(d j q c r t w) "lrl_binds d j q c r t w -> lrlBoundIs d j q c r t w")
			(list 'lrlMatesEach '(d j v w) "lrl_mates d j v w -> lrlMated j d v w"))))
		(theorem F lrlBindsPlaced ((d q c r t w set)) "lrl_binds d mz q c r t w -> lrlPlaced mz r t w" `(Lsyl anr (lrlBoundsEachAt xSetS ,mz-set xSetS xSetS xSetS xSetS xSetS)))
		(theorem F lrlMatesMated ((d v w set)) "lrl_mates d mz v w -> lrlMated mz d v w" `(lrlMatesEachAt xSetS ,mz-set xSetS xSetS))
		(define names '(Lsyl anl anl))
		(theorem F pub lrl_namesArgs ((A B class) (d q c r t w l n s set))
			#"((lrl_names B l n s /\ pNat l) /\ lrl_binds d mz q c r t w) /\ lrl_after A B (ms l) w -> lrl_names A (ms l) (lt_both n t) (lpr_args r s)"
			(let ((placed '(Lsyl lrlBindsPlaced (Lsyl anr anl))))
				`(Lsyl lrlNamesAll (iand (iand ,names (iand (Lsyl lrlNewArgs ,placed) (Lsyl lrlOldArgs ,placed))) anr))))
		(theorem F pub lrl_namesGroup ((A B class) (d r m v w l n s set))
			#"((lrl_names B l n s /\ pNat l) /\ lrl_mates d mz v w) /\ lrl_after A B (ms l) w -> lrl_names A (ms l) (lt_both n v) (lra_group r d m v s)"
			`(Lsyl lrlNamesAll (iand (iand ,names (iand (Lsyl lrlNewGroup (Lsyl lrlMatesMated (Lsyl anr anl))) (La1i lrlOldGroup))) anr)))
		(theorem F pub lrl_namesNone ((L class)) "lrl_names mz L mz mz" `(!! ax_gen x (!! ax_gen k (!! ax_gen j ,none))))
	))
