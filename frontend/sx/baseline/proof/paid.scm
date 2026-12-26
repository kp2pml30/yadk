# Bounds on the steps of a run and on the octets that it asks for. They hold of each run, whether it gets stuck or not
(define-library (frontend sx baseline proof paid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof new) F) frontend/sx/baseline/proof/new:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/paid"))
		(import-unit F frontend/sx/baseline/proof/new:F)
		(define V 'xSetS)
		(define ES '(xSetP xSetS xSetS))

		(define asks-text #"(E. r E. b E. j E. a E. c E. d E. x E. y (K = yo_new r b j a c d /\ ((yb_at G r (yb_bv u40) x /\ yb_at G b (yb_bv u40) y) /\ W = pAdd (pMul u8 x) y)) \/ ~ E. r E. b E. j E. a E. c E. d K = yo_new r b j a c d /\ W = mz)")
		(def F skc_asks ((G K W class) (dummy r b j a c d x y set)) wff asks-text)
		(define counts-text #"((((s = yo_state h m g k /\ skc_asks g k w) /\ pr s (pr e z) e. yo_step P) /\ ~ s e. R) /\ (x = pr s (pr l v) /\ y = pr z (pr (ms l) (pAdd v w))))")
		(def F skc_counts ((P R class) (dummy x y s e z l v h m g k w set)) class
			(str "relationClass x y (E. s E. e E. z E. l E. v E. h E. m E. g E. k E. w " counts-text ")"))
		(define within-text #"((pNat l /\ pNat v) /\ (x = pr S (pr l v) /\ io_chain x (skc_counts P R) y) -> E. z E. k E. u (y = pr z (pr k u) /\ (~ paLT (pAdd l N) k /\ ~ paLT (pAdd v W) u)))")
		(def F skc_within ((P R S N W class) (dummy l v x y z k u set)) wff (str "A. l A. v A. x A. y " within-text))
		(def F skc_run ((P R N W G K class) (dummy h m set)) wff #"xSet G -> A. h A. m skc_within P R (yo_state h m G K) N W")
		(define F (congr-lemmas F '((skc_within 5 #t) (skc_asks 3 #t) (skc_run 6 #t))))

		# -- Numbers

		(theorem F skcKeep ((A N K class)) #"(pNat A /\ pNat N) /\ K = A -> ~ paLT (pAdd A N) K" (proof (by lia :cert ((0 1)))))
		(theorem F skcStepSum ((L I N class)) #"(pNat L /\ pNat N) /\ I = ms L -> pAdd I N = pAdd L (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F skcAskSum ((A B J V W class)) #"((pNat V /\ pNat A) /\ pNat W) /\ (B = A /\ J = pAdd V B) -> pAdd J W = pAdd V (pAdd A W)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F skcMoreLess ((A B N K class)) #"((pNat A /\ pNat B) /\ (pNat N /\ pNat K)) /\ (~ paLT B N /\ ~ paLT (pAdd A N) K) -> ~ paLT (pAdd A B) K" (proof (by lia :cert ((1 1) (0 1)))))

		# -- The 1st step

		(theorem F skcWithinE ((P R S N W class) (bound l v x y z k u set)) (str "skc_within P R S N W -> " within-text) (all-of '(l v x y) 'Lid))
		(theorem F skcCountsE ((P R class) (x y set) (bound s e z l v h m g k w set))
			(str "iterEdge x y (skc_counts P R) -> E. s E. e E. z E. l E. v E. h E. m E. g E. k E. w " counts-text)
			`(bi1i (!! relationAt x1 y1 (exp ,(foldr (λ (n p) `(!! exeqd ,n ,p))
				'(aneq2d (aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))) '(s e z l v h m g k w))))))
		(theorem F skcAsksC ((G K W G2 K2 class)) #"G = G2 /\ K = K2 -> skc_asks G K W -> skc_asks G2 K2 W" '(bi1d (Lsyl congr_skc_asks (iand anl (iand anr (La1i mEqId))))))
		# the step from a state S = (h, m, g, K) with the counts l and v
		(define first-step
			'(and (and (and (skc_asks g K w) (wcel (pr (yo_state h m g K) (pr e z)) (yo_step P))) (not (wcel (yo_state h m g K) R))) (= t (pr z (pr (ms l) (pAdd v w))))))
		(theorem F skcFirst ((P R K class) (h m g l v x t set) (bound s e z l2 v2 h2 m2 g2 k2 w e3 z3 w3 set) (hK #"xSet K"))
			#"x = pr (yo_state h m g K) (pr l v) /\ iterEdge x t (skc_counts P R) -> E. e E. z E. w (((skc_asks g K w /\ pr (yo_state h m g K) (pr e z) e. yo_step P) /\ ~ yo_state h m g K e. R) /\ t = pr z (pr (ms l) (pAdd v w)))"
			(let ((state (pS V V V 'hK)))
				(uses '(s e3 z3 l2 v2 h2 m2 g2 k2 w3) '(Lsyl (!! skcCountsE s e3 z3 l2 v2 h2 m2 g2 k2 w3) anr)
					(note `(xInjD ,state ,ES ,V ,ES (mEqTrd (opsSym ,(fst (up 1))) ,(pth 'anr 'anr 'anl)))
						(note `(xInjD ,V ,V ,V ,V ,(snd 'anr))
							(note `(xInjD ,V ,(pS V V 'hK) ,V ,(pS V V V) (mEqTrd ,(fst (at 3 2)) ,(pth (at 3 1) 'anl 'anl 'anl 'anl)))
								(note `(xInjD ,V ,(pS V 'hK) ,V ,(pS V V) ,(snd 'anr))
									(note `(xInjD ,V hK ,V ,V ,(snd 'anr))
										(let ((one (at 6 1)) (is-s `(opsSym ,(fst (at 6 2)))))
											(note `(iand
												(iand
													(iand (Lmpd ,(pth one 'anl 'anl 'anl 'anr) (Lsyl skcAsksC (iand (opsSym ,(fst 'anr)) (opsSym ,(snd 'anr)))))
														(mpbid (Lsyl skrElL (Lsyl xEq1 ,is-s)) ,(pth one 'anl 'anl 'anr)))
													(mpbid (noteqd (Lsyl skrElL ,is-s)) ,(pth one 'anl 'anr)))
												(mEqTrd ,(pth one 'anr 'anr) (Lsyl xEq2 (sylc xPairEq (Lsyl Tsuceq (opsSym ,(fst (at 6 3)))) (Lsyl Taddeq1 (opsSym ,(snd (at 6 3))))))))
												(put-as 'e V (put-as 'z V (put-as 'w V (renamed `((e . ,(at 10 8)) (z . ,(at 10 9)) (w . ,(at 10 10))) (λ (lf rl eq) (rl first-step (at 10 7)))))))))))))))))
		(define end "E. z E. k E. u (y = pr z (pr k u) /\\ (~ paLT (pAdd l N) k /\\ ~ paLT (pAdd v W) u))")
		# no step yet
		(theorem F skcNow ((S N W class) (l v x y set) (bound z k u set) (hS #"xSet S"))
			(str #"((pNat l /\ pNat v) /\ (pNat N /\ pNat W)) /\ (y = x /\ x = pr S (pr l v)) -> " end)
			(put-as 'z 'hS (put-as 'k V (put-as 'u V
				`(iand (mEqTrd ,(pth (up 3) 'anr 'anl) (mEqTrd ,(pth (up 3) 'anr 'anr) (sylc xPairEq (opsSym ,(at 3 1)) (sylc xPairEq (opsSym ,(at 3 2)) (opsSym ,(at 3 3))))))
					(iand (Lsyl skcKeep (iand (iand ,(pth (up 3) 'anl 'anl 'anl) ,(pth (up 3) 'anl 'anr 'anl)) ,(at 3 2)))
						(Lsyl skcKeep (iand (iand ,(pth (up 3) 'anl 'anl 'anr) ,(pth (up 3) 'anl 'anr 'anr)) ,(at 3 3)))))))))
		(theorem F skcEndC ((L I N M V J W A class) (y set) (bound z k u set))
			#"pAdd I N = pAdd L M /\ pAdd J W = pAdd V A -> E. z E. k E. u (y = pr z (pr k u) /\ (~ paLT (pAdd I N) k /\ ~ paLT (pAdd J W) u)) -> E. z E. k E. u (y = pr z (pr k u) /\ (~ paLT (pAdd L M) k /\ ~ paLT (pAdd V A) u))"
			'(bi1d (!! exeqd z (!! exeqd k (!! exeqd u (aneq2d (aneqd (noteqd (Lsyl word_ltCongL anl)) (noteqd (Lsyl word_ltCongL anr)))))))))

		# A state in R pays nothing
		(theorem F skcAtSet ((P R K N W class) (h m g set) (bound l v x y t z k u s e z1 l2 v2 h2 m2 g2 k2 w e3 z3 w3 set) (hK #"xSet K"))
			#"yo_state h m g K e. R /\ (pNat N /\ pNat W) -> skc_within P R (yo_state h m g K) N W"
			`(!! iald l @ !! iald v @ !! iald x @ !! iald y @ exp
				,(el2 `(Lsyl (!! io_chainHead t) ,(pth 'anr 'anr 'anr))
					`(exp (Lsyl (!! skcNow z k u ,(pS V V V 'hK)) (iand (iand ,(fst (at 2 1)) ,(snd (up 2))) (iand anr ,(pth (at 2 1) 'anr 'anl)))))
					(case-ex '(t) (uses '(e z1 w) `(Lsyl (!! skcFirst s e z1 l2 v2 h2 m2 g2 k2 w e3 z3 w3 hK) (iand ,(pth (at 2 1) 'anr 'anl) ,(fst 'anr)))
						`(sylc absurd ,(pth 'anr 'anl 'anr) ,(fst (up 3))))))))
		(define at-z '(bi2i mSetEq))
		(theorem F skcAskOf ((G K A class) (a set) (bound w set)) #"A. w (skc_asks G K w -> w = A) -> skc_asks G K a -> a = A"
			`(!! get w (bi1d (imeqd (Lsyl congr_skc_asks (iand (La1i mEqId) (iand (La1i mEqId) ,at-z))) (Lsyl Teqeq1 ,at-z)))))
		(theorem F skcLeadsTo ((S X P R N W class) (e b set) (bound z set))
			#"A. z (pr S (pr e z) e. X -> skc_within P R z N W) -> pr S (pr e b) e. X -> skc_within P R b N W"
			`(!! get z (bi1d (imeqd (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq2 ,at-z)))
				(Lsyl congr_skc_within (iand (La1i mEqId) (iand (La1i mEqId) (iand ,at-z (La1i (iani mEqId mEqId))))))))))
		(theorem F skcLeads ((S X P R N W class) (a b set) (bound e z set))
			#"A. e A. z (pr S (pr e z) e. X -> skc_within P R z N W) -> pr S (pr a b) e. X -> skc_within P R b N W"
			`(!! get e (exp (mpbid (imeq1d (Lsyl skrElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl ,at-z anl))))) (Lsyl (!! skcLeadsTo z) anr)))))
		# A state whose steps all lead to runs within N and W, and which asks for A
		(theorem F skcNext ((P R K N W A class) (h m g set) (bound l v x y t z k u s e z1 l2 v2 h2 m2 g2 k2 w e3 z3 w3 l1 v1 e4 w4 set) (hK #"xSet K"))
			#"((pNat N /\ pNat W) /\ pNat A) /\ (A. w (skc_asks g K w -> w = A) /\ A. e A. z (pr (yo_state h m g K) (pr e z) e. yo_step P -> skc_within P R z N W)) -> skc_within P R (yo_state h m g K) (ms N) (pAdd A W)"
			(let* ((nat-n (λ (q) (pth q 'anl 'anl 'anl))) (nat-w (λ (q) (pth q 'anl 'anl 'anr))) (nat-a (λ (q) (pth q 'anl 'anr))))
				`(!! iald l @ !! iald v @ !! iald x @ !! iald y @ exp
					,(el2 `(Lsyl (!! io_chainHead t) ,(pth 'anr 'anr 'anr))
						`(exp (Lsyl (!! skcNow z k u ,(pS V V V 'hK))
							(iand (iand ,(fst (at 2 1)) (iand (Lsyl pSuccNat ,(nat-n (up 2))) (sylc pAddNat ,(nat-a (up 2)) ,(nat-w (up 2))))) (iand anr ,(pth (at 2 1) 'anr 'anl)))))
						(case-ex '(t) (uses '(e4 z1 w4) `(Lsyl (!! skcFirst s e4 z1 l2 v2 h2 m2 g2 k2 w4 e3 z3 w3 hK) (iand ,(pth (at 2 1) 'anr 'anl) ,(fst 'anr)))
							(note `(Lmpd ,(pth 'anr 'anl 'anl 'anl) (Lsyl (!! skcAskOf w) ,(pth (up 3) 'anr 'anl)))
								(let ((nat-l (λ (d) (pth (at d 1) 'anl 'anl))) (nat-v (λ (d) (pth (at d 1) 'anl 'anr))))
									`(!! opsUseNat l1 (Lsyl pSuccNat ,(nat-l 4)) (!! opsUseNat v1 (sylc pAddNat ,(nat-v 5) (mpbird (Lsyl bNatCong ,(at 5 4)) ,(nat-a (up 5))))
										(Lmpd
											(Lmpd
												(iand (iand (mpbird (Lsyl bNatCong ,(snd (at 6 5))) (Lsyl pSuccNat ,(nat-l 6))) (mpbird (Lsyl bNatCong ,(snd (at 6 6))) (sylc pAddNat ,(nat-v 6) (mpbird (Lsyl bNatCong ,(at 6 4)) ,(nat-a (up 6))))))
													(iand (mEqTrd ,(snd (at 6 3)) (Lsyl xEq2 (sylc xPairEq (opsSym ,(snd (at 6 5))) (opsSym ,(snd (at 6 6)))))) ,(snd (at 6 2))))
												(Lsyl (!! skcWithinE l1 v1 t y z k u) (Lmpd ,(pth (at 6 3) 'anl 'anl 'anr) (Lsyl (!! skcLeads e z) ,(pth (up 6) 'anr 'anr)))))
											(Lsyl (!! skcEndC z k u) (iand (Lsyl skcStepSum (iand (iand ,(nat-l 6) ,(nat-n (up 6))) ,(snd (at 6 5))))
												(Lsyl skcAskSum (iand (iand (iand ,(nat-v 6) ,(nat-a (up 6))) ,(nat-w (up 6))) (iand ,(at 6 4) ,(snd (at 6 6))))))))))))))))))
))
