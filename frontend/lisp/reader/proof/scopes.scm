# What the scopes of the second loop are in the dialect, for the lambdas that it read, and that its variables are these of `lpg_var`
(define-library (frontend lisp reader proof scopes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows same-out same-of)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset meet at-of)
		(only (frontend lisp reader proof acts) which-rule at-rule)
		(prefix (only (frontend lisp reader proof acts) F) frontend/lisp/reader/proof/acts:)
		(prefix (only (frontend lisp push leaves) F) frontend/lisp/push/leaves:)
		(prefix (only (frontend lisp push builds) F) frontend/lisp/push/builds:)
		(prefix (only (frontend lisp push recs) F) frontend/lisp/push/recs:))
	(export F step-at grown last-of)
	(begin
		(define F (unit "frontend/lisp/reader/proof/scopes"))
		(import-unit F frontend/lisp/reader/proof/acts:F)
		(import-unit F frontend/lisp/push/leaves:F)
		(import-unit F frontend/lisp/push/builds:F)
		(import-unit F frontend/lisp/push/recs:F)
		# the edges of a rule are the wff that C is the congruence of; the text of STEP for larger sets; and the last step of a derivation
		(define (step-at c) `(!! relationAt i1 y1 @ exp @ Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define (grown step) (str "A. z (z es. r -> z ec. s) /\\ " step " r y -> " step " s y"))
		(define (last-of mono at step) `(!! sxuInv y1 i1 z1 ,mono (Lsyl (!! ,step z1) (anim1 (anim2 (bi1i ,at))))))
		(define (inverse rule step y out) (str "((A. z (z es. i -> z ec. sxuOf " rule ") /\\ " step " i y) /\\ y = " y ") -> " out))

		# -- The lambda X of the group R, which is number J of the list D, was read, and is what T has
		(def F local lraMate ((B R D N V S T X J class) (dummy c b q t d e set)) wff
			(flat #"E. c E. b E. q E. t E. d E. e ((lwxOnly J R (pr c b) /\ lwxOnly X T (pr q e)) /\
				(pr b (lra_read c q d (lt_both (lt_both N V) t) (lra_group R D N V S)) e. B /\ lt_expr (lt_both (lt_both N V) t) d e))"))
		(def F local lraMates ((B R D N V S T class) (dummy x j set)) wff #"A. x A. j (lra_which D x j -> lraMate B R D N V S T x j)")
		(def F local lraNamed ((V G class)) wff #"V = lt_names G")
		(theorem F lraMatesC ((B R D N V S T C E K W U Y class))
			#"R = C /\ (D = E /\ (N = K /\ (V = W /\ (S = U /\ T = Y)))) -> (lraMates B R D N V S T <-> lraMates B C E K W U Y)" (proof (by congr)))
		(theorem F lraNamedC ((V W G H class)) #"V = W /\ G = H -> (lraNamed V G <-> lraNamed W H)" (proof (by congr)))
		(theorem F lraLambdasC ((S T D C E B class)) #"S = T /\ (D = C /\ E = B) -> (lt_lambdas S D E <-> lt_lambdas T C B)" (proof (by congr)))
		(define scope-rule
			(flat #"y = pr mz mz \/
				E. q E. s E. t (pr s t e. i /\ y = pr (lpr_args q s) (lpr_args q t)) \/
				E. r E. d E. n E. v E. s E. t E. g ((pr s t e. i /\ (lraNamed v g /\ lt_lambdas (lt_both n v) d g)) /\
					(lraMates B r d n v s g /\ y = pr (lra_group r d n v s) (lpr_group r g t)))"))
		(def F local lraScopeRule ((B class) (dummy i y q s t r d n v g set)) class (str "relationClass i y (" scope-rule ")"))
		(def F local lraScopeStep ((B class) (i y set) (dummy q s t r d n v g set)) wff scope-rule)
		(def F local lraScope ((B S T class)) wff #"sx_ind (lraScopeRule B) (pr S T)")
		(theorem F lraScopeStepC ((B class) (i y j x set)) #"i = j /\ y = x -> (lraScopeStep B i y <-> lraScopeStep B j x)" (proof (by congr)))
		(theorem F lraScopeAt ((B class) (i y set)) #"iterEdge i y (lraScopeRule B) <-> lraScopeStep B i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8) (step-at 'lraScopeStepC)))
		(theorem F lraScopeMore ((B class) (r s y set) (bound z set)) (grown "lraScopeStep B") (proof (by decide lt_lambdas lraNamed lraMates)))
		(theorem F lraScopeMono ((B class)) #"sx_mono (lraScopeRule B)" (grows 'lraScopeAt 'lraScopeMore))
		(define (last-scope step) (last-of 'lraScopeMono 'lraScopeAt step))
		(define (scope-step y out) (inverse "(lraScopeRule B)" "lraScopeStep B" y out))
		(theorem F lraScopeNilStep ((B class) (i y t set) (bound z set)) (scope-step "pr mz t" "t = mz") (proof (by decide)))
		(theorem F lraScopeNil ((B class) (t set)) #"lraScope B mz t -> t = mz" (last-scope 'lraScopeNilStep))
		(def F local lraArgsOf ((B Q S T class) (dummy u set)) wff #"E. u (T = lpr_args Q u /\ lraScope B S u)")
		(theorem F lraScopeArgsStep ((B class) (i y q s t set) (bound z set)) (scope-step "pr (lpr_args q s) t" "lraArgsOf B q s t") (proof (by decide)))
		(theorem F lraScopeArgs ((B class) (q s t set)) #"lraScope B (lpr_args q s) t -> lraArgsOf B q s t" (last-scope 'lraScopeArgsStep))
		(def F local lraGroupOf ((B R D N V S T class) (dummy g u set)) wff
			#"E. g E. u ((T = lpr_group R g u /\ lraNamed V g) /\ (lraScope B S u /\ (lt_lambdas (lt_both N V) D g /\ lraMates B R D N V S g)))")
		(theorem F lraScopeGroupStep ((B class) (i y r d n v s t set) (bound z set)) (scope-step "pr (lra_group r d n v s) t" "lraGroupOf B r d n v s t")
			(proof (by decide lt_lambdas lraNamed lraMates (same lraLambdasC lraNamedC lraMatesC))))
		(theorem F lraScopeGroup ((B class) (r d n v s t set)) #"lraScope B (lra_group r d n v s) t -> lraGroupOf B r d n v s t" (last-scope 'lraScopeGroupStep))

		# -- How they are made
		(theorem F lraScope0Step ((B class) (y i set)) #"mz = mz /\ y = pr mz mz -> lraScopeStep B i y" (proof (by decide)))
		(theorem F lraScope0 ((B class)) #"lraScope B mz mz" `(ax_mp mEqId ,(close-0 'lraScopeAt 'lraScope0Step '(0 . 0))))
		(theorem F lraScopeInArgsStep ((B class) (q s t x z y i set))
			#"((((mz = mz /\ x = pr s t) /\ z = pr s t) /\ y = pr (lpr_args q s) (lpr_args q t)) /\ x es. i) /\ z es. i -> lraScopeStep B i y" (proof (by decide)))
		(theorem F lraScopeInArgs ((B class) (q s t set)) #"lraScope B s t -> lraScope B (lpr_args q s) (lpr_args q t)"
			(close-1 'lraScopeAt 'lraScopeInArgsStep '(((0 . q) . s) (0 . q) . t) refl 'Lid))
		(define group-side #"((lraNamed v g /\ lt_lambdas (lt_both n v) d g) /\ lraMates B r d n v s g)")
		(theorem F lraScopeInGroupStep ((B class) (r d n v s t g x z y i set))
			(str "((((" group-side #" /\ x = pr s t) /\ z = pr s t) /\ y = pr (lra_group r d n v s) (lpr_group r g t)) /\ x es. i) /\ z es. i -> lraScopeStep B i y")
			(proof (by decide lt_lambdas lraNamed lraMates (same lraLambdasC lraNamedC lraMatesC))))
		(theorem F lraScopeInGroup ((B class) (r d n v s t g set)) (str group-side #" /\ lraScope B s t -> lraScope B (lra_group r d n v s) (lpr_group r g t)")
			(close-1 'lraScopeAt 'lraScopeInGroupStep '(((2 (r . d) n . v) . s) (1 r . g) . t) 'anl 'anr))

		# -- A scope is 1 in the dialect
		(theorem F lraUse ((B class) (c d q r set)) #"(pr c q e. loWith seq_univ (lraScopeRule B) loSames1 /\ sx_ind (lraScopeRule B) (pr d r)) /\ c = d -> q = r"
			(same-of '(bi1i (!! loSames1At d1 v1 w1)) `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd 'anl))))
				'(d1 v1 w1) '((La1i xSetS) (La1i xSetS) (La1i xSetS)) '(d1 . v1) '(d1 . w1) 'v1 'w1))
		(theorem F lraGroupUse ((s t g h d c v w set)) #"((lraNamed v g /\ lt_lambdas (lt_both s v) d g) /\ (lraNamed w h /\ lt_lambdas (lt_both t w) c h)) /\ (s = t /\ d = c) -> g = h"
			(let ((of (λ (p) `(mpbid (Lsyl lraLambdasC (iand (Lsyl lnBothC (iand ,refl (Lsyl anl ,p))) (iand ,refl ,refl))) (Lsyl anr ,p)))))
				`(Lsyl loLambdasFun (iand (iand ,(of (fst 'anl)) ,(of (snd 'anl))) anr))))
		(theorem F lraScopeOut ((B class) (i j y x set) (bound d v w z u set))
			#"((A. z (z es. i -> z ec. loWith seq_univ (lraScopeRule B) loSames1) /\ lraScopeStep B i y) /\ (A. u (u es. j -> u ec. sxuOf (lraScopeRule B)) /\ lraScopeStep B j x)) /\ (y = pr d v /\ x = pr d w) -> v = w"
			(proof (by decide lt_lambdas lraNamed lraMates lraUse lraGroupUse)))
		(theorem F lraScopeOnce ((B Y class)) #"sx_ind (lraScopeRule B) Y -> Y e. loWith seq_univ (lraScopeRule B) loSames1"
			`(!! loOnce i j x y z u lraScopeMono (La1i seq_univAt) ,(same-out 'lraScopeAt '(bi2i (!! loSames1At d v w)) '(d v w) '(!! lraScopeOut d v w z u))))
		(theorem F lraScopeFun ((B class) (s r t u set)) #"(lraScope B s t /\ lraScope B r u) /\ s = r -> t = u" '(Lsyl lraUse (anim1 (anim1 lraScopeOnce))))

		# -- The lambdas of a program, for those that were read
		(def F local lraIs ((B K U class) (dummy c q d n s e t set)) wff
			(flat #"E. c E. q E. d E. n E. s E. e E. t ((pr K (lra_read c q d n s) e. B /\ (lt_expr n d e /\ lraScope B s t)) /\ U = lpr_lambda c q e t)"))
		(def F local lraMap ((B class) (dummy k u set)) class #"relationClass k u (lraIs B k u)")
		(def F local lraFuns ((B class) (dummy k x y set)) wff #"A. k A. x A. y (pr k x e. B /\ pr k y e. B -> x = y)")
		(def F local lraFun ((B class)) wff #"lraFuns B /\ xSet (lraMap B)")
		(def F local lraFunAt ((B K X Y class)) wff #"pr K X e. B /\ pr K Y e. B -> X = Y")
		(theorem F lraFunC ((B K X Y L Z W class)) #"K = L /\ (X = Z /\ Y = W) -> (lraFunAt B K X Y <-> lraFunAt B L Z W)" (proof (by congr)))
		(theorem F lraFunsOf ((B class) (k c q d n s c2 q2 d2 n2 s2 set)) #"lraFuns B -> lraFunAt B k (lra_read c q d n s) (lra_read c2 q2 d2 n2 s2)"
			(use-all '(k1 x1 y1) '(k ((c . q) d n . s) ((c2 . q2) d2 n2 . s2)) 'lraFunC))
		(theorem F lraFunOf ((B class) (k c q d n s c2 q2 d2 n2 s2 set)) #"lraFun B -> lraFunAt B k (lra_read c q d n s) (lra_read c2 q2 d2 n2 s2)"
			(quote (Lsyl lraFunsOf anl)))
		(theorem F lraIsC ((B K U L V class)) #"K = L /\ U = V -> (lraIs B K U <-> lraIs B L V)" (proof (by congr)))
		(theorem F lraMapAt ((B class) (k u set)) #"pr k u e. lraMap B <-> lraIs B k u"
			`(bitr (ax_mp xEdge bicom) (!! relationAt k1 u1 (exp (Lsyl lraIsC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lraReadsSame ((B class) (k c q d n s c2 q2 d2 n2 s2 set))
			#"(lraFun B /\ pr k (lra_read c q d n s) e. B) /\ pr k (lra_read c2 q2 d2 n2 s2) e. B -> c = c2 /\ (q = q2 /\ (d = d2 /\ (n = n2 /\ s = s2)))"
			(let ((is (at-of (meet '((c . q) d n . s) '((c2 . q2) d2 n2 . s2) '(Lmpd (anim1 anr) (Lsyl lraFunOf (Lsyl anl anl)))))))
				`(iand ,(is 'c) (iand ,(is 'q) (iand ,(is 'd) (iand ,(is 'n) ,(is 's)))))))
		(theorem F lraExprSame ((n d e f m c set)) #"((lt_expr n d e /\ lt_expr m c f) /\ n = m) /\ d = c -> e = f"
			`(Lsyl loExprFun (iand (iand ,(fst 'anl) (La1i (iani (iani xSetS xSetS) (iani xSetS xSetS)))) (iand ,(snd 'anl) anr))))
		(theorem F lraIsOnce ((B class) (k u v set)) #"(lraFun B /\ lraIs B k u) /\ lraIs B k v -> u = v"
			(proof (by decide lraFun lt_expr lraReadsSame lraExprSame lraScopeFun)))
		(theorem F lraOnly ((B class) (k u set)) #"lraFun B /\ lraIs B k u -> lpr_only (lraMap B) k u"
			`(!! iald w1 (bitrd (La1i lraMapAt) (ibid (exp ,(sym 'lraIsOnce)) (exp (mpbird (Lsyl lraIsC (iand ,refl anr)) ,(snd 'anl)))))))
		(define F (fold (over-classes '(B)) F (list (list 'lraOnly '(k u) #"lraFun B /\ lraIs B k u -> lpr_only (lraMap B) k u"))))

		# -- A name that the loop finds in its scope
		(def F local lraAtStep ((i y set) (dummy q s x j k r d n v set)) wff at-rule)
		(theorem F lraAtStepC ((i y j x set)) #"i = j /\ y = x -> (lraAtStep i y <-> lraAtStep j x)" (proof (by congr)))
		(theorem F lraAtAt ((i y set)) #"iterEdge i y lra_atRule <-> lraAtStep i y" (with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9) (step-at 'lraAtStepC)))
		(def F local lraVarAt ((B S X I J T class)) wff #"lraScope B S T -> lpg_var (lraMap B) T X I J")
		(def F local lraVars ((B S X I J class) (dummy t set)) wff #"A. t lraVarAt B S X I J t")
		(def F local lraVar ((B S X I J class)) wff #"pNat I /\ lraVars B S X I J")
		(theorem F lraVarAtC ((B S X I J T U class)) #"T = U -> (lraVarAt B S X I J T <-> lraVarAt B S X I J U)" (proof (by congr)))
		(theorem F lraVarC ((B S X I J T Y K L class)) #"S = T /\ (X = Y /\ (I = K /\ J = L)) -> (lraVar B S X I J <-> lraVar B T Y K L)" (proof (by congr)))
		(theorem F lraVarsOf ((B S X I J class) (t set)) #"lraVars B S X I J -> lraVarAt B S X I J t" (use-all '(t1) '(t) 'lraVarAtC))
		(theorem F lraVarOf ((B S X I J class) (t set)) #"lraVar B S X I J -> lraVarAt B S X I J t" '(Lsyl lraVarsOf anr))
		(theorem F lraVarGives ((B class) (q s x j set)) #"lra_gives q x j -> lraVar B (lpr_args q s) x mz j"
			`(iand (La1i pZeroNat) (!! iald t1 (exp ,(open '(Lsyl lraScopeArgs anr) (list '(u1)
				`(mpbird (Lsyl lwlVarC (iand ,(fst 'anr) (iand ,refl (iand ,refl ,refl)))) (Lsyl lwqVarSet ,(fst 'anl)))))))))
		(theorem F lraVarKeeps ((B class) (q s x j k set)) #"lraVar B s x k j /\ (lra_keeps q x /\ pNat k) -> lraVar B (lpr_args q s) x (ms k) j"
			`(iand (Lsyl pSuccNat ,(snd 'anr)) (!! iald t1 (exp ,(open '(Lsyl lraScopeArgs anr) (list '(u1)
				`(mpbird (Lsyl lwlVarC (iand ,(fst 'anr) (iand ,refl (iand ,refl ,refl))))
					(Lsyl lwxVarArgs0 (iand (iand ,(snd (snd (fst 'anl))) ,(fst (snd (fst 'anl)))) (Lmpd ,(snd 'anr) (Lsyl lraVarOf ,(fst (fst 'anl)))))))))))))
		(def F local lraMatesAt ((B R D N V S T X J class)) wff #"lra_which D X J -> lraMate B R D N V S T X J")
		(theorem F lraMatesAtC ((B R D N V S T X J Y K class)) #"X = Y /\ J = K -> (lraMatesAt B R D N V S T X J <-> lraMatesAt B R D N V S T Y K)" (proof (by congr)))
		(theorem F lraMatesOf ((B R D N V S T class) (x j set)) #"lraMates B R D N V S T -> lraMatesAt B R D N V S T x j" (use-all '(x1 j1) '(x j) 'lraMatesAtC))
		(theorem F lraExprC ((S T D C E B class)) #"S = T /\ (D = C /\ E = B) -> (lt_expr S D E <-> lt_expr T C B)" (proof (by congr)))
		(theorem F lraMateIs ((B class) (r d n v s c b q e t a u set))
			#"pr b (lra_read c q a (lt_both (lt_both n v) t) (lra_group r d n v s)) e. B /\ (lt_expr (lt_both (lt_both n v) t) a e /\ lraScope B (lra_group r d n v s) u) -> lraIs B b (lpr_lambda c q e u)"
			`(!! xPut c1 xSetS (!! xPut q1 xSetS (!! xPut d1 xSetS (!! xPut n1 (lnBothSet (lnBothSet xSetS xSetS) xSetS) (!! xPut s1 ,(tset '((2 (r . d) n . v) . s)) (!! xPut e1 xSetS (!! xPut t1 xSetS
				(iand (iand
					(sylc xElL ,(sym `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(at 7 1) ,(at 7 2)) (sylc xPairEq ,(at 7 3) (sylc xPairEq ,(at 7 4) ,(at 7 5)))))) ,(fst (up 7)))
					(iand (mpbird (Lsyl lraExprC (iand ,(at 7 4) (iand ,(at 7 3) ,(at 7 6)))) ,(fst (snd (up 7)))) (mpbird (Lsyl sx_indCong (sylc xPairEq ,(at 7 5) ,(at 7 7))) ,(snd (snd (up 7))))))
					,(sym `(sylc xPairEq ,(at 7 1) (sylc xPairEq ,(at 7 2) (sylc xPairEq ,(at 7 6) ,(at 7 7))))))))))))))
		(define F (fold (over-classes '(B)) F (list (list 'lraMateIs '(r d n v s c b q e t a u)
			#"pr b (lra_read c q a (lt_both (lt_both n v) t) (lra_group r d n v s)) e. B /\ (lt_expr (lt_both (lt_both n v) t) a e /\ lraScope B (lra_group r d n v s) u) -> lraIs B b (lpr_lambda c q e u)"))))
		(theorem F lraVarHere ((B class) (r d n v s x j set)) #"lraFun B /\ lra_which d x j -> lraVar B (lra_group r d n v s) x mz j"
			`(iand (La1i pZeroNat) (!! iald t1 (exp ,(open '(Lsyl lraScopeGroup anr) (list '(g1 u1)
				(open `(Lmpd ,(snd (fst 'anl)) (Lsyl lraMatesOf ,(snd (snd (snd 'anr))))) (list '(c1 b1 q1 t2 a1 e1)
					`(mpbird (Lsyl lwlVarC (iand ,(fst (fst (at 2 1))) (iand ,refl (iand ,refl ,refl))))
						(Lsyl lwxVarHere0 (iand ,(fst (fst 'anr)) (iand ,(snd (fst 'anr)) (Lsyl (lraOnlyAt xSetS ,(tset '(c1 q1 e1 (1 r . g1) . u1))) (iand ,(fst (fst (up 2)))
							(Lsyl (lraMateIsAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS ,(tset '((1 r . g1) . u1))) (iand ,(fst (snd 'anr)) (iand ,(snd (snd 'anr))
								(mpbid (Lsyl sx_indCong (sylc xPairEq ,refl ,(fst (fst (at 2 1))))) ,(snd (up 2))))))))))))))))))))
		(theorem F lraVarPast ((B class) (r d n v s x j k set)) #"lraVar B s x k j /\ (~ x e. v /\ pNat k) -> lraVar B (lra_group r d n v s) x (ms k) j"
			`(iand (Lsyl pSuccNat ,(snd 'anr)) (!! iald t1 (exp ,(open '(Lsyl lraScopeGroup anr) (list '(g1 u1)
				`(mpbird (Lsyl lwlVarC (iand ,(fst (fst 'anr)) (iand ,refl (iand ,refl ,refl))))
					(Lsyl lwxVarGroup0 (iand (iand ,(snd (snd (fst 'anl))) (Lsyl inot (exp (sylc absurd ,(down (fst (snd (fst 'anl)))) (sylc xElR ,(sym (down (snd (fst 'anr)))) anr)))))
						(Lmpd ,(fst (snd 'anr)) (Lsyl lraVarOf ,(fst (fst 'anl)))))))))))))
		(def F local lraAtOf ((B Y S X I J class)) wff #"lraFun B /\ Y = pr (pr S X) (pr I J) -> lraVar B S X I J")
		(def F local lraAtOfs ((B Y class) (dummy s x i j set)) wff #"A. s A. x A. i A. j lraAtOf B Y s x i j")
		(def F local lraAts ((B class) (dummy y set)) class #"{y | lraAtOfs B y}")
		(theorem F lraAtOfsC ((B Y X class)) #"Y = X -> (lraAtOfs B Y <-> lraAtOfs B X)" (proof (by congr)))
		(theorem F lraAtOfC ((B Y S X I J T Z K L class)) #"S = T /\ (X = Z /\ (I = K /\ J = L)) -> (lraAtOf B Y S X I J <-> lraAtOf B Y T Z K L)" (proof (by congr)))
		(theorem F lraAtOfsAt ((B Y class) (s x i j set)) #"lraAtOfs B Y -> lraAtOf B Y s x i j" (use-all '(s1 x1 i1 j1) '(s x i j) 'lraAtOfC))
		(theorem F lraAtsOf ((B Y class)) #"Y e. lraAts B -> lraAtOfs B Y" '(!! sx_abE y v lraAtOfsC))
		(theorem F lraAtsIn ((B class) (y set)) #"lraAtOfs B y -> y ec. lraAts B" '(bi2i (ax_mp mEqId (!! indBeta y1 lraAtOfsC))))
		(theorem F lraAtsOne ((B class) (s x i j set)) #"lraFun B /\ pr (pr s x) (pr i j) e. lraAts B -> lraVar B s x i j"
			`(Lmpd (iand anl ,refl) (Lsyl lraAtOfsAt (Lsyl lraAtsOf anr))))
		(theorem F lraGivesC ((Q X J R Y K class)) #"Q = R /\ (X = Y /\ J = K) -> (lra_gives Q X J <-> lra_gives R Y K)" (proof (by congr)))
		(theorem F lraKeepsC ((Q X R Y class)) #"Q = R /\ X = Y -> (lra_keeps Q X <-> lra_keeps R Y)" (proof (by congr)))
		(theorem F lraWhichC ((Q X J R Y K class)) #"Q = R /\ (X = Y /\ J = K) -> (lra_which Q X J <-> lra_which R Y K)" (proof (by congr)))
		(theorem F lraAtsStep ((B class) (i y s x k j set) (bound z set))
			#"(A. z (z es. i -> z ec. lraAts B) /\ lraAtStep i y) /\ (lraFun B /\ y = pr (pr s x) (pr k j)) -> lraVar B s x k j"
			(proof (by decide lraFun lra_gives lra_keeps lra_which (through lraAtsOne) (back lraVarGives lraVarKeeps lraVarHere lraVarPast) (sets lpqMsSet) (same lraVarC lraGivesC lraKeepsC lraWhichC))))
		(theorem F lraAtAll ((B X class)) #"sx_ind lra_atRule X -> X e. lraAts B"
			`(!! sx_indInd2 i y z (exp (Lsyl lraAtsIn (!! iald s (!! iald x (!! iald k (!! iald j (exp
				(Lsyl (!! lraAtsStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lraAtAt) ,(snd 'anl))) anr)))))))))))
		(theorem F lraAtVar ((B class) (s x i j set)) #"lraFun B /\ lra_at s x i j -> lraVar B s x i j" '(Lsyl lraAtsOne (anim2 lraAtAll)))
		))
