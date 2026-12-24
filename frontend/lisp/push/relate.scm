# The values of the dialect in the machine of the meaning, and that each is 1 value there
(define-library (frontend lisp push relate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows same-out same-of same-in)
		(prefix (only (frontend lisp push dec) F) frontend/lisp/push/dec:)
		(prefix (only (frontend lisp source binds) F) frontend/lisp/source/binds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/relate"))
		(import-unit F frontend/lisp/push/dec:F)
		(import-unit F frontend/lisp/source/binds:F)
		(def F lpr_only ((M B U class) (dummy w set)) wff #"A. w (pr B w e. M <-> w = U)")
		(def F lpr_lambda ((N Q E S class)) class #"pr N (pr Q (pr E S))")
		(def F lpr_args ((Q S class)) class #"pr (pr mz Q) S")
		(def F lpr_group ((R T S class)) class #"pr (pr u1 (pr R T)) S")
		(def F lpr_holds ((V class) (dummy a b set)) wff #"E. a E. b (V = lm_pair a b \/ V = lp_typed a b)")
		(def F lpr_plain ((V class) (dummy n set)) wff #"~ lpr_holds V /\ (lp_isProc V -> E. n V = lm_prim n)")
		(def F lpr_isV ((V W class)) class #"pr mz (pr V W)")
		(def F lpr_isG ((S G H class)) class #"pr u1 (pr (pr S G) H)")
		(define rule
			(flat #"E. a (lpr_plain a /\ y = lpr_isV a a) \/
				E. a E. b E. c E. d ((lpr_isV a c e. i /\ lpr_isV b d e. i) /\ y = lpr_isV (lm_pair a b) (lm_pair c d)) \/
				E. n E. b E. d (lpr_isV b d e. i /\ y = lpr_isV (lp_typed (lp_sym n) b) (lp_typed (lp_sym n) d)) \/
				E. n E. b E. g E. q E. e E. s E. h ((lpr_only M b (lpr_lambda n q e s) /\ lpr_isG s g h e. i) /\ y = lpr_isV (lm_clo n b mz g) (lm_clo q e mz h)) \/
				E. n E. b E. r E. g E. q E. e E. t E. s E. h (((lpr_only M b (lpr_lambda n q e (lpr_group r t s)) /\ ~ r = mz) /\ lpr_isG s g h e. i) /\ y = lpr_isV (lm_clo n b r g) (lm_clo q e t h)) \/
				y = lpr_isG mz lm_nil mz \/
				E. q E. s E. a E. c E. g E. h E. j (((lpr_isV a c e. i /\ lpr_isG s g h e. i) /\ lm_binds q c h j) /\ y = lpr_isG (lpr_args q s) (lm_pair (ll_args a) g) j) \/
				E. r E. t E. s E. g E. h E. j ((lpr_isG s g h e. i /\ j = lm_recEnv t h) /\ y = lpr_isG (lpr_group r t s) (lm_pair (ll_group r) g) j)"))
		(def F lpr_rule ((M class) (dummy i y a b c d e g h j n q r s t set)) class (string-append "relationClass i y (" rule ")"))
		(def F lpr_value ((M V W class)) wff #"sx_ind (lpr_rule M) (lpr_isV V W)")
		(def F lpr_env ((M S G H class)) wff #"sx_ind (lpr_rule M) (lpr_isG S G H)")

		(def F local lprStep ((M class) (i y set) (dummy a b c d e g h j n q r s t set)) wff rule)
		(theorem F lprStepC ((M class) (i y j x set)) #"i = j /\ y = x -> (lprStep M i y <-> lprStep M j x)" (proof (by congr)))
		(theorem F lprAt ((M class) (i y set)) #"iterEdge i y (lpr_rule M) <-> lprStep M i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 m1 m2 m3 m4) `(!! relationAt i1 y1 @ exp @ Lsyl lprStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lprMore ((M class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lprStep M r y -> lprStep M s y"
			(proof (by decide lpr_only lpr_plain lm_binds)))
		(theorem F lprMono ((M class)) #"sx_mono (lpr_rule M)" (grows 'lprAt 'lprMore))

		(def F local lprSame ((Y X class) (dummy k v w z set)) wff #"A. k A. v A. w A. z (Y = pr k (pr v w) /\ X = pr k (pr v z) -> w = z)")
		(theorem F lprSameC ((Y X Z W class)) #"Y = Z /\ X = W -> (lprSame Y X <-> lprSame Z W)" (proof (by congr)))
		(def F local lprSames ((dummy y x set)) class #"relationClass y x (lprSame y x)")
		(theorem F lprSamesAt ((y x set) (bound k v w z set))
			#"pr y x e. lprSames <-> A. k A. v A. w A. z (y = pr k (pr v w) /\ x = pr k (pr v z) -> w = z)" (same-in 'lprSameC))
		(theorem F lprUse ((K L A B class) (M class) (w z set))
			#"((pr K (pr A w) e. loWith seq_univ (lpr_rule M) lprSames /\ sx_ind (lpr_rule M) (pr L (pr B z))) /\ (xSet K /\ xSet A)) /\ (K = L /\ A = B) -> w = z"
			(same-of '(bi1i (!! lprSamesAt k1 v1 w1 z1))
				`(Lsyl loUse (iand ,(fst (fst 'anl)) (mpbird (Lsyl sx_indCong (sylc xPairEq ,(fst 'anr) (sylc xPairEq ,(snd 'anr) ,refl))) ,(snd (fst 'anl)))))
				'(k1 v1 w1 z1) (list (fst (snd 'anl)) (snd (snd 'anl)) '(La1i xSetS) '(La1i xSetS)) '(k1 v1 . w1) '(k1 v1 . z1) 'w1 'z1))
		(theorem F lprUseV ((M class) (v a w z set))
			#"(lpr_isV v w e. loWith seq_univ (lpr_rule M) lprSames /\ sx_ind (lpr_rule M) (lpr_isV a z)) /\ v = a -> w = z"
			`(Lsyl lprUse (iand (iand anl (iand (La1i ,(num-set 0)) (La1i xSetS))) (iand ,refl anr))))
		(theorem F lprUseG ((M class) (s t g a w z set))
			#"(lpr_isG s g w e. loWith seq_univ (lpr_rule M) lprSames /\ sx_ind (lpr_rule M) (lpr_isG t a z)) /\ (s = t /\ g = a) -> w = z"
			`(Lsyl lprUse (iand (iand anl (iand (La1i ,(num-set 1)) (La1i (xSetP xSetS xSetS)))) (iand ,refl (sylc xPairEq ,(fst 'anr) ,(snd 'anr))))))
		(theorem F lprOnly ((M U V class) (b c set) (bound w set) (hu #"xSet U")) #"(lpr_only M b U /\ lpr_only M c V) /\ b = c -> U = V"
			`(ax_mp tru (!! opsUse w (La1i hu)
				(exp ,(tr (sym (at 2 1))
					`(mpbid (Lsyl (!! eal w) ,(snd (fst 'anr)))
						(mpbid (Lsyl lnInC (iand (sylc xPairEq ,(snd 'anr) ,refl) ,refl))
							(mpbird (Lsyl (!! eal w) ,(fst (fst 'anr))) ,(at 2 1)))))))))
		(theorem F lprPlainPair ((v a b set)) #"v = lm_pair a b /\ lpr_plain v -> mz = u1"
			(with-dummies (m)`(sylc absurd (Lsyl anl anr) (!! opsUse p (La1i xSetS) (!! opsUse q (La1i xSetS)
				,(ex '(p q) `(orld ,(to (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,(at 2 2)))))))))))
		(theorem F lprPlainTyped ((v n b set)) #"v = lp_typed (lp_sym n) b /\ lpr_plain v -> mz = u1"
			(with-dummies (m)`(sylc absurd (Lsyl anl anr) (!! opsUse p (La1i (xSetP ,(num-set 10) xSetS)) (!! opsUse q (La1i xSetS)
				,(ex '(p q) `(orrd ,(to (fst (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,(at 2 2)))))))))))
		(theorem F lprProcOf ((v set) (bound p set)) #"v = pr (Tb1 u1) p -> lp_isProc v" (ex '(p) '(Lsyl orl orl)))
		(theorem F lprPrimNot ((v m b n set) (R G class) (hr #"xSet R") (hg #"xSet G")) #"v = lm_clo m b R G -> v = lm_prim n -> mz = u1"
			`(exp (sylc absurd (La1i ,(ne 3 6)) (Lsyl anl (xInjD ,(num-set 3) (xSetP (xSetP xSetS xSetS) (xSetP hr hg)) ,(num-set 6) xSetS ,(to (sym 'anl) (sym 'anr)))))))
		(theorem F lprPlainOf ((v m b set) (R G class) (hr #"xSet R") (hg #"xSet G")) #"v = lm_clo m b R G /\ lpr_plain v -> mz = u1"
			`(Lmpd (Lmpd
					(!! opsUse p (La1i (xSetP (xSetP xSetS xSetS) (xSetP hr hg)))
						(Lsyl (!! lprProcOf p) ,(tr (fst 'anl) `(sylc xPairEq ,refl ,(sym 'anr)))))
					(Lsyl anr anr))
				(Lsyl (Lcom12 (!! eex n (Lcom12 (lprPrimNot hr hg)))) anl)))
		(theorem F lprPlainClo ((v m b r g set)) #"v = lm_clo m b r g /\ lpr_plain v -> mz = u1" '(lprPlainOf xSetS xSetS))
		(theorem F lprPlainClo0 ((v m b g set)) #"v = lm_clo m b mz g /\ lpr_plain v -> mz = u1" `(lprPlainOf ,(num-set 0) xSetS))
		(theorem F lprParts ((n q e s m p f t set)) #"lpr_lambda n q e s = lpr_lambda m p f t -> (q = p /\ e = f) /\ s = t" (proof (by decide)))
		(theorem F lprBindsC ((q a h r b g k set)) #"(q = r /\ a = b) /\ g = k -> (lm_binds q a g h <-> lm_binds r b k h)" (proof (by congr)))
		(theorem F lprOnlyIs ((M class) (b c n q e s m p f t set))
			#"(lpr_only M b (lpr_lambda n q e s) /\ lpr_only M c (lpr_lambda m p f t)) /\ b = c -> (q = p /\ e = f) /\ s = t"
			(with-dummies (w) '(Lsyl lprParts (lprOnly (xSetP xSetS (xSetP xSetS (xSetP xSetS xSetS)))))))
		(theorem F lprPartsG ((n q e r t s m p f u v w set))
			#"lpr_lambda n q e (lpr_group r t s) = lpr_lambda m p f (lpr_group u v w) -> (q = p /\ e = f) /\ (t = v /\ s = w)" (proof (by decide)))
		(theorem F lprOnlyIsG ((M class) (b c n q e r t s m p f u v w set))
			#"(lpr_only M b (lpr_lambda n q e (lpr_group r t s)) /\ lpr_only M c (lpr_lambda m p f (lpr_group u v w))) /\ b = c -> (q = p /\ e = f) /\ (t = v /\ s = w)"
			(with-dummies (d) `(Lsyl lprPartsG (lprOnly (xSetP xSetS (xSetP xSetS (xSetP xSetS (xSetP (xSetP ,(num-set 1) (xSetP xSetS xSetS)) xSetS))))))))
		(theorem F lprBinds ((q a h j r b g k set)) #"(lm_binds q a g h /\ lm_binds r b k j) /\ ((q = r /\ a = b) /\ g = k) -> h = j"
			`(Lsyl lm_bindsOnce (iand ,(fst 'anl) (mpbird (Lsyl lprBindsC anr) ,(snd 'anl)))))
		(theorem F lprOut ((M class) (i j y x set) (bound k v w z o u set))
			#"((A. o (o es. i -> o ec. loWith seq_univ (lpr_rule M) lprSames) /\ lprStep M i y) /\ (A. u (u es. j -> u ec. sxuOf (lpr_rule M)) /\ lprStep M j x)) /\ (y = pr k (pr v w) /\ x = pr k (pr v z)) -> w = z"
			(proof (by decide lprUseV lprUseG lprOnlyIs lprOnlyIsG lprBinds lprPlainPair lprPlainTyped lprPlainClo lprPlainClo0 lpr_plain)))
		(theorem F lprOnce ((M Y class)) #"sx_ind (lpr_rule M) Y -> Y e. loWith seq_univ (lpr_rule M) lprSames"
			`(!! loOnce i j x y o u lprMono (La1i seq_univAt) ,(same-out 'lprAt '(bi2i (!! lprSamesAt k v w z)) '(k v w z) '(!! lprOut k v w z o u))))
		(theorem F pub lpr_valueOnce ((M class) (v w z set)) #"lpr_value M v w /\ lpr_value M v z -> w = z"
			`(Lsyl lprUseV (iand (anim1 lprOnce) ,refl)))
		(theorem F pub lpr_envOnce ((M class) (s g h j set)) #"lpr_env M s g h /\ lpr_env M s g j -> h = j"
			`(Lsyl lprUseG (iand (anim1 lprOnce) (iand ,refl ,refl))))))
