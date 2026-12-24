# How the values and environments of relate.mm0 are made
(define-library (frontend lisp push intro)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(prefix (only (frontend lisp push names) F) frontend/lisp/push/names:))
	(export F close-0 close-1 close-2)
	(begin
		(define F (unit "frontend/lisp/push/intro"))
		(import-unit F frontend/lisp/push/names:F)
		# a rule R without a premise, and with 2
		(theorem F lpiLeaf ((G wff) (R Y class) (bound y i set) (h #"G /\ y = Y -> iterEdge i y R")) #"G /\ xSet Y -> sx_ind R Y"
			'(imp (!! sx_indI0c y (exp (!! iald i h)))))
		(theorem F lpiClose ((G wff) (R X Z Y class) (bound x z y i set)
				(h #"((((G /\ x = X) /\ z = Z) /\ y = Y) /\ x es. i) /\ z es. i -> iterEdge i y R"))
			#"(G /\ (sx_ind R X /\ sx_ind R Z)) /\ xSet Y -> sx_ind R Y"
			`(Lmpd anr (Lmpd ,(snd (snd (up 1))) (Lmpd ,(fst (snd (up 1))) (Lsyl (!! sx_indI2c x z y (exp (exp (exp (!! iald i (exp (exp h))))))) ,(fst (up 1)))))))
		# by the theorem STEP of the step that AT says, for a SET, from the proofs of its premises
		(define (close-2 at step set side p q) `(Lsyl (!! lpiClose x1 z1 y1 i1 (Lsyl (bi2i ,at) ,step)) (iand (iand ,side (iand ,p ,q)) (La1i ,(tset set)))))
		(define (close-1 at step set side p) (close-2 at step set side p p))
		(define (close-0 at step set) `(Lsyl (!! lpiLeaf y1 i1 (Lsyl (bi2i ,at) ,step)) (iand Lid (La1i ,(tset set)))))

		(theorem F lpiPlainC ((V W class)) #"V = W -> (lpr_plain V <-> lpr_plain W)" (proof (by congr)))
		(theorem F lpiOnlyC ((M N B C U V class)) #"M = N /\ (B = C /\ U = V) -> (lpr_only M B U <-> lpr_only N C V)" (proof (by congr)))
		(theorem F lpiBindsC ((Q R A B G H J K class)) #"Q = R /\ (A = B /\ (G = H /\ J = K)) -> (lm_binds Q A G J <-> lm_binds R B H K)" (proof (by congr)))
		(define step '(:steps (by decide lpr_plain lpr_only lm_binds (same lpiPlainC lpiOnlyC lpiBindsC))))
		(theorem F lpiPlainStep ((M class) (a y i set)) #"lpr_plain a /\ y = lpr_isV a a -> lprStep M i y" step)
		(theorem F lpiPlain ((M class) (a set)) #"lpr_plain a -> lpr_value M a a" (close-0 'lprAt 'lpiPlainStep '(0 a . a)))
		(theorem F lpiPairStep ((M class) (a b c d x z y i set))
			#"((((mz = mz /\ x = lpr_isV a c) /\ z = lpr_isV b d) /\ y = lpr_isV (lm_pair a b) (lm_pair c d)) /\ x es. i) /\ z es. i -> lprStep M i y" step)
		(theorem F lpiPair ((M class) (a b c d set)) #"lpr_value M a c /\ lpr_value M b d -> lpr_value M (lm_pair a b) (lm_pair c d)"
			(close-2 'lprAt 'lpiPairStep '(0 (2 a . b) 2 c . d) refl 'anl 'anr))
		(theorem F lpiTypedStep ((M class) (n a c x z y i set))
			#"((((mz = mz /\ x = lpr_isV a c) /\ z = lpr_isV a c) /\ y = lpr_isV (lp_typed (lp_sym n) a) (lp_typed (lp_sym n) c)) /\ x es. i) /\ z es. i -> lprStep M i y" step)
		(theorem F lpiTyped ((M class) (n a c set)) #"lpr_value M a c -> lpr_value M (lp_typed (lp_sym n) a) (lp_typed (lp_sym n) c)"
			(close-1 'lprAt 'lpiTypedStep '(0 (11 (10 . n) . a) 11 (10 . n) . c) refl 'Lid))
		(theorem F lpiCloStep ((M class) (n b g q e s h x z y i set))
			#"((((lpr_only M b (lpr_lambda n q e s) /\ x = lpr_isG s g h) /\ z = lpr_isG s g h) /\ y = lpr_isV (lm_clo n b mz g) (lm_clo q e mz h)) /\ x es. i) /\ z es. i -> lprStep M i y"
			step)
		(theorem F lpiClo ((M class) (n b g q e s h set))
			#"lpr_only M b (lpr_lambda n q e s) /\ lpr_env M s g h -> lpr_value M (lm_clo n b mz g) (lm_clo q e mz h)"
			(close-1 'lprAt 'lpiCloStep '(0 (3 (n . b) 0 . g) 3 (q . e) 0 . h) 'anl 'anr))
		(theorem F lpiCloGStep ((M class) (n b r g q e t s h x z y i set))
			#"(((((lpr_only M b (lpr_lambda n q e (lpr_group r t s)) /\ ~ r = mz) /\ x = lpr_isG s g h) /\ z = lpr_isG s g h) /\ y = lpr_isV (lm_clo n b r g) (lm_clo q e t h)) /\ x es. i) /\ z es. i -> lprStep M i y"
			step)
		(theorem F lpiCloG ((M class) (n b r g q e t s h set))
			#"(lpr_only M b (lpr_lambda n q e (lpr_group r t s)) /\ ~ r = mz) /\ lpr_env M s g h -> lpr_value M (lm_clo n b r g) (lm_clo q e t h)"
			(close-1 'lprAt 'lpiCloGStep '(0 (3 (n . b) r . g) 3 (q . e) t . h) 'anl 'anr))
		(theorem F lpiNilStep ((M class) (y i set)) #"mz = mz /\ y = lpr_isG mz lm_nil mz -> lprStep M i y" step)
		(theorem F lpiNil ((M class)) #"lpr_env M mz lm_nil mz" `(ax_mp mEqId ,(close-0 'lprAt 'lpiNilStep '(1 (0 0 . 0) . 0))))
		(theorem F lpiArgsStep ((M class) (q s a c g h j x z y i set))
			#"((((lm_binds q c h j /\ x = lpr_isV a c) /\ z = lpr_isG s g h) /\ y = lpr_isG (lpr_args q s) (lm_pair (ll_args a) g) j) /\ x es. i) /\ z es. i -> lprStep M i y"
			step)
		(theorem F lpiArgs ((M class) (q s a c g h j set))
			#"(lpr_value M a c /\ lpr_env M s g h) /\ lm_binds q c h j -> lpr_env M (lpr_args q s) (lm_pair (ll_args a) g) j"
			(close-2 'lprAt 'lpiArgsStep '(1 (((0 . q) . s) 2 (0 . a) . g) . j) 'anr (fst 'anl) (snd 'anl)))
		(theorem F lpiGroupStep ((M class) (r t s g h j x z y i set))
			#"((((j = lm_recEnv t h /\ x = lpr_isG s g h) /\ z = lpr_isG s g h) /\ y = lpr_isG (lpr_group r t s) (lm_pair (ll_group r) g) j) /\ x es. i) /\ z es. i -> lprStep M i y"
			step)
		(theorem F lpiGroup ((M class) (r t s g h j set))
			#"j = lm_recEnv t h /\ lpr_env M s g h -> lpr_env M (lpr_group r t s) (lm_pair (ll_group r) g) j"
			(close-1 'lprAt 'lpiGroupStep '(1 (((1 r . t) . s) 2 (1 . r) . g) . j) 'anl 'anr))))
