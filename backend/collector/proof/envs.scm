# What jumps and lets make of the environments of a program and of its ghost
(define-library (backend collector proof envs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all sym any-set halves)
		(prefix (only (backend collector proof kept) F) backend/collector/proof/kept:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/envs"))
		(import-unit F backend/collector/proof/kept:F)

		# --The arguments
		(define (args-half use x z)
			`(Lmpd (Lsyl (!! cgf_afterE x) anr) ,(elim '(x)
				`(Lmpd ,(mps use 'anll (snd 'anr)) (!! eximd ,z (anim2d (exp (Lsyl (!! cgf_afterI x) (iand ,(fst (at 2 1)) anr)))))))))
		(theorem F pub cgf_envArgs ((A G T X class)) #"cgf_env A G T -> cgf_env A (yb_args G X) (yb_args T X)"
			(halves 'a 'v 'w (args-half '(!! cgf_envT x v w) 'x 'w) (args-half '(!! cgf_envF x v w) 'x 'v)))
		(theorem F cgf_domName ((T class) (x set) (bound v w set)) #"E. w pr x w e. T -> E. v pr x v e. T"
			`(!! eex w (!! xPut v ,V (sylc xElL (Lsyl xEq2 ,(sym 'anr)) anl))))
		(theorem F cgf_domTo ((A G T class) (x set) (bound v w set)) #"cgf_env A G T -> E. v pr x v e. G -> E. w pr x w e. T"
			(elim '(v) `(Lmpd ,(mps `(!! cgf_envTo w ,V ,V) 'anl 'anr) (!! eximd w (La1i anr)))))
		(theorem F cgf_domFrom ((A G T class) (x set) (bound v w set)) #"cgf_env A G T -> E. w pr x w e. T -> E. v pr x v e. G"
			(elim '(w) `(Lmpd ,(mps `(!! cgf_envFrom v ,V ,V) 'anl 'anr) (!! eximd v (La1i anr)))))
		(theorem F cgf_dom ((A G T class) (x set) (bound v set)) #"cgf_env A G T -> (E. v pr x v e. G <-> E. v pr x v e. T)"
			'(ibid (syl6 (!! cgf_domName v w) (!! cgf_domTo v w)) (syl5 (!! cgf_domName w v) (!! cgf_domFrom v w))))
		(theorem F pub cgf_argsOk ((A G T X class)) #"cgf_env A G T -> (yb_argsOk G X <-> yb_argsOk T X)"
			(named '(aneq1d (!! aleqd i (!! aleqd x (imeqd (La1i Lbiid) (!! cgf_dom v)))))))

		# --The types
		(theorem F cgf_typesC ((G class) (a b i t set) (bound x set)) #"a = i /\ b = t -> (E. x yb_at G a b x <-> E. x yb_at G i t x)" (proof (by congr)))
		(theorem F cgf_typesE ((G class) (i t set) (bound x set)) #"pr i t e. yb_types G -> E. x yb_at G i t x"
			`(Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgf_typesC anl) anr))) (!! xRelE a b ,V ,V)))
		(theorem F cgf_typesI ((G class) (i t set) (bound x set)) #"yb_at G i t x -> pr i t e. yb_types G"
			`(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V
				(iand (iand anlr anr) (mpbird (Lsyl cgf_typesC (iand anlr anr)) (Lsyl (!! iex x) anll)))))))
		(theorem F cgf_pairAs ((v t x set) (bound z set)) #"v = pr t x -> E. z v = pr t z"
			`(!! xPut z ,V (mEqTrd anl (sylc xPairEq ,same ,(sym 'anr)))))
		# a value and its ghost have 1 type
		(define (any-type p) (fst `(xInjD ,V ,V ,any-set ,V ,p)))
		(theorem F cgf_valType ((A class) (t x w set) (bound z set)) #"cgf_val A (pr t x) w -> E. z w = pr t z"
			`(Lmpd (!! cgf_valE k j) (eord
				,(elim '(k j) `(Lsyl (!! cgf_pairAs z) (mEqTrd ,(pth 'anr 'anr 'anr) (Lsyl xEq1 ,(sym (any-type (pth 'anr 'anr 'anl)))))))
				(exp (Lsyl (!! cgf_pairAs z) ,(snd 'anr))))))
		(theorem F cgf_valTypeOf ((A class) (t x v set) (bound z set)) #"cgf_val A v (pr t x) -> E. z v = pr t z"
			`(Lmpd (!! cgf_valE j k) (eord
				,(elim '(j k) `(Lsyl (!! cgf_pairAs z) (mEqTrd ,(pth 'anr 'anr 'anl) (Lsyl xEq1 ,(sym (any-type (pth 'anr 'anr 'anr)))))))
				(exp (Lsyl (!! cgf_pairAs z) ,(sym (snd 'anr)))))))
		(define (types-half use type)
			`(exp (Lmpd (Lsyl (!! cgf_typesE x) anr) ,(elim '(x) `(Lmpd ,(mps use 'anll 'anr) ,(elim '(w) `(Lmpd (Lsyl (!! ,type z) ,(fst 'anr)) ,(elim '(z)
				`(Lsyl (!! cgf_typesI z) (sylc xElL (Lsyl xEq2 anr) ,(snd (at 2 1))))))))))))
		(theorem F cgf_typesSame ((A G T class)) #"cgf_env A G T -> obl_same (yb_types G) (yb_types T)"
			(all '(i t) `(ibid ,(types-half `(!! cgf_envTo w ,V ,(pS V V)) 'cgf_valType) ,(types-half `(!! cgf_envFrom w ,V ,(pS V V)) 'cgf_valTypeOf))))
		(theorem F pub cgf_envTypes ((A G T class)) #"cgf_env A G T -> yb_types G = yb_types T"
			(named '(Lsyl (!! obl_relEq i t a b) cgf_typesSame)))

		# --A new value: Z is it on the other side, set by HZ, EQS the equalities of the 2 values in that case, CG is for their relation
		(define (set-half cg use z hz eqs)
			`(Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp (!! xPut ,z ,hz (iand
					(mpbird ,(apply congr (cons cg (cons same eqs))) ,(pth 'anl 'anl 'anl 'anr))
					(mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,(pth 'anl 'anr 'anl) anr))))))
				(exp (Lmpd ,(mps use (pth 'anl 'anl 'anl) (snd 'anr)) (!! eximd ,z (anim2d (exp
					(mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand ,(pth 'anl 'anr 'anl) anr)))))))))))
		(theorem F pub cgf_envSet ((A G T X V W class) (hV #"xSet V") (hW #"xSet W"))
			#"cgf_env A G T /\ cgf_val A V W -> cgf_env A (yb_set G X V) (yb_set T X W)"
			(let ((is (pth 'anl 'anr 'anr)))
				(halves 'a 'v 'w (set-half 'congr_cgf_val '(!! cgf_envT a v w) 'w 'hW (list is 'anr))
					(set-half 'congr_cgf_val '(!! cgf_envF a v w) 'v 'hV (list 'anr is)))))
		(theorem F pub cgf_slotsSet ((A S T class) (p x y set)) #"cgf_slots A S T /\ cgf_any A x y -> cgf_slots A (yb_set S p x) (yb_set T p y)"
			(let ((is (pth 'anl 'anr 'anr)))
				(halves 'i 'z 'w (set-half 'congr_cgf_any '(!! cgf_slotsTo i z w) 'w V (list is 'anr))
					(set-half 'congr_cgf_any '(!! cgf_slotsFrom i z w) 'z V (list 'anr is)))))))
