# The targets of ref_new, from a step of the program at it
(define-library (backend object proof newgoal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof simjump) F) backend/object/proof/simjump:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/newgoal"))
		(import-unit F backend/object/proof/simjump:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define str string-append)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		(theorem F obl_firstEq ((A B class) (bound o set)) #"A = B -> (E. o pr u1 o e. A <-> E. o pr u1 o e. B)" '(!! exeqd o obl_elR))

		# --The step. In the context (k = NEW /\ the parts of the step)
		(theorem F pub obl_srcNew ((P class) (h m g r b j a c d k t set) (bound x y i w o set))
			#"k = yo_new r b j a c d -> yo_newStep P h m g k t -> E. x E. y E. i E. w ((yb_at g r (yb_bv u40) x /\ yb_at g b (yb_bv u40) y) /\ (((yb_argsOk g a /\ ~ E. o pr u1 o e. a) /\ yo_enters P j (yo_newArgs g a mz) i) /\ (yb_argsOk g d /\ yo_enters P c (yb_args g d) w)))"
			(let* ((two (pS V V)) (s4 (list 'xSetP two two)) (s3 (list 'xSetP V s4)) (s2 (list 'xSetP V s3)) (part (λ path (apply pth (cons 'anr path))))
					(inj (λ (a b p) `(xInjD ,a ,b ,a ,b ,p)))
					(all-eq (inj (num 12) s2 `(mEqTrd (opsSym anl) ,(part 'anl 'anl 'anl 'anl)))) (r-eq (inj V s3 (snd all-eq))) (b-eq (inj V s4 (snd r-eq))) (ends (inj two two (snd b-eq)))
					(ja (inj V V (fst ends))) (cd (inj V V (snd ends))))
				(named `(exp (Lmpd anr ,(elim '(r1 b1 j1 a1 c1 d1 x1 y1 k1 l1) `(Lsyl
					,(put-names `((r . ,(fst r-eq)) (b . ,(fst b-eq)) (j . ,(fst ja)) (a . ,(snd ja)) (c . ,(fst cd)) (d . ,(snd cd))) `((x ,V) (y ,V) (i ,V) (w ,V)) (λ (lf eq)
						`(iand ,(lf '(and (yb_at g r N x) (yb_at g b N y)) (part 'anl 'anl 'anl 'anr))
							(iand (iand (iand ,(lf '(yb_argsOk g a) (part 'anl 'anl 'anr 'anl 'anl))
										(mpbird (noteqd (Lsyl (!! obl_firstEq o) (Lsyl ,(snd ja) ,(up 4)))) ,(pth (up 4) 'anr 'anl 'anl 'anr 'anl 'anr)))
									,(lf '(yo_enters P j (yo_newArgs g a (mz)) i) (part 'anl 'anl 'anr 'anr)))
								,(lf '(and (yb_argsOk g d) (yo_enters P c (yb_args g d) w)) (part 'anl 'anr))))))
					(iand anll anr))))))))

		(theorem F pub obl_fitsNew ((G A O class) (hO #"xSet O")) #"obl_fitsEnv G -> obl_fitsEnv (yo_newArgs G A O)"
			`(!! iald y1 (!! iald v1 (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp (mpbird (Lsyl congr_obl_fitsVal anrr) (La1i (obl_fitsAny ,(pS (num 1) 'hO)))))
				(exp (Lmpd anrr (Lsyl (!! eal v1) (Lsyl (!! eal y1) (Lsyl obl_fitsArgs ,(up 2))))))))))))

		(theorem F obl_goodAt ((S R M H L A G P Q K K2 class) (b set)) #"K2 = K -> obl_good S R M H L A G P Q K b -> obl_good S R M H L A G P Q K2 b"
			(named `(exp (!! iald n1 (!! iald g1 (exp (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same same '(opsSym anll))) (Lmpd anr (Lsyl (!! eal g1) (Lsyl (!! eal n1) anlr))))))))))
		# the body is typed in every environment with these types
		(theorem F obl_bodyIn ((T S G G2 class))
			#"obl_inBody T (ol_params S (sx_B1 sx_Z)) G /\ ((sx_isList__OTy S /\ yb_types G2 = sxd_from1 (yod_ty S)) /\ obl_fitsEnv G2) -> obl_inBody T (ol_params S (sx_B1 sx_Z)) G2"
			`(iand (Lsyl anl anl) (iand ,(pth 'anl 'anr 'anl) (iand (Lsyl obl_paramsKnown (Lsyl anl anr)) (Lsyl anr anr)))))

		# --The targets. In the context of the premise and then the facts of obl_entersBody
		(define sides "((obl_matched X /\\ Z = sxd_cons U (sxd_prog (ol_blocks X))) /\\ obl_fitsEnv g)")
		(define from1 '(ax_mp xSetS sxd_from1Set))
		(define args-set `(obl_argsSetC ,V ,from1))
		(define (made-set o) `(abp_setSet (obl_argsSetC ,V (ax_mp ,from1 sxd_from1Set)) (xSetP ,(num 1) (xSetP ,(pS (num 2) (num 0)) (xSetP ,(num 1) ,o)))))
		# ENV-SET and FITS are of the environment ENV that the block is entered with, GOES has all the ways to go on there
		(define (target env env-set fits goes)
			`(Lmpd (Lsyl (!! obl_entersBody s1 k1 hJ ,env-set ,V) (iand (Lsyl anl anl) (iand ,(pth 'anr 'anr 'anr) ,fits))) ,(elim '(s1 k1)
				(put-names '() `((s ,V) (t sxd_trSet)) (λ (lf eq)
					`(iand (iand ,(pth (up 2) 'anl 'anr 'anl) (iand ,(pth (up 2) 'anl 'anr 'anr 'anl)
							,(lf `(and (and (sx_isList__OTy s) (= TYPES (sxd_from1 (yod_ty s)))) (wcel (pr K (pr (sxd_from1 (sxd_ty (obl_sig s))) t)) Z)) (pth 'anr 'anr))))
						,(goes (eq 't #f) (λ (d . path) (apply pth (cons (up (+ d 2)) path))))))))))
		(define (state-is d o) `(mEqTrd ,o ,(congr 'congr_yo_state same same same (pth d 'anr 'anl 'anl))))
		(theorem F pub obl_to1I ((X Z U D L M H Y W N J B class) (g l q k n i set) (bound s t set) (hM #"xSet M") (hJ #"xSet J") (hB #"xSet B"))
			(str sides " /\\ ((obl_avoid n k /\\ obl_up n B) /\\ (yb_argsOk g (sxd_from1 (sxd_from1 n)) /\\ yo_enters (yod_prog X) J (yo_newArgs g (sxd_from1 (sxd_from1 n)) mz) i)) -> E. s E. t obl_to1 Z D (obl_rel L) M H Y W L g q k n B s (ms J) t i")
			(named (target 'G (made-set Z) `(Lsyl (obl_fitsNew ,Z) (Lsyl anr anl)) (λ (t-is ctx)
				(all '(o1 h1 f1 n1 u1_) `(exp (sylc obl_goodAt (Lsyl ,t-is anl)
					(Lsyl (obl_relGood ,V hM ,(made-set V) ,V ,V ,V) (iand
						(Lsyl obl_bodyIn (iand ,(ctx 1 'anr 'anl 'anr) (iand
							(iand ,(ctx 1 'anr 'anr 'anl 'anl) (mEqTrd (La1i (obl_newTypes ,(pS (num 2) (num 0)) ,(pS (num 1) V) ,(pS (num 1) Z))) ,(ctx 1 'anr 'anr 'anl 'anr)))
							(Lsyl (obl_fitsNew ,V) ,(ctx 1 'anl 'anl 'anr)))))
						,(state-is (ctx 1) 'anrr))))))))))
		(theorem F pub obl_to2I ((X Z U D L M H J B class) (g a l p q k n i set) (bound s t set) (hM #"xSet M") (hH #"xSet H") (hJ #"xSet J") (hB #"xSet B"))
			(str sides " /\\ ((obl_avoid n k /\\ obl_up n B) /\\ (yb_argsOk g (sxd_from1 n) /\\ yo_enters (yod_prog X) J (yb_args g (sxd_from1 n)) i)) -> E. s E. t obl_to2 Z D (obl_rel L) M H L a g p q k n B s (ms J) t i")
			(named (target 'G args-set '(Lsyl obl_fitsArgs (Lsyl anr anl)) (λ (t-is ctx)
				`(!! iald u1_ (exp (sylc obl_goodAt (Lsyl ,t-is anl)
					(Lsyl (obl_relGood hH hM ,args-set ,V ,V ,V) (iand ,(ctx 1 'anr 'anl 'anr) ,(state-is (ctx 1) 'anr))))))))))
		))
