# What the runtime needs of the pass, and what a block of it has to show
(define-library (frontend lisp lower proof linked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(prefix (only (frontend lisp lower proof within) F) frontend/lisp/lower/proof/within:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/linked"))
		(import-unit F frontend/lisp/lower/proof/within:F)
		(define V 'xSetS)

		(def F lz_finishBlock () class #"Tb1 u2")
		(def F lz_runBlock () class #"Tb1 (Tb1 (Tb1 (Tb1 u1)))")
		(def F lz_thenBlock () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 u1))))")
		(def F lz_codesOf ((C class) (dummy q set)) wff
			(flat #"A. q ((pr lz_atEnd q e. C <-> q = lz_finishBlock) /\
				((pr lz_atRun q e. C <-> q = lz_runBlock) /\ (pr lz_atThen q e. C <-> q = lz_thenBlock)))"))
		(def F lz_isNamed ((Y N K class) (dummy m set)) wff #"E. m (N = lp_sym m /\ pr m K e. Y)")
		(def F lz_oneNumber ((Y class) (dummy m n k set)) wff #"A. m A. n A. k (pr m n e. Y /\ pr m k e. Y -> n = k)")
		(def F lz_namesOf ((Y class)) wff
			(flat #"(lz_oneName Y /\ lz_oneNumber Y) /\ ((lz_isNamed Y ln_utf8 mz /\ lz_isNamed Y ln_pure u1) /\
				((lz_isNamed Y ln_bind u2 /\ lz_isNamed Y ln_op (Tb1 u1)) /\ (lz_isNamed Y ln_write u4 /\
					(lz_isNamed Y ln_read (Tb1 u2) /\ lz_isNamed Y ln_fail (Tb0 (Tb1 u1))))))"))
		(def F lz_slotsOf ((L class)) wff
			(flat #"(pr mz ln_ok e. L /\ pr u1 lm_nil e. L) /\ (pr (Tb1 u1) (lp_ok lm_nil) e. L /\ pr (Tb1 (Tb1 u1)) lp_errIo e. L)"))
		(def F lz_linked ((Y C L class)) wff #"(lz_codesOf C /\ lz_numbered C) /\ (lz_namesOf Y /\ lz_slotsOf L)")
		(def F lz_goes ((I T P Y C L H M G K S class) (dummy g set)) wff #"A. g skr_run I T P (lz_sim P Y C L) H M G K (pr S (pr g g))")
		(def F lz_quiet ((T M class) (dummy s t g set)) wff #"A. s A. t A. g (pr s (pr mz t) e. M -> pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. T)")
		(def F lz_mayFail ((M S class) (dummy m n set)) wff #"A. m A. n (bytes_seq m n -> pr S (pr (lm_err m) mz) e. M)")
		(def F lz_mayStop ((M S class)) wff #"pr S (pr lm_gaveUp mz) e. M")

		# -- Silent steps
		(theorem F pub lz_quietCalls ((M class)) #"lz_quiet (lz_callStep M) M"
			'(!! ax_gen s (!! ax_gen t (!! ax_gen g (!! lzSilent s t g h)))))
		(theorem F lzQuietAtC ((M A B class) (s t set)) #"s = A /\ t = B -> (pr s (pr mz t) e. M <-> pr A (pr mz B) e. M)" (proof (by congr)))
		(theorem F lzQuietToC ((T A B class) (s t g h set)) #"(s = A /\ t = B) /\ g = h -> (pr (pr s (pr g g)) (pr mz (pr t (pr g g))) e. T <-> pr (pr A (pr h h)) (pr mz (pr B (pr h h))) e. T)" (proof (by congr)))
		(theorem F lzQuietAt ((T M A B class) (h set) (bound s t g set) (hA #"xSet A") (hB #"xSet B"))
			#"lz_quiet T M /\ pr A (pr mz B) e. M -> pr (pr A (pr h h)) (pr mz (pr B (pr h h))) e. T"
			(wits `((s hA) (t hB) (g ,V))
				`(mpbid (Lsyl lzQuietToC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(Lmpd (mpbird (Lsyl lzQuietAtC (iand ,(at 3 1) ,(at 3 2))) ,(snd (up 3))) ,(all-of '(s t g) (fst (up 3)))))))
		(theorem F lzOnC ((I T S R A B C class) (hB #"xSet B") (hC #"xSet C")) #"pr B (pr mz C) e. T /\ skr_safe I T S R A C -> skr_safe I T S R A B"
			(with-sets '((b (La1i hB)) (c (La1i hC)))
				(λ (d lf rl eq)
					(lf '(skr_safe I T S R A b)
						`(sylc (!! lz_ahead b c) ,(rl '(wcel (pr b (pr mz c)) T) (fst (up d))) ,(rl '(skr_safe I T S R A c) (snd (up d))))))))
		(theorem F lzGoesOnAt ((I T P Y C L H M G K W A B class) (g set) (hA #"xSet A") (hB #"xSet B"))
			#"(lz_quiet T W /\ pr A (pr mz B) e. W) /\ skr_run I T P (lz_sim P Y C L) H M G K (pr B (pr g g)) -> skr_run I T P (lz_sim P Y C L) H M G K (pr A (pr g g))"
			`(exp (Lsyl (lzOnC ,(pS 'hA V V) ,(pS 'hB V V)) (iand (Lsyl (!! lzQuietAt s1 t1 g1 hA hB) ,(pth 'anl 'anl))
				(Lmpd (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (La1i ,(pS 'hB V V)))) ,(pth 'anl 'anr))))))
		(theorem F pub lz_goesOn ((I T P Y C L H M G K W A B class) (hA #"xSet A") (hB #"xSet B"))
			#"(lz_quiet T W /\ pr A (pr mz B) e. W) /\ lz_goes I T P Y C L H M G K B -> lz_goes I T P Y C L H M G K A"
			`(!! iald g (Lsyl (lzGoesOnAt hA hB) (iand anl (Lsyl (!! eal g) anr)))))

		# a step from what the row says
		(theorem F lzStepDoes ((Q O P class) (s e t set)) #"lzDoes Q O P s e t -> pr s (pr e t) e. ll_step Q O P"
			(wits `((y1 ,(pS V V)) (e1 ,V) (t1 ,V))
				`(mpbid (Lsyl skrElL (Lsyl xEq2 ,(at 3 1))) (Lsyl (bi1i xEdge) (Lsyl (bi2i lzStepAt)
					,(ex '(e1 t1)
						`(iand (mEqTrd ,(at 3 1) (opsSym ,(cong2 (at 3 2) (at 3 3))))
							(mpbird ,(at-all 3 'lzDoesC 2 3) ,(up 3)))))))))
		(theorem F lzEndC ((M E class) (s e t set)) #"e = E /\ t = mz -> (pr s (pr e t) e. M <-> pr s (pr E mz) e. M)" (proof (by congr)))
		(define (ends-with event-set does)
			(wits `((e ,event-set) (t ,(num 0)))
				`(mpbid ,(at-all 2 'lzEndC 1 2) (Lsyl lzStepDoes ,does))))
		(theorem F lzSaysI ((E class) (bound m n set)) #"bytes_seq m n /\ E = lm_err m -> lzSays E" (ex '(m n) 'Lid))
		(theorem F lzFails1 ((Q O W class) (s set) (bound m n set)) #"(ll_hands s /\ ~ ll_goes Q O W s) /\ bytes_seq m n -> pr s (pr (lm_err m) mz) e. ll_step Q O W"
			(ends-with (pS (num 1) V) `(orld (orrd (iand ,(fst (up 2)) (iand (Lsyl (!! lzSaysI m n) (iand ,(snd (up 2)) ,(at 2 1))) ,(at 2 2)))))))
		(theorem F pub lz_mayFailAt((Q O W class) (s set)) #"ll_hands s /\ ~ ll_goes Q O W s -> lz_mayFail (ll_step Q O W) s"
			'(!! iald d1 (!! iald d2 (exp (!! lzFails1 d1 d2)))))
		(theorem F pub lz_mayStopAt ((Q O W class) (s set)) #"ll_goes Q O W s \/ ll_hands s -> lz_mayStop (ll_step Q O W) s"
			(ends-with (pS (num 4) (num 0)) `(orrd (iand ,(up 2) (iand ,(at 2 1) ,(at 2 2))))))
		))
