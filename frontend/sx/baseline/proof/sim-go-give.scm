# `sks_go` at arguments and at a value given to the form that waits for it
(define-library (frontend sx baseline proof sim-go-give)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof sim-rel) closed val-set)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-go-pats) go never down)
		(only (frontend sx baseline proof sim-go-eval) other-head by-kont run-from kont-as)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-go-eval) F) frontend/sx/baseline/proof/sim-go-eval:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-go-give"))
		(import-unit F frontend/sx/baseline/proof/sim-go-eval:F)
		(define V 'xSetS)

		(define (at-go d) (string-append "sks_sim Q A " d " z s /\\ (skq_placed Q A N " d " l /\\ sk_step " d " l A = sx_mGo C J) -> sksGoes X Q A C z s"))
		(define is '(Lsyl anr anr))
		(define (step n) (down is n))
		(define (goes n lemma given p) (go `(Lsyl ,lemma ,given) (step n) p))
		(define (stops kind n lemma given) (never kind `(Lsyl ,lemma ,given) (step n)))
		(define what '(Lsyl anl (Lsyl anl (Lsyl skq_type (Lsyl anl anr)))))

		(theorem F sksArgsC ((A U O H G Z N Y D C V W M class)) "(U = V /\\ Z = W) /\\ N = M -> (sks_args A U O H G Z N Y D C <-> sks_args A V O H G W M Y D C)" (proof (by congr)))
		(theorem F sksArgsEnv ((A U O H G Z N Y D C class) (bound j h set)) #"sks_args A U O H G Z N Y D C -> sks_env U G Z"
			(uses '(j h) '(!! sksArgsHas j h) (pth 'anr 'anl 'anl)))
		(theorem F sksGoArgs((X Q A N C J class) (e v o h k l z s set)) (at-go "(sx_dArgs e v o h k)")
			(let
				((e-is (λ (n) (down is (- n 2)))) (bad (λ (kind eq) (stops 'mBad 2 'sksArgsBad (facts (other-head kind 'eArg eq) (other-head kind 'eNil eq))))))
				(note `(Lsyl sksdArgsTy ,what)
					(open `(Lsyl (!! sksSExp a1 b1 c1 m1 m2 m3) ,(pth 'anr 'anl 'anl 'anl 'anl))
						(list '() (open `(Lsyl (!! sksSHead a3 b3 m1 m2) ,(pth (down 'anr 1) 'anl 'anr))
							(list '(a3) (stops 'mEnd 3 'sksArgsCon (facts (down 'anr 1) is)))
							(list '(a3 b3) (by-kont (pth (down 'anr 2) 'anr)
								(let ((known (λ (p) (facts (down 'anr 3) (down is 2) (down is 1) p))))
									(split '(La1i em) (stops 'mEnd 5 'sksArgsCall (known 'anr)) (stops 'mEnd 5 'sksArgsTail (known 'anr))))
								(λ (kind) (stops 'mBad 4 'sksArgsNoRet (facts (down 'anr 2) (down is 1) (other-head kind 'kRet is))))))))
						(list '(a1) (bad 'eVar is))
						(list '(a1 b1 c1) (bad 'eLet is))
						(list '(a1 b1) (bad 'eCon is))
						(list '(a1 b1) (bad 'eCall is))
						(list '(a1 b1 c1) (bad 'eMatch is))
						(list '(a1 b1) (goes 2 'sksArgsNext is
							(uses '(g0 y0 d0 c0) `(Lsyl (!! sks_spineE g0 y0 d0 c0) (Lsyl sks_spine_only ,(down 'anl 2)))
								(let ((args (pth 'anr 'anr 'anl)) (f-set (pS (num 4) 'srd_expSet V)) (parts (down '(Lsyl anl anr) 1)) (e-is (down is 1)))
									`(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V f-set V)) (iand
										(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V V (closed 'sx_kArgs_set V V V V) V `(xSetP ,f-set ,V)) (iand
											(Lsyl (!! sksArgsEnv j5 h5) ,args)
											(Lsyl sksKontArgsI (iand (mpbid (Lsyl sksArgsC (iand (iand ,refl ,refl)
												(mEqTrd (Lsyl natvEq (Lsyl sk_count_argsEq ,e-is)) (Lsyl sksArgsArg ,parts)))) ,args) ,(pth 'anr 'anr 'anr))))))
										(Lsyl (sksEvArg ,V ,V srd_expSet srd_expSet) ,(run-from `(mEqTrd (Lsyl anl anr)
											(Lsyl congr_sxm_ev (iand (mEqTrd (Lsyl congr_srd_exp ,e-is) (sylc srd_expArg (Lsyl anl ,parts) (Lsyl anr ,parts))) (iand ,refl ,refl))))))))))))))))

		# -- A value

		(theorem F sksPastIs ((M P U G class) (bound x q j h set)) #"pNat P /\ A. x A. q A. j (paLT x P -> pr x (pr q j) e. M -> ~ E. h sxm_binds q U G h) -> sks_past M P U G" 'Lid)
		(theorem F sksPastNone ((x set) (Q wff) (bound d set)) #"paLT x mz -> Q"
			(note (uses '(d) '(Lsyl Lid Lid) '(word_ltI (Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl anr))) (mEqTrd (Lsyl (sksAddS smMsSet) (Lsyl indNatCv (Lsyl anl anr))) (Lsyl Tsuceq (Lsyl anr anr)))))
				'(sylc absurd (Lsyl ordZeroLeast (Lsyl (!! sksBelowNat d2) (iand (La1i xSetS) (iand (La1i pZeroNat) anr)))) anl)))
		(theorem F sksPastZ ((M U G class) (bound x q j h d set)) #"sks_past M mz U G"
			'(ax_mp (iani pZeroNat (!! ax_gen x (!! ax_gen q (!! ax_gen j (!! sksPastNone d))))) (!! sksPastIs x q j h)))
		(theorem F sksFromZ ((M class) (bound x y set)) #"sks_from M mz M" '(ax_mp (!! ax_gen x (!! ax_gen y (Lsyl skqPosC skqAdd0))) (!! sksFromI x y)))
		(theorem F sksGoGive ((X Q A N C J class) (t k l z s set)) (at-go "(sx_dGive t k)")
			(let*
				((k-is (λ (n) (down is (- n 2)))) (parts (λ (n) (down '(Lsyl anl anr) (- n 2))))
					# with the state of the source, the 3rd in the context
					(s-is (λ (n) (down '(Lsyl anl anr) (- n 3)))) (t-is (λ (n) (down (pth 'anr 'anr 'anl) (- n 3))))
					(z-is (λ (n) (down (pth 'anr 'anr 'anr 'anl) (- n 3)))) (kont (λ (n) (kont-as (k-is n) (down (pth 'anr 'anr 'anr 'anr) (- n 3)))))
					(v-ty (λ (n) `(Lsyl sksAnonTy (mpbid (Lsyl congr_sx_isSEnv ,(t-is n)) (Lsyl anl ,(down 'anr (- n 1)))))))
					(state (λ (body) (uses '(v0 u0 y0 c0) `(Lsyl (!! sks_giveE v0 u0 y0 c0) (Lsyl sks_give_only ,(down 'anl 2))) body)))
					(source `(mEqTrd ,(s-is 4) (Lsyl congr_sxm_rt (iand ,refl (Lsyl anl anr)))))
					(env (pth 'anr 'anr 'anl)) (rest (pth 'anr 'anr 'anr)))
				(note `(Lsyl sksdGiveTy ,what)
					(by-kont '(Lsyl anr anr)
						(stops 'mEnd 2 'sksGiveRet is)
						(λ (kind)
							(case kind
								((kLet) (state (goes 3 'sksGiveLet (facts (k-is 3) (t-is 3))
									(uses '(g5 a5) `(Lsyl (!! sksKontLet g5 a5) ,(kont 3))
										`(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet `(smSetSet ,V (xSetP sxd_natvSet ,V)) V)) (iand
											(Lsyl sksOfEval (Lsyl ,(state-of 'sks_eval V (closed 'sx_vHas_set V V) (closed 'sx_kRet_set V) `(smSetSet ,V (xSetP sxd_natvSet ,V)) V) (iand
												(mpbird (Lsyl congr_sks_env (iand ,refl (iand ,refl ,(z-is 4)))) (Lsyl sksEnvHasI ,env))
												(Lsyl (sksKontSize ,(closed 'sx_vAnon_set V) ,(closed 'sx_vHas_set V V)) (iand
													,(to `(Lsyl sksSizeA ,(v-ty 4)) `(Lsyl sksSizeH (iand (Lsyl anl (Lsyl anl ,(parts 4))) ,(v-ty 4))))
													(mpbird (Lsyl congr_sks_kont (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,(z-is 4) ,refl))))))
														(Lsyl (sksKontPush ,(val-set V)) (iand ,(v-ty 4) ,rest))))))))
											(Lsyl (sksRtLet ,V ,V sxd_natvSet srd_expSet ,V) ,(run-from source))))))))
								((kMatch) (state (goes 3 'sksGiveMatch (k-is 3)
									(uses '(g5 a5) `(Lsyl (!! sksKontMatch g5 a5) ,(kont 3))
										`(Lsyl sksGoesHere (mpbird (Lsyl congr_sks_sim (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,source)))))
											(Lsyl sksOfRows (Lsyl ,(state-of 'sks_rows 'srd_rowsSet (num 0) 'srd_expSet V V V) (iand (La1i (!! sksPastZ x5 q5 j5 h5 d5))
												(mpbird (Lsyl congr_sks_row (iand ,refl (iand ,refl (iand (Lsyl congr_sx_dRows (iand ,refl (iand ,refl (iand ,(t-is 4) ,refl))))
														(iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,refl))))))))))
													(Lsyl ,(state-of 'sks_row V V V V V) (iand (iand ,refl (iand ,(z-is 4) ,env)) (iand (La1i (!! sksFromZ x5 y5)) ,rest)))))))))))))
								(else (state (goes 3 'sksGiveArgs (k-is 3)
									(uses '(g5 a5 q5 d5) `(Lsyl (!! sksKontArgs g5 a5 q5 d5) ,(kont 3))
										(let ((r-set (pS (num 5) V)))
											`(Lsyl (sksGoesI ,(pS (num 0) 'srd_expSet V r-set V)) (iand
												(Lsyl sksOfSpine (Lsyl ,(state-of 'sks_spine V V V V V V V V `(xSetP ,r-set ,V)) (iand
													(mpbird (Lsyl sksArgsC (iand (iand ,(t-is 4) ,(z-is 4)) ,refl))
														(Lsyl (!! sksArgsGive j6 h6) (iand (iand (Lsyl sksArgsNat (Lsyl anl (Lsyl anl (Lsyl anl ,(parts 4))))) ,(v-ty 4)) ,env)))
													,rest)))
												(Lsyl (sksRtArg ,V ,V srd_expSet ,V) ,(run-from source)))))))))))))))))

