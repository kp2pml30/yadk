# The first of the steps of the output for 1 of the program
(define-library (backend object proof goes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof run) F) backend/object/proof/run:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/goes"))
		(import-unit F backend/object/proof/run:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_only ((S A C class) (dummy t set)) wff #"A. t (pr A t e. S -> t = pr mz C)")
		(define F (congr-lemmas F '((obl_only 3 #t))))
		(def F obl_goes ((S R class) (a b set) (dummy c set)) wff #"E. c ((pr a (pr mz c) e. S /\ obl_only S a c) /\ pr c b e. obl_expand S R)")
		(theorem F pub obl_goesStep ((S R class) (a b e c set)) #"obl_goes S R a b -> pr a (pr e c) e. S -> e = mz /\ pr c b e. obl_expand S R"
			`(!! eex d (exp (Lmpd
				(!! opsUse p (La1i ,(pS V V))
					(xInjD ,V ,V ,(num 0) ,V (mEqTrd (opsSym anr) (Lmpd (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr) (Lsyl (!! eal p) (Lsyl (Lsyl anr anll) anl))))))
				(exp (iand anrl (sylc xElL (Lsyl xEq1 (opsSym anrr)) (Lsyl anr anll))))))))
		(theorem F pub obl_goesUb ((S R class) (a b set)) #"obl_goes S R a b -> ~ run_ub S a"
			(named `(!! eex d (mtd (Lsyl notnot1 ,(put-names '() `((p ,(pS (num 0) V))) (λ (lf eq) (lf '(wcel (pr a p) S) '(Lsyl anl anl))))) (La1i anr)))))
		(theorem F pub obl_goesRun ((S R class) (a b set)) #"obl_goes S R a b -> pr a b e. obl_expand S R"
			`(!! eex d (Lsyl (bi2i (!! obl_expandAt s)) @ Lmpd (Lsyl (bi1i (!! obl_expandAt s)) anr) @ !! eximd s @ anim1d @
				Lsyl (!! obl_runsStep q) anl)))

		# --A body of 1 outcome
		(theorem F obl_goesDet1 ((P L R class) (a m g k t b set))
			#"a = yb_state m g k -> (yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m k /\ pr (yb_state m g k) (pr mz t) e. yb_step P L) -> pr t b e. obl_expand (yb_step P L) R -> obl_goes (yb_step P L) R a b"
			# the premises, in the context without the last K
			(let ((lay (λ (k) (pth (up k) 'anl 'anr 'anl 'anl))) (env (λ (k) (pth (up k) 'anl 'anr 'anl 'anr)))
					(det (λ (k) (pth (up k) 'anl 'anr 'anr 'anl))) (step (λ (k) (pth (up k) 'anl 'anr 'anr 'anr))) (a-is (λ (k) (pth (up k) 'anl 'anl))))
				`(exp (exp ,(put-names '() `((c ,V)) (λ (lf eq)
					(lf '(and (and (wcel (pr a (pr (mz) c)) (yb_step P L)) (obl_only (yb_step P L) a c)) (wcel (pr c b) (obl_expand (yb_step P L) R)))
						`(iand
							(iand (sylc xElL (Lsyl xEq1 (opsSym ,(a-is 0))) ,(step 0))
								(!! iald q (exp (!! opsUse s (La1i ,(pS (num 0) V)) (mEqTrd
									,(mps 'abp_ybStepFun (lay 2) (fst (env 2)) (det 2) `(sylc xElL (Lsyl xEq1 ,(a-is 2)) anlr)
										`(sylc xElL (Lsyl xEq2 (opsSym anr)) ,(step 2)))
									anr)))))
							anr))))))))
		(define det-goes '(imp (and (and (yb_layout P L) (abp_ybEnv g)) (and (abp_ybDet P L g m k) (wcel (pr (yb_state m g k) (pr (mz) t)) (yb_step P L))))
			(imp (wcel (pr t b) (obl_expand (yb_step P L) R)) (obl_goes (yb_step P L) R a b))))
		(theorem F obl_goesDet ((P L R K T class) (a m g b set) (hK #"xSet K") (hT #"xSet T"))
			#"a = yb_state m g K -> (yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m K /\ pr (yb_state m g K) (pr mz T) e. yb_step P L) -> pr T b e. obl_expand (yb_step P L) R -> obl_goes (yb_step P L) R a b"
			(of-names '((k hK) (t hT)) `(imp (= a (yb_state m g k)) ,det-goes) 'obl_goesDet1))

		(theorem F pub obl_goesLet ((P L R X F J V class) (m g b a set) (bound g2 set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hV #"xSet V"))
			#"a = yb_state m g (yb_let X F J) -> (yb_layout P L /\ abp_ybEnv g) /\ (abp_ybFunOp F /\ (yb_op P L F g m V m mz /\ ~ V = mz)) -> A. g2 (g2 = yb_set g X V -> pr (yb_state m g2 J) b e. obl_expand (yb_step P L) R) -> obl_goes (yb_step P L) R a b"
			(let ((set `(abp_setSet ,V (xSetP hX hV))))
				`(exp @ !! obl_atName g2 (La1i ,set) @ exp @ Lmpd
					(sylc xElL (Lsyl xEq1 (Lsyl congr_yb_state (iand ,same (iand anrl ,same)))) anrr)
					(Lsyl
						,(mps `(obl_goesDet ,(pS (num 5) 'hX 'hF 'hJ) ,(pS V set 'hJ)) 'anl
							'(iand anrl (iand (Lsyl (obl_detLet hX hF hJ) (iand anrl (Lsyl anl anrr))) (Lsyl (Lsyl (obl_stepLet hX hF hJ hV) anrr) anr))))
						anl))))

		# --A do, of an op that may change memory
		(theorem F obl_stepDo ((P L F J class) (m n g set) (hF #"xSet F") (hJ #"xSet J"))
			#"yb_op P L F g m mz n mz /\ mz = mz -> pr (yb_state m g (yb_do F J)) (pr mz (yb_state n g J)) e. yb_step P L"
			(of-names `((m1 ,V) (g1 ,V) (f hF) (j hJ) (v (xSetN pZeroNat)) (n1 ,V) (e (xSetN pZeroNat)))
				'(imp (and (yb_op P L f g1 m1 v n1 e) (= v (mz))) (wcel (pr (yb_state m1 g1 (yb_do f j)) (pr e (yb_state n1 g1 j))) (yb_step P L)))
				'(!! abp_ybDo m1 g1 f j v n1 e)))
		(theorem F obl_detDo ((P L F J class) (m g set) (hF #"xSet F") (hJ #"xSet J"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ abp_ybFunOp F -> abp_ybDet P L g m (yb_do F J)"
			(named (dis 1 6 (put-names '() '((f hF) (j hJ))
				(λ (lf eq)
					(lf '(and (= (yb_do F J) (yb_do f j)) (abp_ybOpFun P L f g m))
						`(iand ,same ,(mps 'abp_ybOpFunI '(Lsyl anl anl) '(Lsyl anr anl) 'anr))))))))
		(theorem F pub obl_goesDo ((P L R F J class) (m n g b a set) (hF #"xSet F") (hJ #"xSet J"))
			#"a = yb_state m g (yb_do F J) -> (yb_layout P L /\ abp_ybEnv g) /\ (abp_ybFunOp F /\ yb_op P L F g m mz n mz) -> pr (yb_state n g J) b e. obl_expand (yb_step P L) R -> obl_goes (yb_step P L) R a b"
			`(exp ,(mps `(obl_goesDet ,(pS (num 6) 'hF 'hJ) ,(pS V V 'hJ)) 'anl
				`(iand anrl (iand (Lsyl (obl_detDo hF hJ) (iand anrl (Lsyl anl anrr))) (Lsyl (obl_stepDo hF hJ) (iand (Lsyl anr anrr) ,same)))))))
		(define (goes-branch step)
			`(exp ,(mps `(obl_goesDet ,(pS (num 7) 'hC 'hI 'hJ) ,(pS V V (if (eq? step 'obl_stepBranch1) 'hI 'hJ))) 'anl
				`(iand anrl (iand (La1i (ax_mp tru (obl_detBranch hC hI hJ))) (Lsyl (,step hC hI hJ) anrr))))))
		(theorem F pub obl_goesBranch1 ((P L R C I J class) (m g b a set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"a = yb_state m g (yb_branch C I J) -> (yb_layout P L /\ abp_ybEnv g) /\ yb_at g C (yb_bv u1) u1 -> pr (yb_state m g I) b e. obl_expand (yb_step P L) R -> obl_goes (yb_step P L) R a b"
			(goes-branch 'obl_stepBranch1))
		(theorem F pub obl_goesBranch0 ((P L R C I J class) (m g b a set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"a = yb_state m g (yb_branch C I J) -> (yb_layout P L /\ abp_ybEnv g) /\ yb_at g C (yb_bv u1) mz -> pr (yb_state m g J) b e. obl_expand (yb_step P L) R -> obl_goes (yb_step P L) R a b"
			(goes-branch 'obl_stepBranch0))))
