# Runs of the bottom machine through the steps that the output has more than the input. The theorems are on set variables
# first, then on classes that are sets
(define-library (backend object proof run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof sim) F) backend/object/proof/sim:)
		(prefix (only (backend object proof step) F) backend/object/proof/step:)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/run"))
		(import-unit F backend/object/proof/sim:F)
		(import-unit F backend/object/proof/step:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(define F (congr-lemmas F '((abp_ybOpFun 5 #t) (abp_ybDet 5 #t) (yb_op 8 #t))))
		(theorem F obl_natC ((A B class)) #"A = B -> (pNat A <-> pNat B)" '(:steps (by congr)))
		(define V 'xSetS)
		# the theorem F at proofs of its premises
		(define (mps f . args) (fold (λ (acc a) (list 'Lmpd a acc)) (list 'Lsyl f (car args)) (cdr args)))

		(theorem F obl_elR ((A B C class)) #"A = B -> (C e. A <-> C e. B)" '(ibid xElR (Lsyl xElR (opsSym Lid))))
		(theorem F obl_setHere1 ((g g2 x v set)) #"g2 = yb_set g x v -> pr x v e. g2"
			'(mpbird (bitrd (Lsyl obl_elR Lid) (La1i (abpD_setAt xSetS))) (La1i (ax_mp (iani mEqId mEqId) orl))))
		(theorem F pub obl_setHere ((g g2 set) (X V class) (hX #"xSet X") (hV #"xSet V")) #"g2 = yb_set g X V -> pr X V e. g2"
			(of-names '((x hX) (v hV)) '(imp (= g2 (yb_set g x v)) (wcel (pr x v) g2)) 'obl_setHere1))
		(theorem F obl_setThere1 ((g g2 x v y w set)) #"g2 = yb_set g x v -> ~ y = x -> (pr y w e. g2 <-> pr y w e. g)"
			'(exp (bitrd (bitrd (Lsyl obl_elR anl) (La1i (abpD_setAt xSetS))) (Lsyl abp_orNot anr))))
		(theorem F pub obl_setThere ((g g2 set) (X V Y W class) (hX #"xSet X") (hV #"xSet V") (hY #"xSet Y") (hW #"xSet W"))
			#"g2 = yb_set g X V -> ~ Y = X -> (pr Y W e. g2 <-> pr Y W e. g)"
			(of-names '((x hX) (v hV) (y hY) (w hW))
				'(imp (= g2 (yb_set g x v)) (imp (not (= y x)) (iff (wcel (pr y w) g2) (wcel (pr y w) g)))) 'obl_setThere1))
		(theorem F obl_setEnv1 ((g g2 x t w set)) #"g2 = yb_set g x (pr t w) -> pNat w -> abp_ybEnv g -> abp_ybEnv g2"
			`(exp @ exp @ mpbird (Lsyl abpD_envC anll) @ !! opsUse u (La1i (xSetP xSetS xSetS)) @
				mpbid (Lsyl abpD_envC (Lsyl congr_yb_set (iand ,same (iand ,same anr)))) @ sylc (!! abpD_envSet a b)
					,(put-names '() '((a xSetS) (b xSetS)) (λ (lf eq) (lf '(and (= u (pr a b)) (pNat b)) '(iand anr (Lsyl anr anll))))) anlr))
		(theorem F pub obl_setEnv ((g g2 set) (X T W class) (hX #"xSet X") (hT #"xSet T") (hW #"xSet W"))
			#"g2 = yb_set g X (pr T W) -> pNat W -> abp_ybEnv g -> abp_ybEnv g2"
			(of-names '((x hX) (t hT) (w hW)) '(imp (= g2 (yb_set g x (pr t w))) (imp (pNat w) (imp (abp_ybEnv g) (abp_ybEnv g2)))) 'obl_setEnv1))

		# A silent step from a body with no other
		(theorem F obl_runDet1 ((P L R class) (m g k t b set))
			#"(yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m k /\ pr (yb_state m g k) (pr mz t) e. yb_step P L) -> pr t b e. obl_expand (yb_step P L) R -> pr (yb_state m g k) b e. obl_expand (yb_step P L) R"
			(list 'exp
				(with-names `((s ,(pS V V V)) (p ,(pS (num 0) V)))
					(λ (lf eq)
						(let* ((s-is (eq 's '(yb_state m g k))) (p-is (eq 'p '(pr mz t))) (h (fst (up 2))) (old (λ (p) (list 'Lsyl p 'anl)))
								(step (snd (snd h)))
								(only
									(mps 'abp_ybStepFun (old (fst (fst h))) (old (fst (snd (fst h)))) (old (fst (snd h)))
										`(sylc xElL (Lsyl xEq1 ,(old s-is)) anr) (old `(sylc xElL (Lsyl xEq2 (opsSym ,p-is)) ,step)))))
							`(sylc xElL (Lsyl xEq1 ,s-is)
								(Lsyl (bi2i (!! obl_expandAt a)) @ Lmpd (Lsyl (bi1i (!! obl_expandAt a)) ,(snd (up 2))) @ !! eximd a @ anim1d @
									Lsyl (!! obl_runsStep q) (iand (sylc xElL (Lsyl xEq1 (opsSym ,s-is)) ,step)
										(!! iald q @ exp @ mEqTrd ,only ,(old p-is))))))))))
		(define step-rel '(wcel (pr (yb_state m g k) (pr mz t)) (yb_step P L)))
		(define (to-rel t) `(wcel (pr ,t b) (obl_expand (yb_step P L) R)))
		(theorem F obl_runDet ((P L R K T class) (m g b set) (hK #"xSet K") (hT #"xSet T"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m K /\ pr (yb_state m g K) (pr mz T) e. yb_step P L) -> pr T b e. obl_expand (yb_step P L) R -> pr (yb_state m g K) b e. obl_expand (yb_step P L) R"
			(of-names '((k hK) (t hT))
				`(imp (and (and (yb_layout P L) (abp_ybEnv g)) (and (abp_ybDet P L g m k) ,step-rel)) (imp ,(to-rel 't) ,(to-rel '(yb_state m g k))))
				'obl_runDet1))

		# The body of a let or a branch: its only step
		(define let-sets '(hX hF hJ))
		(theorem F obl_stepLet ((P L X F J V class) (m g set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hV #"xSet V"))
			#"yb_op P L F g m V m mz /\ ~ V = mz -> pr (yb_state m g (yb_let X F J)) (pr mz (yb_state m (yb_set g X V) J)) e. yb_step P L"
			(of-names '((m1 xSetS) (g1 xSetS) (x hX) (f hF) (j hJ) (v hV) (n xSetS) (e (xSetN pZeroNat)))
				'(imp (and (yb_op P L f g1 m1 v n e) (not (= v mz))) (wcel (pr (yb_state m1 g1 (yb_let x f j)) (pr e (yb_state n (yb_set g1 x v) j))) (yb_step P L)))
				'(!! abp_ybLet m1 g1 x f j v n e)))
		(theorem F obl_detLet ((P L X F J class) (m g set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ abp_ybFunOp F -> abp_ybDet P L g m (yb_let X F J)"
			(named (dis 0 6 (put-names '() '((x hX) (f hF) (j hJ))
				(λ (lf eq)
					(lf '(and (= (yb_let X F J) (yb_let x f j)) (abp_ybOpFun P L f g m))
						`(iand ,same ,(mps 'abp_ybOpFunI '(Lsyl anl anl) '(Lsyl anr anl) 'anr))))))))
		(theorem F obl_detBranch ((P L C I J class) (m g set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"T. -> abp_ybDet P L g m (yb_branch C I J)"
			(named (dis 3 6 (put-names '() '((c hC) (i hI) (j hJ)) (λ (lf eq) (lf '(= (yb_branch C I J) (yb_branch c i j)) same))))))
		(theorem F obl_stepBranch1 ((P L C I J class) (m g set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_at g C (yb_bv u1) u1 -> pr (yb_state m g (yb_branch C I J)) (pr mz (yb_state m g I)) e. yb_step P L"
			(of-names '((m1 xSetS) (g1 xSetS) (c hC) (i hI) (j hJ))
				'(imp (yb_at g1 c (yb_bv u1) u1) (wcel (pr (yb_state m1 g1 (yb_branch c i j)) (pr mz (yb_state m1 g1 i))) (yb_step P L)))
				'(!! abp_ybBranch1 m1 g1 c i j)))
		(theorem F obl_stepBranch0 ((P L C I J class) (m g set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_at g C (yb_bv u1) mz -> pr (yb_state m g (yb_branch C I J)) (pr mz (yb_state m g J)) e. yb_step P L"
			(of-names '((m1 xSetS) (g1 xSetS) (c hC) (i hI) (j hJ))
				'(imp (yb_at g1 c (yb_bv u1) mz) (wcel (pr (yb_state m1 g1 (yb_branch c i j)) (pr mz (yb_state m1 g1 j))) (yb_step P L)))
				'(!! abp_ybBranch0 m1 g1 c i j)))

		# from A. x (P -> Q) and that there is such an x; the context of `h` has no A. x
		(theorem F obl_atName ((G R wff) (bound x set) (P Q (wff x)) (e #"G -> E. x P") (h #"G -> P /\ Q -> R")) #"G -> A. x (P -> Q) -> R"
			'(exp @ Lmpd (Lsyl (!! alanex x) (iand anr (Lsyl e anl))) @ Lsyl (!! opsElim x (syl5 (iand anr (imp Lid)) h)) anl))
		(theorem F pub obl_runLet ((P L R X F J V class) (m g b set) (bound g2 set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hV #"xSet V"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ (abp_ybFunOp F /\ (yb_op P L F g m V m mz /\ ~ V = mz)) -> A. g2 (g2 = yb_set g X V -> pr (yb_state m g2 J) b e. obl_expand (yb_step P L) R) -> pr (yb_state m g (yb_let X F J)) b e. obl_expand (yb_step P L) R"
			(let ((set `(abp_setSet ,V (xSetP hX hV))))
				`(!! obl_atName g2 (La1i ,set) @ exp @ Lmpd
					(sylc xElL (Lsyl xEq1 (Lsyl congr_yb_state (iand ,same (iand anrl ,same)))) anrr)
					(Lsyl
						(Lsyl (obl_runDet ,(pS (num 5) 'hX 'hF 'hJ) ,(pS V set 'hJ))
							(iand anl (iand (Lsyl (obl_detLet hX hF hJ) (iand anl anrl)) (Lsyl (obl_stepLet hX hF hJ hV) anrr))))
						anl))))
		(define (run-branch step)
			`(Lsyl (obl_runDet ,(pS (num 7) 'hC 'hI 'hJ) ,(pS V V (if (eq? step 'obl_stepBranch1) 'hI 'hJ)))
				(iand anl (iand (La1i (ax_mp tru (obl_detBranch hC hI hJ))) (Lsyl (,step hC hI hJ) anr)))))
		(theorem F pub obl_runBranch1 ((P L R C I J class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ yb_at g C (yb_bv u1) u1 -> pr (yb_state m g I) b e. obl_expand (yb_step P L) R -> pr (yb_state m g (yb_branch C I J)) b e. obl_expand (yb_step P L) R"
			(run-branch 'obl_stepBranch1))
		(theorem F pub obl_runBranch0 ((P L R C I J class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ yb_at g C (yb_bv u1) mz -> pr (yb_state m g J) b e. obl_expand (yb_step P L) R -> pr (yb_state m g (yb_branch C I J)) b e. obl_expand (yb_step P L) R"
			(run-branch 'obl_stepBranch0))
		(theorem F obl_runEnd1 ((S R class) (a b set)) #"pr a b e. R -> pr a b e. obl_expand S R"
			`(Lsyl (bi2i (!! obl_expandAt c)) @ !! xPut c xSetS @ iand (Lsyl obl_runs0 anr) (sylc xElL (Lsyl xEq1 (opsSym anr)) anl)))
		(theorem F pub obl_runEnd ((S R A class) (b set) (hA #"xSet A")) #"pr A b e. R -> pr A b e. obl_expand S R"
			(of-names '((a hA)) '(imp (wcel (pr a b) R) (wcel (pr a b) (obl_expand S R))) 'obl_runEnd1))))
