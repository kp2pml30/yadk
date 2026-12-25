# The rules of backend/collector/proof/walk.scm with the number of the steps
(define-library (backend baseline proof counted)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/counted"))
		(import-unit F backend/collector/proof/walk:F)
		(define str string-append)
		(define (raw p) `(Lsyl (bi1i mSetEq) ,p))

		# --Runs of N steps. A state goes on for N steps from wherever it was reached, so that a step in front needs no induction
		(def F blp_expand ((S R N class) (dummy a b z k c m set)) class
			#"relationClass a b (pNat N /\ A. z A. k (finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (m = pAdd k N /\ (foldVal z (obl_det S) m c /\ pr c b e. R))))")
		(theorem F blp_expandAt ((S R N class) (a b set) (bound z k c m set))
			#"pr a b e. blp_expand S R N <-> pNat N /\ A. z A. k (finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (m = pAdd k N /\ (foldVal z (obl_det S) m c /\ pr c b e. R)))"
			(let ((keep '(La1i Lbiid)))
				`(bitr (bicom xEdge) (!! relationAt x y @ exp @ aneqd ,keep (!! aleqd z @ !! aleqd k @ imeqd
					(aneqd ,keep (Lsyl foldR anl))
					(!! exeqd c @ !! exeqd m @ aneqd ,keep (aneqd ,keep (Lsyl obl_elL (Lsyl xEq2 (Lsyl (bi2i mSetEq) anr))))))))))
		(theorem F blp_natUp ((N class)) #"pNat N -> pNat (ms N)" (proof (by lia)))
		(theorem F blp_shift ((M K N L class)) #"(pNat K /\ pNat N) /\ (L = ms K /\ M = pAdd L N) -> M = pAdd K (ms N)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blp_none ((M K class)) #"pNat K /\ M = K -> M = pAdd K mz" (proof (by lia :cert ((0 1)))))
		(theorem F blp_all ((M K N class)) #"pNat N /\ (K = mz /\ M = pAdd K N) -> M = N" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blp_nat ((S R N class) (a b set)) #"pr a b e. blp_expand S R N -> pNat N" (named '(Lsyl anl (bi1i (!! blp_expandAt z k c m)))))
		(theorem F blp_from ((S R N class) (a b set) (bound z k c m set))
			#"pr a b e. blp_expand S R N -> finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (m = pAdd k N /\ (foldVal z (obl_det S) m c /\ pr c b e. R))"
			'(Lsyl (!! eal k) (Lsyl (!! eal z) (Lsyl anr (bi1i (!! blp_expandAt z k c m))))))
		(theorem F blp_snoc ((S class) (z a d set) (bound k n v w set))
			#"(foldVal z (obl_det S) k a /\ zSucc k n) /\ iterEdge a d (obl_det S) -> foldVal z (obl_det S) n d"
			(let ((v (raw (at 2 1))) (w (raw (at 2 2))))
				`(!! opsUse v (La1i xSetS) @ !! opsUse w (La1i xSetS) @ mpbid (Lsyl foldR ,w) ,(mps 'foldSucc
					`(mpbird (Lsyl foldR ,v) ,(pth (up 2) 'anl 'anl)) (pth (up 2) 'anl 'anr) `(mpbird (Lsyl edgeL ,v) (mpbird (Lsyl edgeR ,w) ,(pth (up 2) 'anr)))))))
		(theorem F blp_first ((S R N class) (a d b set) (bound z k n c m v w set))
			#"iterEdge a d (obl_det S) -> pr d b e. blp_expand S R N -> pr a b e. blp_expand S R (ms N)"
			`(exp (Lsyl (bi2i (!! blp_expandAt z k c m)) (iand (Lsyl blp_natUp (Lsyl blp_nat anr))
				(!! iald z @ !! iald k @ exp @ !! opsUse n (La1i successorExists) @ Lmpd
					(Lmpd (iand (sylc finiteStep ,(fst (at 2 1)) ,(at 2 2)) (Lsyl (!! blp_snoc k n v w) (iand (iand ,(snd (at 2 1)) ,(at 2 2)) ,(fst (up 2)))))
						(Lsyl (!! blp_from z n c m) ,(snd (up 2))))
					(!! eximd c @ !! eximd m @ exp (iand
						(Lsyl blp_shift (iand (iand (Lsyl indNatCv ,(fst (at 3 1))) (Lsyl blp_nat ,(snd (up 3)))) (iand (Lsyl mSuccBridge ,(at 3 2)) ,(fst (at 3 3)))))
						,(snd (at 3 3)))))))))
		(theorem F blp_last ((S R class) (a b set) (bound z k c m set)) #"pr a b e. R -> pr a b e. blp_expand S R mz"
			`(Lsyl (bi2i (!! blp_expandAt z k c m)) (iand (La1i pZeroNat) (!! iald z @ !! iald k @ exp @ !! xPut c ,V @ !! xPut m ,V @ iand
				(Lsyl blp_none (iand (Lsyl indNatCv ,(fst (at 3 1))) ,(at 3 3)))
				(iand (mpbird (Lsyl foldL ,(raw (at 3 3))) (mpbird (Lsyl foldR ,(raw (at 3 2))) ,(snd (at 3 1))))
					(sylc xElL (Lsyl xEq1 (opsSym ,(at 3 2))) ,(up 3)))))))
		(theorem F pub blp_count ((S R N class) (a b set) (bound c m set))
			#"pr a b e. blp_expand S R N -> E. c E. m (m = N /\ (foldVal a (obl_det S) m c /\ pr c b e. R))"
			(named `(!! opsUse z (La1i xSetS) @ !! opsUse k (La1i emptySet) @ Lmpd
				(Lmpd (iand (Lsyl finiteZero anr) (mpbid (Lsyl foldR ,(raw (at 2 1))) (Lsyl foldZero anr))) (Lsyl (!! blp_from z k c m) ,(up 2)))
				(!! eximd c @ !! eximd m @ exp (iand
					(Lsyl blp_all (iand (Lsyl blp_nat ,(up 3)) (iand (Lsyl mZeroBridge ,(at 3 2)) ,(fst (at 3 3)))))
					(iand (mpbid (Lsyl foldInit ,(raw (at 3 1))) ,(pth (at 3 3) 'anr 'anl)) ,(pth (at 3 3) 'anr 'anr)))))))

		# --1 step of a body that has no other
		(define (to-rel t n) `(wcel (pr ,t b) (blp_expand (yb_step P L) R ,n)))
		(theorem F blp_runDet1 ((P L R N class) (m g k t b set) (bound q z1 k1 n1 c1 m1 v1 w1 set))
			#"(yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m k /\ pr (yb_state m g k) (pr mz t) e. yb_step P L) -> pr t b e. blp_expand (yb_step P L) R N -> pr (yb_state m g k) b e. blp_expand (yb_step P L) R (ms N)"
			(list 'exp
				(with-names `((s ,(pS V V V)) (p ,(pS (num 0) V)))
					(λ (lf eq)
						(let* ((s-is (eq 's '(yb_state m g k))) (p-is (eq 'p '(pr mz t))) (h (fst (up 2))) (old (λ (p) (list 'Lsyl p 'anl))) (step (snd (snd h))))
							`(sylc xElL (Lsyl xEq1 ,s-is) ,(mps '(!! blp_first z1 k1 n1 c1 m1 v1 w1)
								`(Lsyl (bi2i (!! obl_detAt q)) (iand (sylc xElL (Lsyl xEq1 (opsSym ,s-is)) ,step)
									(!! iald q @ exp @ mEqTrd ,(mps 'abp_ybStepFun (old (fst (fst h))) (old (fst (snd (fst h)))) (old (fst (snd h)))
										`(sylc xElL (Lsyl xEq1 ,(old s-is)) anr) (old `(sylc xElL (Lsyl xEq2 (opsSym ,p-is)) ,step))) ,(old p-is))))
								(snd (up 2)))))))))
		(theorem F blp_runDet ((P L R N K T class) (m g b set) (hK #"xSet K") (hT #"xSet T"))
			#"(yb_layout P L /\ abp_ybEnv g) /\ (abp_ybDet P L g m K /\ pr (yb_state m g K) (pr mz T) e. yb_step P L) -> pr T b e. blp_expand (yb_step P L) R N -> pr (yb_state m g K) b e. blp_expand (yb_step P L) R (ms N)"
			(of-names '((k hK) (t hT))
				`(imp (and (and (yb_layout P L) (abp_ybEnv g)) (and (abp_ybDet P L g m k) (wcel (pr (yb_state m g k) (pr (mz) t)) (yb_step P L)))) (imp ,(to-rel 't 'N) ,(to-rel '(yb_state m g k) '(ms N))))
				'(!! blp_runDet1 q z1 k1 n1 c1 m1 v1 w1)))

		# --The bodies op by op, as `cgr_goes` and `cgr_ok` with N steps to go
		(def F blp_goes ((P L R M G K B N class)) wff #"abp_ybEnv G -> pr (yb_state M G K) B e. blp_expand (yb_step P L) R N")
		(def F blp_ok ((P L R I M G B N class) (dummy j set)) wff #"E. j (pr I (pr (yb_types G) j) e. P /\ blp_goes P L R M G j B N)")
		(define F (congr-lemmas F '((blp_goes 8 #t) (blp_ok 8 #t))))
		(theorem F pub blp_enter ((P L R I M G J N class) (b set) (hJ #"xSet J"))
			#"pr I (pr (yb_types G) J) e. P -> blp_goes P L R M G J b N -> blp_ok P L R I M G b N"
			`(exp ,(put-names '() '((j hJ)) (λ (lf eq) (lf '(and (wcel (pr I (pr (yb_types G) j)) P) (blp_goes P L R M G j b N)) 'Lid)))))
		(define at-sets '((m hM) (g hG)))
		(define (goes-to m g k n) `(blp_goes P L R ,m ,g ,k b ,n))
		# in the context (LAYOUT /\ FACT) /\ GOES /\ abp_ybEnv g
		(define layout-env `(iand ,(pth (up 2) 'anl) anr))
		(define given (pth (up 2) 'anr))
		(theorem F blp_envSet ((X U Y class) (g set) (bound h set) (hX #"xSet X") (hU #"xSet U") (hY #"xSet Y")) #"abp_ybEnv g /\ pNat Y -> abp_ybEnv (yb_set g X (pr U Y))"
			`(!! opsUse h (La1i (abp_setSet ,V (xSetP hX (xSetP hU hY)))) (mpbid (Lsyl abpD_envC anr) ,(mps '(obl_setEnv hX hU hY) 'anr 'anlr 'anll))))
		(theorem F blp_let1 ((P L R X F J U Y N class) (m g b set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"yb_layout P L /\ obl_does P L F g m U Y -> blp_goes P L R m (yb_set g X (pr U Y)) J b N -> blp_goes P L R m g (yb_let X F J) b (ms N)"
			`(exp (exp ,(mps `(blp_runDet ,(pS (num 5) 'hX 'hF 'hJ) ,(pS V `(abp_setSet ,V (xSetP hX (xSetP hU hY))) 'hJ))
				`(iand ,layout-env (iand (Lsyl (obl_detLet hX hF hJ) (iand ,layout-env (Lsyl anl ,given)))
					(Lsyl (obl_stepLet hX hF hJ (xSetP hU hY)) (iand (Lsyl anl (Lsyl anr ,given)) (La1i (xPairNe hU))))))
				`(Lmpd (Lsyl (!! blp_envSet h hX hU hY) (iand anr (Lsyl anr (Lsyl anr ,given)))) anlr)))))
		(theorem F pub blp_let ((P L R M G X F J U Y N class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"yb_layout P L /\ obl_does P L F G M U Y -> blp_goes P L R M (yb_set G X (pr U Y)) J b N -> blp_goes P L R M G (yb_let X F J) b (ms N)"
			(of-names at-sets `(imp (and (yb_layout P L) (obl_does P L F g m U Y)) (imp ,(goes-to 'm '(yb_set g X (pr U Y)) 'J 'N) ,(goes-to 'm 'g '(yb_let X F J) '(ms N))))
				'(blp_let1 hX hF hJ hU hY)))
		(theorem F blp_do1 ((P L R F J N class) (m n g b set) (hF #"xSet F") (hJ #"xSet J"))
			#"yb_layout P L /\ (abp_ybFunOp F /\ yb_op P L F g m mz n mz) -> blp_goes P L R n g J b N -> blp_goes P L R m g (yb_do F J) b (ms N)"
			`(exp (exp ,(mps `(blp_runDet ,(pS (num 6) 'hF 'hJ) ,(pS V V 'hJ))
				`(iand ,layout-env (iand (Lsyl (obl_detDo hF hJ) (iand ,layout-env (Lsyl anl ,given))) (Lsyl (obl_stepDo hF hJ) (iand (Lsyl anr ,given) ,same))))
				'(Lmpd anr anlr)))))
		(theorem F pub blp_do ((P L R M N G F J K class) (b set) (hM #"xSet M") (hN #"xSet N") (hG #"xSet G") (hF #"xSet F") (hJ #"xSet J"))
			#"yb_layout P L /\ (abp_ybFunOp F /\ yb_op P L F G M mz N mz) -> blp_goes P L R N G J b K -> blp_goes P L R M G (yb_do F J) b (ms K)"
			(of-names (cons '(n hN) at-sets)
				`(imp (and (yb_layout P L) (and (abp_ybFunOp F) (yb_op P L F g m (mz) n (mz)))) (imp ,(goes-to 'n 'g 'J 'K) ,(goes-to 'm 'g '(yb_do F J) '(ms K))))
				'(blp_do1 hF hJ)))
		(define (branch step j)
			`(exp (exp ,(mps `(blp_runDet ,(pS (num 7) 'hC 'hI 'hJ) ,(pS V V j))
				`(iand ,layout-env (iand (La1i (ax_mp tru (obl_detBranch hC hI hJ))) (Lsyl (,step hC hI hJ) ,given))) '(Lmpd anr anlr)))))
		(define (branch-stmt bit j) `(imp (and (yb_layout P L) (yb_at g C (yb_bv (u1)) ,bit)) (imp ,(goes-to 'm 'g j 'N) ,(goes-to 'm 'g '(yb_branch C I J) '(ms N)))))
		(theorem F blp_yes1 ((P L R C I J N class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at g C (yb_bv u1) u1 -> blp_goes P L R m g I b N -> blp_goes P L R m g (yb_branch C I J) b (ms N)" (branch 'obl_stepBranch1 'hI))
		(theorem F blp_no1 ((P L R C I J N class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at g C (yb_bv u1) mz -> blp_goes P L R m g J b N -> blp_goes P L R m g (yb_branch C I J) b (ms N)" (branch 'obl_stepBranch0 'hJ))
		(theorem F pub blp_yes ((P L R M G C I J N class) (b set) (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at G C (yb_bv u1) u1 -> blp_goes P L R M G I b N -> blp_goes P L R M G (yb_branch C I J) b (ms N)"
			(of-names at-sets (branch-stmt '(u1) 'I) '(blp_yes1 hC hI hJ)))
		(theorem F pub blp_no ((P L R M G C I J N class) (b set) (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at G C (yb_bv u1) mz -> blp_goes P L R M G J b N -> blp_goes P L R M G (yb_branch C I J) b (ms N)"
			(of-names at-sets (branch-stmt '(mz) 'J) '(blp_no1 hC hI hJ)))
		(theorem F blp_jump1 ((P L R K B E N class) (m g b set) (bound j set) (hK #"xSet K") (hB #"xSet B"))
			#"yb_layout P L /\ (abp_ybEnv g -> cgr_args g B E) -> blp_ok P L R K m E b N -> blp_goes P L R m g (yb_jump K B) b (ms N)"
			(let* ((args `(Lmpd ,(at 3 2) ,(pth (up 3) 'anr))) (is (snd args)) (env (at 3 2)))
				`(exp (exp (Lmpd ,(at 2 1) (!! opsElim j (exp ,(mps `(blp_runDet ,(pS (num 8) 'hK 'hB) ,(pS V `(obl_argsSetC ,V hB) V))
					`(iand (iand ,(pth (up 3) 'anl) ,env) (iand (La1i (ax_mp tru (obl_detJump hK hB))) (Lsyl (obl_stepJump hK hB ,V) (iand ,(fst args)
						(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl congr_yb_types (opsSym ,is)))) anrl)))))
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same `(opsSym ,is) same))
						(Lmpd (mpbid (Lsyl abpD_envC ,is) (Lsyl (obl_envArgs hB) (iand ,env ,(fst args)))) anrr))))))))))
		(theorem F pub blp_jump ((P L R M G K B E N class) (b set) (hM #"xSet M") (hG #"xSet G") (hK #"xSet K") (hB #"xSet B"))
			#"yb_layout P L /\ (abp_ybEnv G -> cgr_args G B E) -> blp_ok P L R K M E b N -> blp_goes P L R M G (yb_jump K B) b (ms N)"
			(of-names at-sets `(imp (and (yb_layout P L) (imp (abp_ybEnv g) (cgr_args g B E))) (imp (blp_ok P L R K m E b N) ,(goes-to 'm 'g '(yb_jump K B) '(ms N))))
				'(!! blp_jump1 j hK hB)))
))
