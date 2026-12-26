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

		(theorem F blp_finAt ((n v set) (bound a b set)) #"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n" '(relationAt @ a1d opsFiniteEq))
		(theorem F pub blp_foldFin ((R class) (a b c set)) #"foldVal a R b c -> finiteNat b"
			'(Lsyl (bi1i (!! blp_finAt d1 d2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i blp_finAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i blp_finAt) @ sylc finiteStep (Lsyl (bi1i blp_finAt) anll) anlr))
				foldInduction))
		# from a proof P of `foldVal z R m c`
		(define (count-nat p) `(Lsyl indNatCv (Lsyl blp_foldFin ,p)))

		# --Runs of at most N steps. A state goes on from wherever it was reached, so that a step in front needs no induction
		(def F blp_expand ((S R N class) (dummy a b z k c m set)) class
			#"relationClass a b (pNat N /\ A. z A. k (finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (~ paLT (pAdd k N) m /\ (foldVal z (obl_det S) m c /\ pr c b e. R))))")
		(theorem F blp_expandAt ((S R N class) (a b set) (bound z k c m set))
			#"pr a b e. blp_expand S R N <-> pNat N /\ A. z A. k (finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (~ paLT (pAdd k N) m /\ (foldVal z (obl_det S) m c /\ pr c b e. R)))"
			(let ((keep '(La1i Lbiid)))
				`(bitr (bicom xEdge) (!! relationAt x y @ exp @ aneqd ,keep (!! aleqd z @ !! aleqd k @ imeqd
					(aneqd ,keep (Lsyl foldR anl))
					(!! exeqd c @ !! exeqd m @ aneqd ,keep (aneqd ,keep (Lsyl obl_elL (Lsyl xEq2 (Lsyl (bi2i mSetEq) anr))))))))))
		(theorem F blp_natUp ((N class)) #"pNat N -> pNat (ms N)" (proof (by lia)))
		(theorem F blp_shift ((M K N L class)) #"(pNat K /\ (pNat N /\ pNat M)) /\ (L = ms K /\ ~ paLT (pAdd L N) M) -> ~ paLT (pAdd K (ms N)) M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blp_none ((M K class)) #"pNat K /\ M = K -> ~ paLT (pAdd K mz) M" (proof (by lia :cert ((0 1)))))
		(theorem F blp_all ((M K N class)) #"(pNat N /\ pNat M) /\ (K = mz /\ ~ paLT (pAdd K N) M) -> ~ paLT N M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blp_nat ((S R N class) (a b set)) #"pr a b e. blp_expand S R N -> pNat N" (named '(Lsyl anl (bi1i (!! blp_expandAt z k c m)))))
		(theorem F blp_from ((S R N class) (a b set) (bound z k c m set))
			#"pr a b e. blp_expand S R N -> finiteNat k /\ foldVal z (obl_det S) k a -> E. c E. m (~ paLT (pAdd k N) m /\ (foldVal z (obl_det S) m c /\ pr c b e. R))"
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
						(Lsyl blp_shift (iand (iand (Lsyl indNatCv ,(fst (at 3 1))) (iand (Lsyl blp_nat ,(snd (up 3))) ,(count-nat (pth (at 3 3) 'anr 'anl))))
							(iand (Lsyl mSuccBridge ,(at 3 2)) ,(fst (at 3 3)))))
						,(snd (at 3 3)))))))))
		(theorem F blp_last ((S R class) (a b set) (bound z k c m set)) #"pr a b e. R -> pr a b e. blp_expand S R mz"
			`(Lsyl (bi2i (!! blp_expandAt z k c m)) (iand (La1i pZeroNat) (!! iald z @ !! iald k @ exp @ !! xPut c ,V @ !! xPut m ,V @ iand
				(Lsyl blp_none (iand (Lsyl indNatCv ,(fst (at 3 1))) ,(at 3 3)))
				(iand (mpbird (Lsyl foldL ,(raw (at 3 3))) (mpbird (Lsyl foldR ,(raw (at 3 2))) ,(snd (at 3 1))))
					(sylc xElL (Lsyl xEq1 (opsSym ,(at 3 2))) ,(up 3)))))))
		(theorem F pub blp_count ((S R N class) (a b set) (bound c m set))
			#"pr a b e. blp_expand S R N -> E. c E. m (~ paLT N m /\ (foldVal a (obl_det S) m c /\ pr c b e. R))"
			(named `(!! opsUse z (La1i xSetS) @ !! opsUse k (La1i emptySet) @ Lmpd
				(Lmpd (iand (Lsyl finiteZero anr) (mpbid (Lsyl foldR ,(raw (at 2 1))) (Lsyl foldZero anr))) (Lsyl (!! blp_from z k c m) ,(up 2)))
				(!! eximd c @ !! eximd m @ exp (iand
					(Lsyl blp_all (iand (iand (Lsyl blp_nat ,(up 3)) ,(count-nat (pth (at 3 3) 'anr 'anl))) (iand (Lsyl mZeroBridge ,(at 3 2)) ,(fst (at 3 3)))))
					(iand (mpbid (Lsyl foldInit ,(raw (at 3 1))) ,(pth (at 3 3) 'anr 'anl)) ,(pth (at 3 3) 'anr 'anr)))))))
		(theorem F blp_wider ((K M N T class)) #"((pNat K /\ pNat M) /\ (pNat N /\ pNat T)) /\ (~ paLT T N /\ ~ paLT (pAdd K N) M) -> ~ paLT (pAdd K T) M" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blp_more ((S R N T class) (a b set) (bound z k c m set))
			#"(pNat T /\ ~ paLT T N) /\ pr a b e. blp_expand S R N -> pr a b e. blp_expand S R T"
			`(Lsyl (bi2i (!! blp_expandAt z k c m)) (iand anll (!! iald z @ !! iald k @ exp @
				Lmpd (Lmpd ,(at 1 1) (Lsyl (!! blp_from z k c m) (Lsyl anr anl))) (!! eximd c @ !! eximd m @ exp (iand
					(Lsyl blp_wider (iand (iand (iand (Lsyl indNatCv ,(fst (at 2 1))) ,(count-nat (pth (at 2 2) 'anr 'anl)))
						(iand (Lsyl blp_nat ,(snd (up 2))) ,(pth (up 2) 'anl 'anl))) (iand ,(pth (up 2) 'anl 'anr) ,(fst (at 2 2)))))
					,(snd (at 2 2))))))))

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
		(theorem F blp_less1 ((P L R N T class) (m g j b set)) #"pNat T /\ ~ paLT T N -> blp_goes P L R m g j b N -> blp_goes P L R m g j b T"
			(list 'exp (list 'exp (with-names `((s ,(pS V V V))) (λ (lf eq)
				(let ((is (eq 's '(yb_state m g j))))
					`(sylc xElL (Lsyl xEq1 ,is) (Lsyl (!! blp_more z k c n) (iand ,(pth (up 1) 'anl 'anl)
						(sylc xElL (Lsyl xEq1 (opsSym ,is)) (Lmpd ,(pth (up 1) 'anr) ,(pth (up 1) 'anl 'anr))))))))))))
		(theorem F pub blp_less((P L R M G J N T class) (b set) (hM #"xSet M") (hG #"xSet G") (hJ #"xSet J"))
			#"pNat T /\ ~ paLT T N -> blp_goes P L R M G J b N -> blp_goes P L R M G J b T"
			(of-names (cons '(j hJ) at-sets) '(imp (and (pNat T) (not (paLT T N))) (imp (blp_goes P L R m g j b N) (blp_goes P L R m g j b T))) 'blp_less1))
		(theorem F pub blp_lessOk ((P L R I M G N T class) (b set) (bound j set) (hM #"xSet M") (hG #"xSet G"))
			#"pNat T /\ ~ paLT T N -> blp_ok P L R I M G b N -> blp_ok P L R I M G b T"
			`(exp (Lmpd anr (!! eximd j (exp (iand anrl (sylc (blp_less hM hG ,V) anll anrr)))))))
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

		# --Jumps to a word, as `cgr_codeJump`
		(def F blp_leads ((P L R W M G B N class) (dummy i set)) wff #"E. i (pr i W e. L /\ blp_ok P L R i M G B N)")
		(define F (congr-lemmas F '((blp_leads 8 #t))))
		(theorem F blp_jumpInd1 ((P L R B E S W C N class) (m g j b set) (hB #"xSet B") (hC #"xSet C") (hW #"xSet W"))
			#"(yb_layout P L /\ yb_blockAt P L S W j) /\ ((yb_types E = S /\ yb_at g C (yb_code S) W) /\ (abp_ybEnv g -> cgr_args g B E)) -> blp_goes P L R m E j b N -> blp_goes P L R m g (yb_jumpInd C B) b (ms N)"
			(let* ((h (λ steps (apply pth (cons (up 2) steps)))) (env (at 2 2)) (args `(Lmpd ,env ,(h 'anr 'anr))) (is (snd args))
					(types `(opsSym (mEqTrd (Lsyl congr_yb_types ,is) ,(h 'anr 'anl 'anl)))))
				`(exp (exp ,(mps `(blp_runDet ,(pS (num 9) 'hC 'hB) ,(pS V `(obl_argsSetC ,V hB) V))
					`(iand (iand ,(h 'anl 'anl) ,env) (iand (La1i (ax_mp tru (obl_detJumpInd hC hB))) (Lsyl (obl_stepJumpInd hC hB ,V hW) (iand ,(fst args) (iand
						(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl congr_yb_code ,types))) ,(h 'anr 'anl 'anr))
						(mpbid ,(congr 'congr_yb_blockAt same same types same same) ,(h 'anl 'anr)))))))
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same `(opsSym ,is) same))
						(Lmpd (mpbid (Lsyl abpD_envC ,is) (Lsyl (obl_envArgs hB) (iand ,env ,(fst args)))) ,(at 2 1))))))))
		(theorem F blp_jumpInd ((P L R B E S W C G N class) (m j b set) (hB #"xSet B") (hC #"xSet C") (hW #"xSet W") (hG #"xSet G"))
			#"(yb_layout P L /\ yb_blockAt P L S W j) /\ ((yb_types E = S /\ yb_at G C (yb_code S) W) /\ (abp_ybEnv G -> cgr_args G B E)) -> blp_goes P L R m E j b N -> blp_goes P L R m G (yb_jumpInd C B) b (ms N)"
			(of-names '((g hG)) '(imp (and (and (yb_layout P L) (yb_blockAt P L S W j)) (and (and (= (yb_types E) S) (yb_at g C (yb_code S) W)) (imp (abp_ybEnv g) (cgr_args g B E))))
				(imp (blp_goes P L R m E j b N) (blp_goes P L R m g (yb_jumpInd C B) b (ms N)))) '(blp_jumpInd1 hB hC hW)))
		(define set-code `(abp_setSet xSetS (xSetP hX ,(pS (pS (num 1) 'hS) 'hW))))
		(theorem F blp_codeJump1 ((P L R X A S K W E N class) (m g b set) (bound i j set)
				(hX #"xSet X") (hA #"xSet A") (hS #"xSet S") (hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at g A (yb_bv u40) W /\ yb_types E = S) -> (abp_ybEnv (yb_set g X (pr (yb_code S) W)) -> cgr_args (yb_set g X (pr (yb_code S) W)) K E) -> blp_leads P L R W m E b N -> blp_goes P L R m g (yb_let X (code_ptr_code S A) (yb_jumpInd X K)) b (ms (ms N))"
			(let* ((h (λ steps (apply pth (cons (up 5) steps)))) (block `(Lsyl (obl_blockHere ,V) (iand ,(fst (at 5 4)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(h 'anr 'anr))) ,(fst (at 5 5)))))))
				`(exp (exp (exp (Lmpd ,(at 3 2) (!! opsElim i (exp (Lmpd ,(snd (at 4 4)) (!! opsElim j (exp (Lmpd ,(at 5 3) ,(mps
					`(blp_let1 hX,(pS (num 3) (num 1) 'hS 'hA) ,(pS (num 9) 'hX 'hK) ,(pS (num 1) 'hS) hW)
					`(iand ,(h 'anl) ,(mps `(obl_doesCode hA hS hW ,V) `(iand ,(h 'anr 'anl) (Lsyl (cgr_natAt hA ,(pS (num 0) (num 64)) hW) (iand ,(at 5 3) ,(h 'anr 'anl)))) block))
					(mps `(blp_jumpInd hK hX hW ,set-code) `(iand (iand ,(h 'anl) ,block) (iand (iand ,(h 'anr 'anr) (La1i (cgr_here hX ,(pS (pS (num 1) 'hS) 'hW)))) ,(at 5 1))) (snd (at 5 5))))))))))))))))
		(theorem F pub blp_codeJump ((P L R M G X A S K W E N class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hA #"xSet A") (hS #"xSet S")
				(hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at G A (yb_bv u40) W /\ yb_types E = S) -> (abp_ybEnv (yb_set G X (pr (yb_code S) W)) -> cgr_args (yb_set G X (pr (yb_code S) W)) K E) -> blp_leads P L R W M E b N -> blp_goes P L R M G (yb_let X (code_ptr_code S A) (yb_jumpInd X K)) b (ms (ms N))"
			(of-names at-sets `(imp (and (yb_layout P L) (and (yb_at g A (yb_bv (u40)) W) (= (yb_types E) S)))
					(imp (imp (abp_ybEnv (yb_set g X (pr (yb_code S) W))) (cgr_args (yb_set g X (pr (yb_code S) W)) K E))
						(imp (blp_leads P L R W m E b N) ,(goes-to 'm 'g '(yb_let X (code_ptr_code S A) (yb_jumpInd X K)) '(ms (ms N))))))
				'(!! blp_codeJump1 i j hX hA hS hK hW)))
		# the 2 ops of `blp_codeJump` 1 by 1, for others between them
		(theorem F blp_codeLet1 ((P L R X A S J W E N Q class) (m g b set) (bound i j set) (hX #"xSet X") (hA #"xSet A") (hS #"xSet S") (hJ #"xSet J") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at g A (yb_bv u40) W /\ yb_types E = S) -> blp_leads P L R W m E b N -> blp_goes P L R m (yb_set g X (pr (yb_code S) W)) J b Q -> blp_goes P L R m g (yb_let X (code_ptr_code S A) J) b (ms Q)"
			(let* ((h (λ steps (apply pth (cons (up 5) steps)))) (block `(Lsyl (obl_blockHere ,V) (iand ,(fst (at 5 4)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(h 'anr 'anr))) ,(fst (at 5 5)))))))
				`(exp (exp (exp (Lmpd ,(at 3 1) (!! opsElim i (exp (Lmpd ,(snd (at 4 4)) (!! opsElim j (exp (Lmpd ,(at 5 3) ,(mps
					`(blp_let1 hX ,(pS (num 3) (num 1) 'hS 'hA) hJ ,(pS (num 1) 'hS) hW)
					`(iand ,(h 'anl) ,(mps `(obl_doesCode hA hS hW ,V) `(iand ,(h 'anr 'anl) (Lsyl (cgr_natAt hA ,(pS (num 0) (num 64)) hW) (iand ,(at 5 3) ,(h 'anr 'anl)))) block))
					(at 5 2))))))))))))))
		(theorem F pub blp_codeLet ((P L R M G X A S J W E N Q class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hA #"xSet A") (hS #"xSet S")
				(hJ #"xSet J") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at G A (yb_bv u40) W /\ yb_types E = S) -> blp_leads P L R W M E b N -> blp_goes P L R M (yb_set G X (pr (yb_code S) W)) J b Q -> blp_goes P L R M G (yb_let X (code_ptr_code S A) J) b (ms Q)"
			(of-names at-sets `(imp (and (yb_layout P L) (and (yb_at g A (yb_bv (u40)) W) (= (yb_types E) S)))
					(imp (blp_leads P L R W m E b N) (imp ,(goes-to 'm '(yb_set g X (pr (yb_code S) W)) 'J 'Q) ,(goes-to 'm 'g '(yb_let X (code_ptr_code S A) J) '(ms Q)))))
				'(!! blp_codeLet1 i j hX hA hS hJ hW)))
		(theorem F blp_codeTo1 ((P L R X K S W E N class) (m g b set) (bound i j set) (hX #"xSet X") (hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ ((yb_types E = S /\ yb_at g X (yb_code S) W) /\ (abp_ybEnv g -> cgr_args g K E)) -> blp_leads P L R W m E b N -> blp_goes P L R m g (yb_jumpInd X K) b (ms N)"
			(let* ((h (λ steps (apply pth (cons (up 4) steps)))) (block `(Lsyl (obl_blockHere ,V) (iand ,(fst (at 4 3)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(h 'anr 'anl 'anl))) ,(fst (at 4 4)))))))
				`(exp (exp (Lmpd ,(at 2 1) (!! opsElim i (exp (Lmpd ,(snd (at 3 3)) (!! opsElim j (exp (Lmpd ,(at 4 2) ,(mps
					'(blp_jumpInd1 hK hX hW) `(iand (iand ,(h 'anl) ,block) ,(h 'anr)) (snd (at 4 4))))))))))))))
		(theorem F pub blp_codeTo ((P L R M G X K S W E N class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ ((yb_types E = S /\ yb_at G X (yb_code S) W) /\ (abp_ybEnv G -> cgr_args G K E)) -> blp_leads P L R W M E b N -> blp_goes P L R M G (yb_jumpInd X K) b (ms N)"
			(of-names at-sets `(imp (and (yb_layout P L) (and (and (= (yb_types E) S) (yb_at g X (yb_code S) W)) (imp (abp_ybEnv g) (cgr_args g K E))))
					(imp (blp_leads P L R W m E b N) ,(goes-to 'm 'g '(yb_jumpInd X K) '(ms N))))
				'(!! blp_codeTo1 i j hX hK hW)))
		# a value of the type `code` of the block I is a word, and it leads there
		(theorem F pub blp_leadsTo ((P L R W M G I N class) (b set) (bound i set) (hI #"xSet I")) #"pr I W e. L /\ blp_ok P L R I M G b N -> blp_leads P L R W M G b N"
			(put-names '() '((i hI)) (λ (lf eq) (lf '(and (wcel (pr i W) L) (blp_ok P L R i M G b N)) 'Lid))))
))
