# Another end for the code of an op: what a run does up to there does not depend on it
(define-library (backend collector proof swap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof meets) F) backend/object/proof/meets:)
		(prefix (only (backend object proof ends) F) backend/object/proof/ends:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/swap"))
		(import-unit F backend/object/proof/meets:F)
		(import-unit F backend/object/proof/ends:F)
		(def F cgs_ops ((P D Q E class) (dummy f g m v n e set)) wff
			#"A. f A. g A. m A. v A. n A. e (yb_op P D f g m v n e -> yb_op Q E f g m v n e)")
		(def F cgs_swaps ((S T X J A B class) (dummy m g n h a b c d set)) wff
			#"A. m A. g A. n A. h A. a A. b A. c A. d (abp_ybEnv g /\ ((a = yb_state m g A /\ b = yb_state n h X) /\ (c = yb_state m g B /\ d = yb_state n h J)) -> obl_runs S a b -> obl_runs T c d)")
		(theorem F pub cgs_swapsE ((S T X J A B class) (bound m g n h a b c d set))
			#"cgs_swaps S T X J A B -> abp_ybEnv g /\ ((a = yb_state m g A /\ b = yb_state n h X) /\ (c = yb_state m g B /\ d = yb_state n h J)) -> obl_runs S a b -> obl_runs T c d"
			(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) 'Lid '(m g n h a b c d)))
		(define F (congr-lemmas F '((cgs_swaps 6 #t))))
		(define V 'xSetS)
		(define exit-set (pS (num 4) (num 3) V))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		# the parts of (G /\ (env /\ ((a /\ b) /\ (c /\ d)))) /\ run, from HERE
		(define (states here) (pth here 'anl 'anr 'anr))
		(define (env-of here) (pth here 'anl 'anr 'anl))
		(define (a-is here) (pth (states here) 'anl 'anl))
		(define (b-is here) (pth (states here) 'anl 'anr))
		(define (c-is here) (pth (states here) 'anr 'anl))
		(define (d-is here) (pth (states here) 'anr 'anr))
		# the silent step of an edge of a run, from A at HERE
		(define (edge-step a here) `(sylc xElL (Lsyl xEq1 ,a) (Lsyl anl (Lsyl (bi1i (!! obl_detAt t)) ,here))))
		# 2 equal states with bodies of the sets S and T
		(define (state-inj s t p) `(xInjD ,V ,(pS V s) ,V ,(pS V t) ,p))
		(define (body-inj s t p) `(xInjD ,V ,s ,V ,t ,(snd (state-inj s t p))))
		(define ab `(mEqTrd (opsSym ,(a-is 'anl)) (mEqTrd anr ,(b-is 'anl))))

		# --The end
		(theorem F cgs_exitStill1 ((Q wff) (P D class) (m g k d z t set) (bound e r w set))
			#"k = linux_amd64_exit z -> t = pr mz d -> pr (yb_state m g k) t e. yb_step P D -> Q"
			`(exp (exp (Lmpd (Lsyl (!! abpD_stepE e r) anr) ,(elim '(e r)
				`(Lmpd (Lsyl (!! abpD_exitE w) (iand ,(up 3) ,(snd 'anr))) ,(elim '(w)
					`(sylc absurd
						(mpbird (noteqd (Lsyl Teqeq1 ,(pth 'anr 'anr 'anl))) (La1i (xPairNe ,(num 60))))
						(opsSym (Lsyl anl (xInjD ,(num 0) ,V ,V ,V (mEqTrd (opsSym ,(at 4 1)) ,(fst (at 4 3))))))))))))))
		(theorem F cgs_exitStill ((Q wff) (P D class) (m g d z set))
			#"pr (yb_state m g (linux_amd64_exit z)) (pr mz d) e. yb_step P D -> Q"
			`(ax_mp mEqId (ax_mp mEqId ,(of-names `((k ,exit-set) (t ,(pS (num 0) V)))
				'(imp (= k (linux_amd64_exit z)) (imp (= t (pr (mz) d)) (imp (wcel (pr (yb_state m g k) t) (yb_step P D)) Q)))
				'(!! cgs_exitStill1 e r w)))))
		(theorem F pub cgs_swapEnd ((P D T J class) (z set))
			#"cgs_swaps (yb_step P D) T (linux_amd64_exit z) J (linux_amd64_exit z) J"
			`(ax_mp tru ,(all '(m g n h a b c d) `(exp (exp (Lmpd (Lsyl (!! obl_runsHead q) anr) (eord
				(exp (Lsyl obl_runs0 (mEqTrd ,(d-is 'anl) (mEqTrd
					(opsSym ,(congr 'congr_yb_state (fst (state-inj exit-set exit-set ab)) (fst (body-inj exit-set exit-set ab)) same))
					(opsSym ,(c-is 'anl))))))
				,(elim '(q) `(Lsyl cgs_exitStill ,(edge-step (a-is 'anl) (fst 'anr)))))))))))

		# --A let and a do of an op of 1 outcome: the environment after it, what the body asks of the value v, and their proofs
		(theorem F cgs_opsAt ((P D Q E V2 N2 E2 class) (f g m set) (hV #"xSet V2") (hN #"xSet N2") (hE #"xSet E2"))
			#"cgs_ops P D Q E -> yb_op P D f g m V2 N2 E2 -> yb_op Q E f g m V2 N2 E2"
			(of-names `((f1 ,V) (g1 ,V) (m1 ,V) (v1 hV) (n1 hN) (e1 hE))
				'(imp (cgs_ops P D Q E) (imp (yb_op P D f1 g1 m1 v1 n1 e1) (yb_op Q E f1 g1 m1 v1 n1 e1)))
				(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) 'Lid '(f1 g1 m1 v1 n1 e1))))
		(define set-set `(abp_setSet ,V ,(pS V V)))
		(define let-set (pS (num 5) V V V))
		(define do-set (pS (num 6) V V))
		# from a step of the body, with its op by INV; NEXT is the set of the environment AFTER it
		(define (inv1 inv next after is)
			# in (OUTCOME /\ t = pr e r) /\ G, G what is given
			(let* ((given (λ (i) `(Lsyl ,(at 4 i) anr))) (t-is (given 2)) (s-is (given 3)) (outcome 'anll) (eqs `(xInjD ,V ,V ,V ,V (mEqTrd (opsSym ,t-is) anlr)))
					(env-r (mps 'abp_ybEnvStep `(Lsyl ,(fst (up 4)) anr) `(mpbird (Lsyl abpD_stEnvC ,s-is) (Lsyl (abpD_stEnvI ,V) (Lsyl ,(snd (up 4)) anr)))
						`(sylc xElL (Lsyl xEq1 (opsSym ,s-is)) (sylc xElL (Lsyl xEq2 anlr) ,(given 4))))))
				`(exp (exp (exp (exp (Lmpd ,(mps inv (at 4 1) 'anr)
					(!! opsElim e (!! opsElim r (Lcom12 (imp (Lcom12 (!! eex v1 (!! eex n1 (exp (exp ,(put-names '() `((v ,V) (n ,V)) (λ (lf eq)
						(lf `(and (and (yb_op P D f g m v n i) (abp_ybEnv ,after)) (and ,is (= q (yb_state n ,after j))))
							`(iand
								(iand (mpbird ,(congr 'congr_yb_op same same same same same same same (fst eqs)) ,(fst outcome))
									(Lsyl (abpD_stEnvAt ,V ,next ,V) (mpbid (Lsyl abpD_stEnvC ,(snd (snd outcome))) ,env-r)))
								(iand ,(fst (snd outcome)) (mEqTrd ,(snd eqs) ,(snd (snd outcome))))))))))))))))))))))))
		(define (inv thm body)
			`(!! opsUse k (La1i ,body) (!! opsUse t (La1i ,(pS V V)) (!! opsUse s (La1i ,(pS V V V)) (exp
				,(mps `(!! ,thm e r v n) (up 4) (at 4 1) (at 4 2) (at 4 3)
					`(sylc xElL ,(congr 'congr_pr (congr 'congr_yb_state same same `(opsSym ,(at 4 1))) `(opsSym ,(at 4 2))) anr)))))))
		(theorem F cgs_invLet1 ((P D class) (m g x f j k q s t i set) (bound e r v n set))
			#"yb_layout P D /\ abp_ybEnv g -> k = yb_let x f j -> t = pr i q -> s = yb_state m g k -> pr (yb_state m g k) t e. yb_step P D -> E. v E. n ((yb_op P D f g m v n i /\ abp_ybEnv (yb_set g x v)) /\ (~ v = mz /\ q = yb_state n (yb_set g x v) j))"
			(inv1 '(!! abp_ybLetE e r v1 n1) set-set '(yb_set g x v) '(not (= v (mz)))))
		(theorem F cgs_invLet ((P D class) (m g x f j q i set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_let x f j)) (pr i q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n i /\ abp_ybEnv (yb_set g x v)) /\ (~ v = mz /\ q = yb_state n (yb_set g x v) j))"
			(inv 'cgs_invLet1 let-set))
		(theorem F cgs_invDo1 ((P D class) (m g f j k q s t i set) (bound e r v n set))
			#"yb_layout P D /\ abp_ybEnv g -> k = yb_do f j -> t = pr i q -> s = yb_state m g k -> pr (yb_state m g k) t e. yb_step P D -> E. v E. n ((yb_op P D f g m v n i /\ abp_ybEnv g) /\ (v = mz /\ q = yb_state n g j))"
			(inv1 '(!! abp_ybDoE e r v1 n1) V 'g '(= v (mz))))
		(theorem F cgs_invDo ((P D class) (m g f j q i set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_do f j)) (pr i q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n i /\ abp_ybEnv g) /\ (v = mz /\ q = yb_state n g j))"
			(inv 'cgs_invDo1 do-set))
		# the same without an event
		(define (silent body after is)
			`(imp (and (yb_layout P D) (abp_ybEnv g)) (imp (wcel (pr (yb_state m g ,body) (pr i q)) (yb_step P D))
				(ex v (ex n (and (and (yb_op P D f g m v n i) (abp_ybEnv ,after)) (and ,is (= q (yb_state n ,after j)))))))))
		(theorem F cgs_invLet0 ((P D class) (m g x f j q set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_let x f j)) (pr mz q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv (yb_set g x v)) /\ (~ v = mz /\ q = yb_state n (yb_set g x v) j))"
			(of-names `((i ,(num 0))) (silent '(yb_let x f j) '(yb_set g x v) '(not (= v (mz)))) '(!! cgs_invLet v n)))
		(theorem F cgs_invDo0 ((P D class) (m g f j q set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_do f j)) (pr mz q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv g) /\ (v = mz /\ q = yb_state n g j))"
			(of-names `((i ,(num 0))) (silent '(yb_do f j) 'g '(= v (mz))) '(!! cgs_invDo v n)))
		(theorem F cgs_stepLet ((P D E class) (m g x f j v n set) (hE #"xSet E"))
			#"yb_op P D f g m v n E /\ ~ v = mz -> pr (yb_state m g (yb_let x f j)) (pr E (yb_state n (yb_set g x v) j)) e. yb_step P D"
			(of-names `((m1 ,V) (g1 ,V) (x1 ,V) (f1 ,V) (j1 ,V) (v1 ,V) (n1 ,V) (e1 hE))
				'(imp (and (yb_op P D f1 g1 m1 v1 n1 e1) (not (= v1 (mz))))
					(wcel (pr (yb_state m1 g1 (yb_let x1 f1 j1)) (pr e1 (yb_state n1 (yb_set g1 x1 v1) j1))) (yb_step P D)))
				'(!! abp_ybLet m1 g1 x1 f1 j1 v1 n1 e1)))
		(theorem F cgs_stepDo ((P D E class) (m g f j v n set) (hE #"xSet E"))
			#"yb_op P D f g m v n E /\ v = mz -> pr (yb_state m g (yb_do f j)) (pr E (yb_state n g j)) e. yb_step P D"
			(of-names `((m1 ,V) (g1 ,V) (f1 ,V) (j1 ,V) (v1 ,V) (n1 ,V) (e1 hE))
				'(imp (and (yb_op P D f1 g1 m1 v1 n1 e1) (= v1 (mz))) (wcel (pr (yb_state m1 g1 (yb_do f1 j1)) (pr e1 (yb_state n1 g1 j1))) (yb_step P D)))
				'(!! abp_ybDo m1 g1 f1 j1 v1 n1 e1)))
		# in ((layouts /\ (ops /\ op)) /\ rest) /\ states /\ run
		(define (swap1 tag parts body next inv step det)
			(let* ((hyp (λ (d) (fst (up d)))) (lay2 (λ (d) (pth (hyp d) 'anl 'anr))) (ops (λ (d) (pth (hyp d) 'anr 'anl))) (op (λ (d) (pth (hyp d) 'anr 'anr)))
					(here (λ (d) (up (- d 2)))) (env (λ (d) (env-of (here d)))) (found (λ (d) (at d 4)))
					(op2 (λ (d) (mps `(cgs_opsAt ,V ,V ,(num 0)) (ops d) (pth (found d) 'anl 'anl))))
					(step2 (λ (d) `(Lsyl ,step (iand ,(op2 d) ,(pth (found d) 'anr 'anl)))))
					(g2-is (λ (d) (at d 5))) (c2-is (λ (d) `(mEqTrd ,(at d 6) ,(congr 'congr_yb_state same (g2-is d) same)))))
				`(exp ,(all '(m g o h a b c d) `(exp (exp (Lmpd (Lsyl (!! obl_runsHead q) anr) (eord
					(exp (sylc absurd (La1i ,(ne tag 4)) (Lsyl anl (xInjD ,(num tag) ,parts ,(num 4) ,(pS (num 3) V) ,(snd (body-inj body exit-set ab))))))
					,(elim '(q) `(Lmpd ,(mps `(!! ,inv v n) `(iand ,(pth (hyp 3) 'anl 'anl) ,(env 3)) (edge-step (a-is (here 3)) (fst 'anr))) ,(elim '(v n)
						`(!! opsUse g2 (La1i ,next) (!! opsUse c2 (La1i ,(pS V V V)) ,(mps '(!! obl_runsStep t)
							`(iand
								(sylc xElL ,(congr 'congr_pr `(opsSym ,(c-is (here 6))) `(Lsyl xEq2 (opsSym ,(c2-is 6)))) ,(step2 6))
								(!! iald t (exp (mEqTrd
									,(mps `(obl_stepFun ,body ,V ,(pS (num 0) V next V)) (lay2 7) (fst (env 7)) `(Lsyl ,det (iand (iand ,(lay2 7) ,(env 7)) ,(op 7)))
										`(sylc xElL (Lsyl xEq1 ,(c-is (here 7))) anr) (step2 7))
									(Lsyl xEq2 (opsSym ,(c2-is 7)))))))
							(mps '(!! cgs_swapsE n g2 o h q b c2 d) (snd (up 6))
								`(iand (mpbird (Lsyl abpD_envC ,(g2-is 6)) ,(pth (found 6) 'anl 'anr)) (iand
									(iand (mEqTrd ,(pth (found 6) 'anr 'anr) ,(congr 'congr_yb_state same `(opsSym ,(g2-is 6)) same)) ,(b-is (here 6)))
									(iand ,(at 6 6) ,(d-is (here 6)))))
								(snd (at 6 3)))))))))))))))))
		(theorem F cgs_swapLet1 ((P D Q E J class) (x f z j k set))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp f) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J j k -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_let x f j) (yb_let x f k)"
			(swap1 5 (pS V V V) let-set set-set 'cgs_invLet0 `(cgs_stepLet ,(num 0)) `(obl_detLet ,V ,V ,V)))
		(theorem F cgs_swapDo1 ((P D Q E J class) (f z j k set))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp f) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J j k -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_do f j) (yb_do f k)"
			(swap1 6 (pS V V) do-set V 'cgs_invDo0 `(cgs_stepDo ,(num 0)) `(obl_detDo ,V ,V)))
		(define (swap-stmt a b)
			`(imp (and (and (yb_layout P D) (yb_layout Q E)) (and (cgs_ops P D Q E) (abp_ybFunOp f)))
				(imp (cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J j k)
					(cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J ,a ,b))))
		(theorem F pub cgs_swapLet ((P D Q E J X O K K2 class) (z set) (hX #"xSet X") (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp O) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J K K2 -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_let X O K) (yb_let X O K2)"
			(of-names '((x hX) (f hO) (j hK) (k hL)) (swap-stmt '(yb_let x f j) '(yb_let x f k)) 'cgs_swapLet1))
		(theorem F pub cgs_swapDo ((P D Q E J O K K2 class) (z set) (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp O) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J K K2 -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_do O K) (yb_do O K2)"
			(of-names '((f hO) (j hK) (k hL)) (swap-stmt '(yb_do f j) '(yb_do f k)) 'cgs_swapDo1))

		# --The first op, which may have an event and several outcomes. An op of 1 outcome has it in both programs
		(def F cgs_same ((P D Q E F0 class) (dummy g m v n e set)) wff
			#"A. g A. m A. v A. n A. e (yb_op Q E F0 g m v n e -> yb_op P D F0 g m v n e)")
		(def F cgs_first ((P D Q E F0 class)) wff #"cgs_ops P D Q E /\ (abp_ybFunOp F0 \/ cgs_same P D Q E F0)")
		(define F (congr-lemmas F '((cgs_same 5 #t) (cgs_first 5 #t))))
		(theorem F cgs_sameAt ((P D Q E F0 class) (g m v n e set)) #"cgs_same P D Q E F0 -> yb_op Q E F0 g m v n e -> yb_op P D F0 g m v n e"
			(of-names `((g1 ,V) (m1 ,V) (v1 ,V) (n1 ,V) (e1 ,V))
				'(imp (cgs_same P D Q E F0) (imp (yb_op Q E F0 g1 m1 v1 n1 e1) (yb_op P D F0 g1 m1 v1 n1 e1)))
				(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) 'Lid '(g1 m1 v1 n1 e1))))
		(theorem F cgs_funAt ((P D F0 G M class) (v n e u k i set))
			#"abp_ybOpFun P D F0 G M -> yb_op P D F0 G M v n e -> yb_op P D F0 G M u k i -> (v = u /\ n = k) /\ e = i"
			(of-names `((v1 ,V) (n1 ,V) (e1 ,V) (u1 ,V) (k1 ,V) (i1 ,V))
				'(imp (abp_ybOpFun P D F0 G M) (imp (yb_op P D F0 G M v1 n1 e1) (imp (yb_op P D F0 G M u1 k1 i1)
					(and (and (= v1 u1) (= n1 k1)) (= e1 i1)))))
				(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) 'Lid '(v1 n1 e1 u1 k1 i1))))
		(theorem F cgs_opBack ((P D Q E class) (f g m v n e u k i set))
			#"(yb_layout Q E /\ abp_ybEnv g) /\ cgs_first P D Q E f -> yb_op P D f g m v n e -> yb_op Q E f g m u k i -> yb_op P D f g m u k i"
			`(exp (exp ,(let* ((given (up 2)) (first (pth (up 2) 'anr)) (now (mps `(cgs_opsAt ,V ,V ,V) (fst first) (at 2 1))))
				`(Lmpd ,(snd first) (eord
					(exp ,(let ((eqs (mps 'cgs_funAt `(Lsyl ,(mps 'abp_ybOpFunI (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr) 'anr) (iand (Lsyl ,given anl) anr))
							`(Lsyl ,now anl) `(Lsyl ,(at 2 2) anl))))
						`(mpbid ,(congr 'congr_yb_op same same same same same (pth eqs 'anl 'anl) (pth eqs 'anl 'anr) (snd eqs)) (Lsyl ,(at 2 1) anl))))
					(exp ,(mps 'cgs_sameAt 'anr `(Lsyl ,(at 2 2) anl)))))))))
		# from an outcome of the body A with the end X to those of B with the end J
		(def F cgs_follows ((S T X J class) (a b set) (dummy e c d n h x y set)) wff
			#"~ run_ub T b /\ A. e A. d (pr b (pr e d) e. T -> E. c (pr a (pr e c) e. S /\ A. n A. h A. x A. y (x = yb_state n h X /\ y = yb_state n h J -> obl_runs S c x -> obl_runs T d y)))")
		(theorem F cgs_hasStep ((S class) (s set) (bound p set)) #"~ run_ub S s /\ ~ s = mz -> E. p pr s p e. S"
			`(casesd (La1i Lid) (exp (sylc absurd ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr) anr)))))
		(theorem F cgs_stateNe ((s m g set) (K class)) #"s = yb_state m g K -> ~ s = mz"
			`(mpbird (noteqd Teqeq1) (La1i (xPairNe ,V))))
		# in (layout /\ (env /\ state)) /\ no UB
		(define (outcome body inv is)
			(let ((state (λ (d) (pth (up d) 'anr 'anr))))
				`(exp (Lmpd (Lsyl (!! cgs_hasStep p) (iand anr (Lsyl cgs_stateNe ,(state 1)))) ,(elim '(p)
					`(!! opsUse k (La1i ,body) (Lmpd
						,(mps inv 'anr `(sylc xElL (Lsyl xEq1 (mEqTrd ,(state 3) ,(congr 'congr_yb_state same same '(opsSym anr)))) ,(at 3 2)))
						,(elim '(e r) `(Lsyl (!! eex v1 (!! eex n1 ,(put-names '() `((v ,V) (n ,V) (i ,V)) (λ (lf eq)
							(lf `(and (yb_op P D f g m v n i) ,is) '(iand anl anrl)))))) ,(snd 'anr))))))))))
		(theorem F cgs_letOp ((P D class) (m g x f j a set) (bound v n i set))
			#"yb_layout P D /\ (abp_ybEnv g /\ a = yb_state m g (yb_let x f j)) -> ~ run_ub (yb_step P D) a -> E. v E. n E. i (yb_op P D f g m v n i /\ ~ v = mz)"
			(outcome let-set '(!! abp_ybLetE e r v1 n1) '(not (= v (mz)))))
		(theorem F cgs_doOp ((P D class) (m g f j a set) (bound v n i set))
			#"yb_layout P D /\ (abp_ybEnv g /\ a = yb_state m g (yb_do f j)) -> ~ run_ub (yb_step P D) a -> E. v E. n E. i (yb_op P D f g m v n i /\ v = mz)"
			(outcome do-set '(!! abp_ybDoE e r v1 n1) '(= v (mz))))
		# in ((layouts /\ (first /\ swaps)) /\ (env /\ states)) /\ an outcome of the op in P
		(define (follows next inv step)
			(let* ((lays (λ (d) (pth (up d) 'anl 'anl))) (first (λ (d) (pth (up d) 'anl 'anr 'anl))) (swaps (λ (d) (pth (up d) 'anl 'anr 'anr)))
					(env (λ (d) (pth (up d) 'anr 'anl))) (a-is (λ (d) (pth (up d) 'anr 'anr 'anl))) (b-is (λ (d) (pth (up d) 'anr 'anr 'anr))))
				`(exp (iand
					(Lsyl (!! obl_canStep p) (!! xPut p ,(pS V (pS V next V))
						(sylc xElL ,(congr 'congr_pr `(opsSym ,(b-is 2)) '(opsSym anr))
							(Lsyl (,step ,V) (iand ,(mps `(cgs_opsAt ,V ,V ,V) (fst (first 2)) (fst (at 2 1))) ,(snd (at 2 1)))))))
					(!! iald e (!! iald d (exp (Lmpd
						,(mps `(!! ,inv u o) `(iand ,(snd (lays 2)) ,(env 2)) `(sylc xElL (Lsyl xEq1 ,(b-is 2)) anr))
						,(elim '(u o) `(!! xPut c ,(pS V next V) (iand
							(sylc xElL ,(congr 'congr_pr `(opsSym ,(a-is 4)) '(Lsyl xEq2 (opsSym anr)))
								(Lsyl (,step ,V) (iand
									,(mps 'cgs_opBack `(iand (iand ,(snd (lays 4)) ,(env 4)) ,(first 4)) (fst (at 4 1)) (pth (at 4 3) 'anl 'anl))
									,(pth (at 4 3) 'anr 'anl))))
							,(all '(n1 h1 x1 y1) `(exp (exp (!! opsUse g2 (La1i ,next)
								,(mps '(!! cgs_swapsE o g2 n1 h1 c x1 d y1) (swaps 7)
									`(iand (mpbird (Lsyl abpD_envC ,(at 7 7)) ,(pth (at 7 3) 'anl 'anr))
										(iand (iand (mEqTrd ,(at 7 4) ,(congr 'congr_yb_state same `(opsSym ,(at 7 7)) same)) ,(fst (at 7 5)))
											(iand (mEqTrd ,(pth (at 7 3) 'anr 'anr) ,(congr 'congr_yb_state same `(opsSym ,(at 7 7)) same)) ,(snd (at 7 5)))))
									(at 7 6)))))))))))))))))
		(theorem F cgs_followsLet ((P D Q E X J class) (x f j k m g a b v n i set))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E f /\ cgs_swaps (yb_step P D) (yb_step Q E) X J j k)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_let x f j) /\ b = yb_state m g (yb_let x f k))) -> yb_op P D f g m v n i /\ ~ v = mz -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(follows set-set 'cgs_invLet 'cgs_stepLet))
		(theorem F cgs_followsDo ((P D Q E X J class) (f j k m g a b v n i set))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E f /\ cgs_swaps (yb_step P D) (yb_step Q E) X J j k)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_do f j) /\ b = yb_state m g (yb_do f k))) -> yb_op P D f g m v n i /\ v = mz -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(follows V 'cgs_invDo 'cgs_stepDo))
		(define (first1 op then)
			`(exp (Lmpd ,(mps `(!! ,op v n i) `(iand ,(pth (up 1) 'anl 'anl 'anl) (iand ,(pth (up 1) 'anr 'anl) ,(pth (up 1) 'anr 'anr 'anl))) 'anr)
				,(elim '(v n i) (mps then (up 2) 'anr)))))
		(theorem F cgs_firstLet1 ((P D Q E X J class) (x f j k m g a b set))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E f /\ cgs_swaps (yb_step P D) (yb_step Q E) X J j k)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_let x f j) /\ b = yb_state m g (yb_let x f k))) -> ~ run_ub (yb_step P D) a -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(first1 'cgs_letOp 'cgs_followsLet))
		(theorem F cgs_firstDo1 ((P D Q E X J class) (f j k m g a b set))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E f /\ cgs_swaps (yb_step P D) (yb_step Q E) X J j k)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_do f j) /\ b = yb_state m g (yb_do f k))) -> ~ run_ub (yb_step P D) a -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(first1 'cgs_doOp 'cgs_followsDo))
		(define (first-stmt a b)
			`(imp (and (and (and (yb_layout P D) (yb_layout Q E)) (and (cgs_first P D Q E f) (cgs_swaps (yb_step P D) (yb_step Q E) X J j k)))
					(and (abp_ybEnv g) (and (= a (yb_state m g ,a)) (= b (yb_state m g ,b)))))
				(imp (not (run_ub (yb_step P D) a)) (cgs_follows (yb_step P D) (yb_step Q E) X J a b))))
		(theorem F pub cgs_firstLet ((P D Q E X J Y O K K2 class) (m g a b set) (hY #"xSet Y") (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E O /\ cgs_swaps (yb_step P D) (yb_step Q E) X J K K2)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_let Y O K) /\ b = yb_state m g (yb_let Y O K2))) -> ~ run_ub (yb_step P D) a -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(of-names '((x hY) (f hO) (j hK) (k hL)) (first-stmt '(yb_let x f j) '(yb_let x f k)) 'cgs_firstLet1))
		(theorem F pub cgs_firstDo ((P D Q E X J O K K2 class) (m g a b set) (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"((yb_layout P D /\ yb_layout Q E) /\ (cgs_first P D Q E O /\ cgs_swaps (yb_step P D) (yb_step Q E) X J K K2)) /\ (abp_ybEnv g /\ (a = yb_state m g (yb_do O K) /\ b = yb_state m g (yb_do O K2))) -> ~ run_ub (yb_step P D) a -> cgs_follows (yb_step P D) (yb_step Q E) X J a b"
			(of-names '((f hO) (j hK) (k hL)) (first-stmt '(yb_do f j) '(yb_do f k)) 'cgs_firstDo1))))
