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
			(let* ((given (λ (i) `(Lsyl ,(at 4 i) anr))) (t-is (given 2)) (s-is (given 3)) (outcome 'anll) (eqs `(xInjD ,(num 0) ,V ,V ,V (mEqTrd (opsSym ,t-is) anlr)))
					(env-r (mps 'abp_ybEnvStep `(Lsyl ,(fst (up 4)) anr) `(mpbird (Lsyl abpD_stEnvC ,s-is) (Lsyl (abpD_stEnvI ,V) (Lsyl ,(snd (up 4)) anr)))
						`(sylc xElL (Lsyl xEq1 (opsSym ,s-is)) (sylc xElL (Lsyl xEq2 anlr) ,(given 4))))))
				`(exp (exp (exp (exp (Lmpd ,(mps inv (at 4 1) 'anr)
					(!! opsElim e (!! opsElim r (Lcom12 (imp (Lcom12 (!! eex v1 (!! eex n1 (exp (exp ,(put-names '() `((v ,V) (n ,V)) (λ (lf eq)
						(lf `(and (and (yb_op P D f g m v n (mz)) (abp_ybEnv ,after)) (and ,is (= q (yb_state n ,after j))))
							`(iand
								(iand (mpbird ,(congr 'congr_yb_op same same same same same same same (fst eqs)) ,(fst outcome))
									(Lsyl (abpD_stEnvAt ,V ,next ,V) (mpbid (Lsyl abpD_stEnvC ,(snd (snd outcome))) ,env-r)))
								(iand ,(fst (snd outcome)) (mEqTrd ,(snd eqs) ,(snd (snd outcome))))))))))))))))))))))))
		(define (inv thm body)
			`(!! opsUse k (La1i ,body) (!! opsUse t (La1i ,(pS (num 0) V)) (!! opsUse s (La1i ,(pS V V V)) (exp
				,(mps `(!! ,thm e r v n) (up 4) (at 4 1) (at 4 2) (at 4 3)
					`(sylc xElL ,(congr 'congr_pr (congr 'congr_yb_state same same `(opsSym ,(at 4 1))) `(opsSym ,(at 4 2))) anr)))))))
		(theorem F cgs_invLet1 ((P D class) (m g x f j k q s t set) (bound e r v n set))
			#"yb_layout P D /\ abp_ybEnv g -> k = yb_let x f j -> t = pr mz q -> s = yb_state m g k -> pr (yb_state m g k) t e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv (yb_set g x v)) /\ (~ v = mz /\ q = yb_state n (yb_set g x v) j))"
			(inv1 '(!! abp_ybLetE e r v1 n1) set-set '(yb_set g x v) '(not (= v (mz)))))
		(theorem F cgs_invLet ((P D class) (m g x f j q set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_let x f j)) (pr mz q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv (yb_set g x v)) /\ (~ v = mz /\ q = yb_state n (yb_set g x v) j))"
			(inv 'cgs_invLet1 let-set))
		(theorem F cgs_invDo1 ((P D class) (m g f j k q s t set) (bound e r v n set))
			#"yb_layout P D /\ abp_ybEnv g -> k = yb_do f j -> t = pr mz q -> s = yb_state m g k -> pr (yb_state m g k) t e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv g) /\ (v = mz /\ q = yb_state n g j))"
			(inv1 '(!! abp_ybDoE e r v1 n1) V 'g '(= v (mz))))
		(theorem F cgs_invDo ((P D class) (m g f j q set) (bound v n set))
			#"yb_layout P D /\ abp_ybEnv g -> pr (yb_state m g (yb_do f j)) (pr mz q) e. yb_step P D -> E. v E. n ((yb_op P D f g m v n mz /\ abp_ybEnv g) /\ (v = mz /\ q = yb_state n g j))"
			(inv 'cgs_invDo1 do-set))
		(theorem F cgs_stepLet ((P D class) (m g x f j v n set))
			#"yb_op P D f g m v n mz /\ ~ v = mz -> pr (yb_state m g (yb_let x f j)) (pr mz (yb_state n (yb_set g x v) j)) e. yb_step P D"
			(of-names `((m1 ,V) (g1 ,V) (x1 ,V) (f1 ,V) (j1 ,V) (v1 ,V) (n1 ,V) (e1 ,(num 0)))
				'(imp (and (yb_op P D f1 g1 m1 v1 n1 e1) (not (= v1 (mz))))
					(wcel (pr (yb_state m1 g1 (yb_let x1 f1 j1)) (pr e1 (yb_state n1 (yb_set g1 x1 v1) j1))) (yb_step P D)))
				'(!! abp_ybLet m1 g1 x1 f1 j1 v1 n1 e1)))
		(theorem F cgs_stepDo ((P D class) (m g f j v n set))
			#"yb_op P D f g m v n mz /\ v = mz -> pr (yb_state m g (yb_do f j)) (pr mz (yb_state n g j)) e. yb_step P D"
			(of-names `((m1 ,V) (g1 ,V) (f1 ,V) (j1 ,V) (v1 ,V) (n1 ,V) (e1 ,(num 0)))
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
			(swap1 5 (pS V V V) let-set set-set 'cgs_invLet 'cgs_stepLet `(obl_detLet ,V ,V ,V)))
		(theorem F cgs_swapDo1 ((P D Q E J class) (f z j k set))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp f) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J j k -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_do f j) (yb_do f k)"
			(swap1 6 (pS V V) do-set V 'cgs_invDo 'cgs_stepDo `(obl_detDo ,V ,V)))
		(define (swap-stmt a b)
			`(imp (and (and (yb_layout P D) (yb_layout Q E)) (and (cgs_ops P D Q E) (abp_ybFunOp f)))
				(imp (cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J j k)
					(cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J ,a ,b))))
		(theorem F pub cgs_swapLet ((P D Q E J X O K K2 class) (z set) (hX #"xSet X") (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp O) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J K K2 -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_let X O K) (yb_let X O K2)"
			(of-names '((x hX) (f hO) (j hK) (k hL)) (swap-stmt '(yb_let x f j) '(yb_let x f k)) 'cgs_swapLet1))
		(theorem F pub cgs_swapDo ((P D Q E J O K K2 class) (z set) (hO #"xSet O") (hK #"xSet K") (hL #"xSet K2"))
			#"(yb_layout P D /\ yb_layout Q E) /\ (cgs_ops P D Q E /\ abp_ybFunOp O) -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J K K2 -> cgs_swaps (yb_step P D) (yb_step Q E) (linux_amd64_exit z) J (yb_do O K) (yb_do O K2)"
			(of-names '((f hO) (j hK) (k hL)) (swap-stmt '(yb_do f j) '(yb_do f k)) 'cgs_swapDo1))))
