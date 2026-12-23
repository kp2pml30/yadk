(define-library (model yair link run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(prefix (only (model yair link rel) F) model/yair/link/rel:)
		(prefix (only (model yair link level) F) model/yair/link/level:))
	(export F nil-set set-eq)
	(begin
		(define F (unit "model/yair/link/run"))
		(import-unit F model/yair/link/rel:F)
		(import-unit F model/yair/link/level:F)
		# a machine S from I may be in the state A after the history U, by its states and by its states with histories
		(def F local ylVis ((I S class) (t set) (dummy s set)) wff #"E. s (s ec. I /\ io_chain s (yl_next S) t)")
		(def F local ylRun ((I S class) (y set) (dummy a x set)) wff #"E. a E. x ((a ec. I /\ x = pr a mz) /\ io_chain x (run_step S) y)")
		(def F local ylUR ((I S A U class) (dummy t y set)) wff #"E. t E. y ((t = A /\ y = pr A U) /\ (ylVis I S t /\ ylRun I S y))")
		(define F (congr-lemmas F '((ylUR 4 #t))))
		(define nil-set '(xSetN pZeroNat))

		# Runs of 1 machine
		(theorem F ylRunE ((S class) (s l x y set) (bound e t k set))
			#"(~ run_ub S s /\ x = pr s l) /\ iterEdge x y (run_step S) -> E. e E. t E. k (y = pr t k /\ (pr s (pr e t) e. S /\ (e = mz /\ k = l \/ ~ e = mz /\ k = pr e l)))"
			(let* ((e (inj V V V V (tr2 (snd (fst (up 3))) `(mEqTrd (opsSym ,(fst (at 3 1))) ,(fst (at 3 2)))))))
				(named (el `(Lsyl (!! xRelE x1 y1 ,V ,V) (Lsyl (bi1i xEdge) anr)) (el-ex '(x1 y1) (el-and (el-ex '(s1 l1 e1 t1 k1) (el-and (el-or
					(leaf (put-as 'e V (put-as 't V (put-as 'k V
						(let* ((es (inj V V V V (list 'Lsyl (tr2 (snd (fst (up 3))) `(mEqTrd (opsSym ,(fst (at 3 1))) ,(fst (at 3 2)))) (up 3)))) (l `(Lsyl Teqeq2 ,(snd es))))
							`(iand (mEqTrd (opsSym ,(snd (at 6 1))) (mEqTrd ,(snd (at 6 2)) (opsSym ,(cong2 (at 6 5) (at 6 6)))))
								(iand (sylc xElL (opsSym ,(cong2 (fst es) (cong2 (at 6 4) (at 6 5)))) ,(fst (at 6 3)))
									(mpbird (oreqd (aneqd (Lsyl Teqeq1 ,(at 6 4)) (Teqeqd ,(at 6 6) ,(snd es)))
											(aneqd (noteqd (Lsyl Teqeq1 ,(at 6 4))) (Teqeqd ,(at 6 6) ,(cong2 (at 6 4) (snd es)))))
										,(snd (at 6 3))))))))))
					(leaf `(sylc absurd ,(fst (fst (up 3))) (mpbird (Lsyl ylUbC ,(fst e)) ,(fst 'anr)))))))))))))
		(theorem F ylRunI ((S class) (s l e t k x y set))
			#"(pr s (pr e t) e. S /\ (e = mz /\ k = l \/ ~ e = mz /\ k = pr e l)) /\ (x = pr s l /\ y = pr t k) -> iterEdge x y (run_step S)"
			`(Lsyl (bi2i xEdge) (sylc xElL (opsSym ,(cong2 (fst 'anr) (snd 'anr))) (Lsyl (xRunI ,V ,V ,V ,V ,V) anl))))
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(theorem F ylVisI ((I S class) (s t set)) #"s ec. I /\ t = s -> ylVis I S t"
			(named (put-as 's1 V `(iand (mpbird (Lsyl xClel ,(set-eq 'anr)) ,(fst 'anl)) (Lsyl ioR0 ,(to (snd 'anl) 'anr))))))
		(theorem F ylVisS ((I S class) (t c set)) #"ylVis I S t /\ iterEdge t c (yl_next S) -> ylVis I S c"
			(named (el 'anl (el-ex '(s1) (leaf (ex '(s1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1)))))))))))
		(theorem F ylSafeE ((I S class) (a s set)) #"yl_safe I S -> a ec. I -> io_chain a (yl_next S) s -> ~ run_ub S s"
			`(Lsyl (!! get s0 (bi1d (imeq2d (imeqd ioRC (noteqd (Lsyl ylUbC (bi2i mSetEq)))))))
				(Lsyl (!! get a0 (bi1d (!! aleqd s0 (imeqd xClel (imeq1d ylChainL))))) (bi1i (!! ylSafeAt a0 s0)))))
		(theorem F ylVisOk ((I S class) (t set)) #"yl_safe I S /\ ylVis I S t -> ~ run_ub S t"
			(named (el 'anr (el-ex '(s1) (leaf `(Lmpd ,(snd 'anr) (sylc ylSafeE ,(fst (up 1)) ,(fst 'anr))))))))
		(theorem F ylRun0 ((I S class) (s y set)) #"s ec. I /\ y = pr s mz -> ylRun I S y"
			(named (put-as 'a1 V (put-as 'x1 (pS V nil-set)
				`(iand (iand (mpbird (Lsyl xClel ,(set-eq (at 2 1))) ,(fst (up 2))) (mEqTrd anr (Lsyl xEq1 (opsSym ,(at 2 1))))) (Lsyl ioR0 ,(to (snd (up 2)) 'anr)))))))
		(theorem F ylRunS ((I S class) (y z set)) #"ylRun I S y /\ iterEdge y z (run_step S) -> ylRun I S z"
			(named (el 'anl (el-ex '(a1 x1) (leaf (ex '(a1 x1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1)))))))))))
		(theorem F ylRunTr ((I S class) (y a u set)) #"ylRun I S y /\ y = pr a u -> u ec. traces I S"
			(named (el 'anl (el-ex '(a1 x1) (el-and (el-ex '(n1) (leaf
				`(Lsyl (bi2i (!! xTracesAt a1 t1 x1 y1 n1))
					,(ex '(a1) (put-as 't1 V (ex '(x1) (put-as 'y1 V (ex '(n1)
										`(iand (iand ,(fst (at 4 1)) (iand ,(snd (at 4 1)) (mEqTrd anr (mEqTrd ,(snd (up 4)) (Lsyl xEq1 (opsSym ,(at 4 3)))))))
											(mpbird (Lsyl foldR ,(set-eq 'anr)) ,(at 4 2))))))))))))))))
		(theorem F ylURI ((I S class) (s set)) #"s ec. I -> ylUR I S s mz"
			(named (put-as 't1 V (put-as 'y1 (pS V nil-set)
				`(iand (iand ,(at 2 1) anr) (iand (Lsyl ylVisI (iand ,(up 2) ,(at 2 1))) (Lsyl ylRun0 (iand ,(up 2) anr))))))))
		(theorem F ylURS ((I S class) (a u e c v set))
			#"(ylUR I S a u /\ pr a (pr e c) e. S) /\ (e = mz /\ v = u \/ ~ e = mz /\ v = pr e u) -> ylUR I S c v"
			(named (el (fst 'anl) (el-ex '(t1 y1) (leaf (put-as 't2 V (put-as 'y2 (vars 2)
				(let ((step (snd (fst (up 3)))) (eqs (fst (at 3 1))) (runs (snd (at 3 1))))
					`(iand (iand ,(at 3 2) anr)
						(iand
							(Lsyl ylVisS (iand ,(fst runs) (Lsyl (bi2i (!! ylNextAt e1))
										,(put-as 'e1 V `(sylc xElL (opsSym ,(cong2 (fst (fst (at 4 1))) (cong2 'anr (at 4 2)))) ,(snd (fst (up 4))))))))
							(Lsyl ylRunS (iand ,(snd runs) (Lsyl ylRunI (iand (iand ,step ,(snd (up 3))) (iand ,(snd eqs) anr)))))))))))))))
		(theorem F ylURok ((I S class) (a u set)) #"yl_safe I S /\ ylUR I S a u -> ~ run_ub S a"
			(named (el 'anr (el-ex '(t1 y1) (leaf
				`(mpbid (noteqd (Lsyl ylUbC ,(fst (fst 'anr)))) (Lsyl ylVisOk (iand ,(fst (up 1)) ,(fst (snd 'anr))))))))))
		(theorem F ylURtr ((I S class) (a u set)) #"ylUR I S a u -> u ec. traces I S"
			(named (el 'Lid (el-ex '(t1 y1) (leaf `(Lsyl ylRunTr (iand ,(snd (snd 'anr)) ,(snd (fst 'anr)))))))))

		# Block 0
		(theorem F ylInNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F ylTypesNone () #"yb_types mz = mz"
			(named '(ax_mp tru (Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ ibid
				(exp @ Lsyl (!! eex a @ !! eex b @ Lsyl (!! eex c ylInNone) anr) (Lsyl (bi1i relationBit) anr))
				(exp @ sylc absurd (La1i mNoBits) anr)))))
		(theorem F ylFunNone () #"yl_fun mz" (named '(!! ax_gen i (!! ax_gen x (!! ax_gen y ylInNone)))))
		(theorem F ylStoreSet () #"xSet (yb_set mz mz (yo_object yo_refKind mz mz mz mz))"
			`(yl_setSet ,nil-set ,(pS nil-set (num 1) nil-set nil-set nil-set nil-set)))
		(theorem F ylStartAt ((P class) (s set) (bound k set)) #"s ec. yo_start P <-> E. k (pr mz (pr mz k) e. P /\ s = yo_state (yb_set mz mz (yo_object yo_refKind mz mz mz mz)) mz mz k)"
			(named '(!! mBeta x (!! exeqd k (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))))
