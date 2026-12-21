# A backward simulation over the traces of `model/trace.mm0`. The invariant on a configuration of T, a state and a history,
# is that S reaches 1 with the same history, at a state related by R or undefined
(define-library (backend amd64-bootstrap proof sim refines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/refines"))
		(import-unit F model/yair/bottom/example:F)

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# BODY in the context with P added; `uses` adds P once the names of its E. are taken
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (uses names p body) (list 'Lmpd p (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body))))))
		# For P of E. NAMES (A /\ E. NAMES2 B): A, then B, so that no E. is in the context where its names are taken
		(define (uses2 names p names2 body)
			(list 'Lmpd p (list 'Lcom12 (el-ex names (list 'xAnd (el-ex names2 (list 'Lcom12 (list 'exp body))))))))
		(define (split p l r) (list 'Lmpd p (list 'eord (list 'exp l) (list 'exp r))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))
		# `d` for `b` in the goal E. d P, from a proof of P in the context with `d = b` added
		(define (put-as d b body)
			(list '! 'put d b '_ '_ (list 'Lcom12 (list 'exp (note '(Lsyl (bi2i mSetEq) anr) body)))))

		# S reaches the state B with the history H
		(def F local abpS_reach ((I S B H class) (dummy s x y n set)) wff
			#"E. s E. x E. y E. n ((s ec. I /\ (x = pr s mz /\ y = pr B H)) /\ foldVal x (run_step S) n y)")
		(def F local abpS_inv ((I S R class) (dummy v a h b set)) class
			#"{v | E. a E. h (v = pr a h /\ E. b (abpS_reach I S b h /\ (pr a b e. R \/ run_ub S b)))}")
		(theorem F abpS_invAt ((I S R class) (v set) (bound a h b set))
			#"v ec. abpS_inv I S R <-> E. a E. h (v = pr a h /\ E. b (abpS_reach I S b h /\ (pr a b e. R \/ run_ub S b)))"
			'(!! mBeta x @ !! exeqd a @ !! exeqd h @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F abpS_ubCong ((S class) (d b set)) #"d = b -> (run_ub S d <-> run_ub S b)"
			'(aneqd (noteqd Teqeq1) (noteqd @ !! exeqd p @ ibid (Lsyl xElL xEq1) (Lsyl xElL @ Lsyl xEq1 @ opsSym Lid))))
		# The step of S where it is undefined
		(theorem F abpS_runU ((S class) (b d h k e set))
			#"(run_ub S b /\ d = b) /\ k = pr e h -> pr (pr b h) (pr d k) e. run_step S"
			(let ((h (λ (i) (at 7 i))) (S2 '(xSetP xSetS xSetS)))
				(wits `((x ,S2) (y ,S2) (s xSetS) (i xSetS) (e1 xSetS) (s2 xSetS) (j xSetS))
					`(Lsyl (!! xRelI x y ,S2 ,S2)
						,(ex '(x y)
							`(iand (iand ,(h 1) ,(h 2))
								,(ex '(s i e1 s2 j)
									`(iand (iand ,(to (h 1) (cong2 (h 3) (h 4))) ,(to (h 2) (cong2 (h 6) (h 7))))
										(orrd @ iand (mpbird (Lsyl abpS_ubCong ,(h 3)) ,(fst (fst (up 7))))
											(iand (mEqTrd ,(h 6) ,(to (snd (fst (up 7))) (h 3)))
												,(to `(mEqTrd ,(h 7) ,(snd (up 7))) (cong2 (h 5) (h 4)))))))))))))

		# Reaching: the start, a step, equal states and histories, 0 steps or 1
		(theorem F abpS_reach0 ((I S class) (s set)) #"s ec. I -> abpS_reach I S s mz"
			(wits '((s1 xSetS) (x (xSetP xSetS (xSetN pZeroNat))) (y xSetS) (n emptySet))
				(ex '(s1 x y n)
					`(iand
						(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 4 1))) ,(up 4))
							(iand ,(to (at 4 2) `(Lsyl xEq1 ,(at 4 1))) (mEqTrd ,(at 4 3) ,(at 4 2))))
						(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) ,(at 4 3))) (Lsyl foldZero anr))))))
		(theorem F abpS_reachS ((I S class) (b h d k set))
			#"abpS_reach I S b h /\ pr (pr b h) (pr d k) e. run_step S -> abpS_reach I S d k"
			(let ((p (at 3 1)))
				(uses '(s x y n) 'anl
					(wits '((m successorExists) (y2 (xSetP xSetS xSetS)))
						(ex '(s x y2 m)
							`(iand (iand ,(fst (fst p)) (iand ,(fst (snd (fst p))) ,(at 3 3)))
								(Lmpd
									(Lsyl (bi2i xEdge) (sylc xElL (opsSym ,(cong2 (snd (snd (fst p))) (at 3 3))) ,(snd (up 3))))
									(sylc foldSucc ,(snd p) ,(at 3 2)))))))))
		(theorem F abpS_reachEq ((I S B H C K class))
			#"abpS_reach I S B H /\ (B = C /\ H = K) -> abpS_reach I S C K"
			(uses '(s x y n) 'anl
				(ex '(s x y n)
					`(iand
						(iand ,(fst (fst 'anr))
							(iand ,(fst (snd (fst 'anr))) (mEqTrd ,(snd (snd (fst 'anr))) ,(cong2 (fst (snd 'anl)) (snd (snd 'anl))))))
						,(snd 'anr)))))
		(theorem F abpS_follow ((I S class) (b h d k set))
			#"abpS_reach I S b h /\ (d = b /\ k = h \/ pr (pr b h) (pr d k) e. run_step S) -> abpS_reach I S d k"
			(split 'anr
				`(Lsyl abpS_reachEq (iand ,(fst 'anl) (iand (opsSym ,(fst 'anr)) (opsSym ,(snd 'anr)))))
				`(Lsyl abpS_reachS (iand ,(fst 'anl) anr))))

		# What S does for a step of T: stays, steps or is undefined
		(theorem F abpS_ub ((S R class) (bound d set) (b c h k e set))
			#"run_ub S b /\ (k = h \/ k = pr e h) -> E. d ((d = b /\ k = h \/ pr (pr b h) (pr d k) e. run_step S) /\ (pr c d e. R \/ run_ub S d))"
			(put-as 'd 'b
				`(iand
					,(split (snd (up 2))
						`(orld (iand ,(at 3 2) anr))
						`(orrd (Lsyl abpS_runU (iand (iand ,(fst (up 3)) ,(at 3 2)) anr))))
					(orrd (mpbird (Lsyl abpS_ubCong anr) ,(fst (up 2)))))))
		(define (hist p) (list 'Lsyl '(eori (orld anr) (orrd anr)) p))
		(define (ub p k) `(Lsyl abpS_ub (iand ,p ,k)))
		(theorem F abpS_resp ((G wff) (S1 S2 R class) (bound a b c d e set) (h k set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. R) \/ run_ub S2 b"))
			#"G /\ ((pr a b e. R \/ run_ub S2 b) /\ (pr a (pr e c) e. S1 /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h) \/ run_ub S1 a /\ (c = a /\ k = pr e h))) -> E. d ((d = b /\ k = h \/ pr (pr b h) (pr d k) e. run_step S2) /\ (pr c d e. R \/ run_ub S2 d))"
			(split (snd 'anr)
				(split (fst (snd (up 1)))
					# the 3 cases of `hs`, none in the context, as `d` is taken in 1
					`(Lmpd (Lmpd ,(fst (at 2 1)) (sylc hs ,(fst (up 2)) anr)) @ eord
						(eord
							(exp
								,(note (split (snd (at 3 1)) (snd 'anr) `(sylc absurd ,(fst 'anr) ,(fst (at 4 3))))
									(put-as 'd 'b
										`(iand (orld (iand anr ,(at 3 1)))
											(orld (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (at 4 1))))))))
							(!! eximd d @ exp @ iand
								(orrd (Lsyl (xRunI xSetS xSetS xSetS xSetS xSetS) (iand ,(fst 'anr) ,(snd (at 3 1)))))
								(orld ,(snd 'anr))))
						(exp ,(ub 'anr (hist (snd (at 3 1))))))
					(ub 'anr (hist (snd (at 2 1)))))
				(split (fst (snd (up 1)))
					(ub `(Lmpd ,(fst (at 2 1)) (sylc hu ,(fst (up 2)) anr)) `(orrd ,(snd (snd (at 2 1)))))
					(ub 'anr `(orrd ,(snd (snd (at 2 1))))))))

		# The invariant holds at the start and after each step of T
		(theorem F abpS_close ((I S R class) (w set) (bound c k d set))
			#"w = pr c k /\ (abpS_reach I S d k /\ (pr c d e. R \/ run_ub S d)) -> w ec. abpS_inv I S R"
			(list 'Lsyl '(bi2i (!! abpS_invAt c k d)) (ex '(c k) `(iand anl ,(ex '(d) 'anr)))))
		(theorem F abpS_start ((I S R class) (x set) (bound a b set))
			#"x = pr a mz /\ (abpS_reach I S b mz /\ pr a b e. R) -> x ec. abpS_inv I S R"
			(wits '((k (xSetN pZeroNat)))
				`(Lsyl abpS_close
					(iand (mEqTrd ,(fst 'anl) (Lsyl xEq2 (opsSym anr)))
						(iand (Lsyl abpS_reachEq (iand ,(fst (snd 'anl)) (iand (La1i mEqId) (opsSym anr))))
							(orld ,(snd (snd 'anl))))))))
		(theorem F abpS_step ((G wff) (S1 I2 S2 R class) (bound a b c d e v w set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. R) \/ run_ub S2 b"))
			#"(G /\ v ec. abpS_inv I2 S2 R) /\ iterEdge v w (run_step S1) -> w ec. abpS_inv I2 S2 R"
			# T steps from <a, h> to <c, k>, and S is at <b, h0>
			(uses2 '(x y) '(Lsyl (!! xRelE x y xSetS xSetS) (Lsyl (bi1i xEdge) anr)) '(a h e c k)
				(uses2 '(a0 h0) `(Lsyl (bi1i (!! abpS_invAt a0 h0 b)) ,(snd (fst (up 2)))) '(b)
					(note
						`(xInjD xSetS xSetS xSetS xSetS
							(mEqTrd (opsSym ,(at 4 3)) (mEqTrd (opsSym ,(fst (at 4 1))) ,(fst (fst (at 4 2))))))
						(uses '(d)
							`(Lsyl (abpS_resp hu hs)
								(iand ,(fst (fst (up 5)))
									(iand (Lmpd ,(snd (at 5 4)) (orim1d (Lsyl xElL (Lsyl xEq1 ,(fst 'anr))))) ,(snd (at 5 2)))))
							`(Lsyl abpS_close
								(iand (mEqTrd (opsSym ,(snd (at 6 1))) ,(snd (fst (at 6 2))))
									(iand
										(Lsyl abpS_follow
											(iand (Lsyl abpS_reachEq (iand ,(fst (at 6 4)) (iand (La1i mEqId) ,(snd (at 6 5)))))
												,(fst 'anr)))
										,(snd 'anr)))))))))

		(theorem F abpS_out ((I S class) (bound b set) (k h set))
			#"abpS_reach I S b k /\ k = h -> h ec. traces I S"
			(uses '(s x y n) 'anl
				`(Lsyl (bi2i xTracesAt)
					,(ex '(s b x y n)
						`(iand
							(iand ,(fst (fst 'anr))
								(iand ,(fst (snd (fst 'anr))) (mEqTrd ,(snd (snd (fst 'anr))) (Lsyl xEq2 ,(snd 'anl)))))
							,(snd 'anr))))))
		(theorem F pub abp_simRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ pr a b e. R)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. R) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			`(iand
				(exp
					,(uses '(x) '(Lsyl (bi1i (!! df_clel x)) anr)
						(uses '(b t x1 y n) '(Lsyl (bi1i xTracesAt) (Lsyl anr anr))
							(uses '(a) `(sylc st ,(fst (up 2)) (Lsyl (!! iex b) ,(fst (fst 'anr))))
								`(Lsyl (bi2i (!! df_clel x))
									(Lsyl (!! iex x) (iand ,(fst (at 3 1)) (Lsyl xTrace0 (iand anr ,(fst (at 3 1)))))))))))
				(!! iald h @ exp
					,(uses '(a t x y n) '(Lsyl (bi1i xTracesAt) anr)
						(uses '(b) `(sylc hi ,(fst (up 1)) ,(fst (fst 'anr)))
							(note
								`(Lsyl abpS_start
									(iand ,(fst (snd (fst (at 2 1)))) (iand (Lsyl abpS_reach0 ,(fst 'anr)) ,(snd 'anr))))
								(note
									`(Lsyl (!! xReach v w (abpS_step hu hs)) (iand (iand ,(fst (up 3)) anr) ,(snd (at 3 1))))
									(uses2 '(a1 h1) '(Lsyl (bi1i (!! abpS_invAt a1 h1 b1)) anr) '(b1)
										`(Lsyl abpS_out
											(iand ,(fst 'anr)
												,(snd `(xInjD xSetS xSetS xSetS xSetS
													(mEqTrd (opsSym ,(at 6 5)) ,(snd (snd (fst (at 6 1)))))))))))))))))))
