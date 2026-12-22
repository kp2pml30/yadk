# A backward simulation over the traces of `model/trace.mm0`. The invariant on a configuration of T, a state and a history,
# is that S reaches 1 with the same history, at a state related by R or undefined
(define-library (backend amd64-bootstrap proof sim refines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/refines"))
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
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
		# A case of a disjunction whose E. take NAMES, as a branch of `eord`
		(define (case-ex names body) (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body)))))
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

		# Silent runs of S keep the history
		(def F abp_simSilent ((S class) (dummy x y set)) class #"relationClass x y (pr x (pr mz y) e. S)")
		(def F abp_simSilentRun ((S class) (b d set) (dummy n set)) wff #"E. n foldVal b (abp_simSilent S) n d")
		(theorem F abpS_reachC ((I S B C H class)) #"B = C -> (abpS_reach I S B H <-> abpS_reach I S C H)"
			'(ibid (exp (Lsyl abpS_reachEq (iand anr (iand anl (La1i mEqId)))))
				(exp (Lsyl abpS_reachEq (iand anr (iand (opsSym anl) (La1i mEqId)))))))
		(def F local abpS_rch ((I S H class) (dummy v set)) class #"{v | abpS_reach I S v H}")
		(theorem F abpS_rchAt ((I S H class) (b set)) #"b ec. abpS_rch I S H <-> abpS_reach I S b H"
			'(!! mBeta x (Lsyl abpS_reachC (bi2i mSetEq))))
		(theorem F abpS_silStep ((G wff) (I S class) (h v w set))
			#"(G /\ v ec. abpS_rch I S h) /\ iterEdge v w (abp_simSilent S) -> w ec. abpS_rch I S h"
			(uses '(x y) '(Lsyl (!! xRelE x y xSetS xSetS) (Lsyl (bi1i xEdge) anr))
				`(Lsyl (bi2i abpS_rchAt)
					(Lsyl abpS_reachS
						(iand (Lsyl (bi1i abpS_rchAt) ,(snd (fst (up 1))))
							(Lsyl (xRunI xSetS xSetS (xSetN pZeroNat) xSetS xSetS)
								(iand (sylc xElL ,(cong2 (fst (fst 'anr)) `(Lsyl xEq2 ,(snd (fst 'anr)))) ,(snd 'anr))
									(orld (iand (La1i mEqId) (La1i mEqId))))))))))
		(theorem F abpS_runSil ((I S class) (b d h set))
			#"abpS_reach I S b h /\ abp_simSilentRun S b d -> abpS_reach I S d h"
			'(!! opsUse n anr @ Lsyl (bi1i abpS_rchAt) @ Lsyl (!! xReach v w abpS_silStep)
				(iand (iand Lid (Lsyl (bi2i abpS_rchAt) (Lsyl anl anl))) anr)))
		(theorem F pub abp_simSilent0 ((S class) (b d set)) #"d = b -> abp_simSilentRun S b d"
			'(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) anl)) (Lsyl foldZero anr)))

		# What S does for a step of T: runs to a state related or undefined, with the history of T
		(theorem F abpS_ub ((S R class) (bound d set) (b c h k e set))
			#"run_ub S b /\ (k = h \/ k = pr e h) -> E. d ((d = b /\ k = h \/ pr (pr b h) (pr d k) e. run_step S) /\ (pr c d e. R \/ run_ub S d))"
			(put-as 'd 'b
				`(iand
					,(split (snd (up 2))
						`(orld (iand ,(at 3 2) anr))
						`(orrd (Lsyl abpS_runU (iand (iand ,(fst (up 3)) ,(at 3 2)) anr))))
					(orrd (mpbird (Lsyl abpS_ubCong anr) ,(fst (up 2)))))))
		(theorem F abpS_finC ((S R class) (c d z set))
			#"d = z -> ((pr c d e. R \/ run_ub S d) <-> (pr c z e. R \/ run_ub S z))"
			'(oreqd (ibid (Lsyl xElL xEq2) (Lsyl xElL @ Lsyl xEq2 @ opsSym Lid)) abpS_ubCong))
		(theorem F abpS_at ((I S R class) (d k c set) (bound z set))
			#"abpS_reach I S d k /\ (pr c d e. R \/ run_ub S d) -> E. z (abpS_reach I S z k /\ (pr c z e. R \/ run_ub S z))"
			(put-as 'z 'd
				`(iand (Lsyl abpS_reachEq (iand ,(fst (up 2)) (iand (opsSym anr) (La1i mEqId))))
					(mpbid (Lsyl abpS_finC (opsSym anr)) ,(snd (up 2))))))
		(theorem F abpS_ubR ((I S R class) (b h k e c set) (bound z set))
			#"abpS_reach I S b h /\ (run_ub S b /\ (k = h \/ k = pr e h)) -> E. z (abpS_reach I S z k /\ (pr c z e. R \/ run_ub S z))"
			`(Lmpd (Lsyl abpS_ub anr)
				,(case-ex '(d) `(Lsyl abpS_at (iand (Lsyl abpS_follow (iand ,(fst (up 1)) ,(fst 'anr))) ,(snd 'anr))))))
		(define (hist p) (list 'Lsyl '(eori (orld anr) (orrd anr)) p))
		(theorem F abpS_run1 ((I S R class) (b u h k e c set) (bound z set))
			#"(abpS_reach I S b h /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h)) /\ (abp_simSilentRun S b u /\ (e = mz /\ pr c u e. R \/ run_ub S u)) -> E. z (abpS_reach I S z k /\ (pr c z e. R \/ run_ub S z))"
			(let ((ru `(Lsyl (Lsyl abpS_runSil (iand ,(fst 'anl) ,(fst 'anr))) anl)))
				(split (snd 'anr)
					`(Lsyl abpS_at
						(iand
							(Lsyl abpS_reachEq
								(iand ,ru
									(iand (La1i mEqId)
										(opsSym ,(split (snd (fst 'anl)) (snd 'anr) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))))))
							(orld ,(snd 'anr))))
					`(Lsyl abpS_ubR (iand ,ru (iand anr ,(hist (snd (fst 'anl)))))))))
		(theorem F abpS_run2 ((I S R class) (b u p q h k e c set) (bound z set))
			#"(abpS_reach I S b h /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h)) /\ (((abp_simSilentRun S b u /\ pr u (pr e p) e. S) /\ abp_simSilentRun S p q) /\ (pr c q e. R \/ run_ub S q)) -> E. z (abpS_reach I S z k /\ (pr c z e. R \/ run_ub S z))"
			`(Lsyl abpS_at
				(iand
					(Lsyl abpS_runSil
						(iand
							(Lsyl abpS_reachS
								(iand (Lsyl abpS_runSil (iand ,(fst 'anl) ,(fst (fst (fst 'anr)))))
									(Lsyl (xRunI xSetS xSetS xSetS xSetS xSetS) (iand ,(snd (fst (fst 'anr))) ,(snd 'anl)))))
							,(snd (fst 'anr))))
					,(snd 'anr))))
		(theorem F abpS_resp ((G wff) (I S1 S2 R class) (bound a b c e u p q z set) (h k set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun S2 b u /\ run_ub S2 u)") (hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun S2 b u /\ (e = mz /\ pr c u e. R \/ run_ub S2 u)) \/ E. u E. p E. q (((abp_simSilentRun S2 b u /\ pr u (pr e p) e. S2) /\ abp_simSilentRun S2 p q) /\ (pr c q e. R \/ run_ub S2 q))"))
			#"G /\ ((abpS_reach I S2 b h /\ (pr a b e. R \/ run_ub S2 b)) /\ (pr a (pr e c) e. S1 /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h) \/ run_ub S1 a /\ (c = a /\ k = pr e h))) -> E. z (abpS_reach I S2 z k /\ (pr c z e. R \/ run_ub S2 z))"
			(let* ((rb (λ (d) (fst (fst (snd (up d)))))) (ubr (λ (d p k) `(Lsyl abpS_ubR (iand ,(rb d) (iand ,p ,k))))))
				(split (snd 'anr)
					(split (snd (fst (snd (up 1))))
						# the 2 cases of `hs`, none in the context, as their names are taken
						`(Lmpd (Lmpd ,(fst (at 2 1)) (sylc hs ,(fst (up 2)) anr))
							(eord
								,(case-ex '(u) `(Lsyl abpS_run1 (iand (iand ,(rb 3) ,(snd (at 3 1))) anr)))
								,(case-ex '(u p q) `(Lsyl abpS_run2 (iand (iand ,(rb 3) ,(snd (at 3 1))) anr)))))
						(ubr 2 'anr (hist (snd (at 2 1)))))
					(split (snd (fst (snd (up 1))))
						`(Lmpd (Lmpd ,(fst (at 2 1)) (sylc hu ,(fst (up 2)) anr))
							,(case-ex '(u)
								`(Lsyl abpS_ubR
									(iand (Lsyl abpS_runSil (iand ,(rb 3) ,(fst 'anr))) (iand ,(snd 'anr) (orrd ,(snd (snd (at 3 1)))))))))
						(ubr 2 'anr `(orrd ,(snd (snd (at 2 1)))))))))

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
		(theorem F abpS_step ((G wff) (S1 I2 S2 R class) (bound a b c e u p q v w set)
				(hu #"G -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun S2 b u /\ run_ub S2 u)") (hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun S2 b u /\ (e = mz /\ pr c u e. R \/ run_ub S2 u)) \/ E. u E. p E. q (((abp_simSilentRun S2 b u /\ pr u (pr e p) e. S2) /\ abp_simSilentRun S2 p q) /\ (pr c q e. R \/ run_ub S2 q))"))
			#"(G /\ v ec. abpS_inv I2 S2 R) /\ iterEdge v w (run_step S1) -> w ec. abpS_inv I2 S2 R"
			# T steps from <a, h> to <c, k>, and S is at <b, h0>
			(uses2 '(x y) '(Lsyl (!! xRelE x y xSetS xSetS) (Lsyl (bi1i xEdge) anr)) '(a h e c k)
				(uses2 '(a0 h0) `(Lsyl (bi1i (!! abpS_invAt a0 h0 b)) ,(snd (fst (up 2)))) '(b)
					(note
						`(xInjD xSetS xSetS xSetS xSetS
							(mEqTrd (opsSym ,(at 4 3)) (mEqTrd (opsSym ,(fst (at 4 1))) ,(fst (fst (at 4 2))))))
						(uses '(z)
							`(Lsyl (abpS_resp hu hs)
								(iand ,(fst (fst (up 5)))
									(iand
										(iand (Lsyl abpS_reachEq (iand ,(fst (at 5 4)) (iand (La1i mEqId) ,(snd (at 5 5)))))
											(Lmpd ,(snd (at 5 4)) (orim1d (Lsyl xElL (Lsyl xEq1 ,(fst 'anr))))))
										,(snd (at 5 2)))))
							`(Lsyl abpS_close (iand (mEqTrd (opsSym ,(snd (at 6 1))) ,(snd (fst (at 6 2)))) anr)))))))

		(theorem F abpS_out ((I S class) (bound b set) (k h set))
			#"abpS_reach I S b k /\ k = h -> h ec. traces I S"
			(uses '(s x y n) 'anl
				`(Lsyl (bi2i xTracesAt)
					,(ex '(s b x y n)
						`(iand
							(iand ,(fst (fst 'anr))
								(iand ,(fst (snd (fst 'anr))) (mEqTrd ,(snd (snd (fst 'anr))) (Lsyl xEq2 ,(snd 'anl)))))
							,(snd 'anr))))))
		(theorem F pub abp_simRefinesRun ((G wff) (I1 S1 I2 S2 R class) (bound a b c e u p q set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ pr a b e. R)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun S2 b u /\ run_ub S2 u)")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun S2 b u /\ (e = mz /\ pr c u e. R \/ run_ub S2 u)) \/ E. u E. p E. q (((abp_simSilentRun S2 b u /\ pr u (pr e p) e. S2) /\ abp_simSilentRun S2 p q) /\ (pr c q e. R \/ run_ub S2 q))"))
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
													(mEqTrd (opsSym ,(at 6 5)) ,(snd (snd (fst (at 6 1)))))))))))))))))

		# The 1-step form: T is silent and S stays, or S takes 1 step with the event of T, or S is undefined
		(theorem F abpS_hs1 ((G wff) (S1 S2 R class) (bound a b c d e u p q set)
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. R) \/ run_ub S2 b"))
			#"G -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun S2 b u /\ (e = mz /\ pr c u e. R \/ run_ub S2 u)) \/ E. u E. p E. q (((abp_simSilentRun S2 b u /\ pr u (pr e p) e. S2) /\ abp_simSilentRun S2 p q) /\ (pr c q e. R \/ run_ub S2 q))"
			(let ((stay (λ (fin) (put-as 'u 'b `(iand (Lsyl abp_simSilent0 anr) ,fin)))))
				`(exp @ exp @ Lmpd (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl hs (Lsyl anl anl))))
					(eord
						(eord
							(exp (orld ,(stay `(orld (iand ,(fst (snd (up 2))) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (snd (up 2)))))))))
							,(case-ex '(d)
								`(orrd
									,(put-as 'u 'b
										(put-as 'p 'd
											(put-as 'q 'd
												`(iand
													(iand
														(iand (Lsyl abp_simSilent0 ,(at 7 3))
															(sylc xElL ,(cong2 `(opsSym ,(at 7 3)) `(Lsyl xEq2 (opsSym ,(at 7 5)))) ,(fst (at 7 1))))
														(Lsyl abp_simSilent0 (mEqTrd anr (opsSym ,(at 7 5)))))
													(orld (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd (at 7 1)))))))))))
						(exp (orld ,(stay `(orrd (mpbird (Lsyl abpS_ubCong anr) ,(snd (up 2)))))))))))
		(theorem F abpS_hu1 ((G wff) (S1 S2 R class) (bound a b u set) (hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b"))
			#"G -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun S2 b u /\ run_ub S2 u)"
			`(exp @ exp
				,(put-as 'u 'b
					`(iand (Lsyl abp_simSilent0 anr)
						(mpbird (Lsyl abpS_ubCong anr) (Lmpd ,(at 4 2) (sylc hu ,(up 4) ,(at 4 1))))))))
		(theorem F pub abp_simRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ pr a b e. R)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ pr c b e. R \/ E. d (pr b (pr e d) e. S2 /\ pr c d e. R) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			'(abp_simRefinesRun st hi (!! abpS_hu1 a b u hu) (!! abpS_hs1 a b c d e u p q hs)))

		# With the bottom machine as S, every state of S related to one of T has an environment of `abp_ybEnv`
		(define (rel-env R) (string-append "relationClass x y (pr x y e. " R " /\\ abp_ybStateEnv y)"))
		(define (hs-of R)
			(string-append "E. u (abp_simSilentRun (yb_step P L) b u /\\ (e = mz /\\ pr c u e. " R
				" \\/ run_ub (yb_step P L) u)) \\/ E. u E. p E. q (((abp_simSilentRun (yb_step P L) b u /\\ pr u (pr e p) e. yb_step P L) /\\ abp_simSilentRun (yb_step P L) p q) /\\ (pr c q e. "
				R " \\/ run_ub (yb_step P L) q))"))
		(define ub-of "E. u (abp_simSilentRun (yb_step P L) b u /\\ run_ub (yb_step P L) u)")
		(theorem F abpE_at ((s set) (bound v set)) #"s ec. {v | abp_ybStateEnv v} <-> abp_ybStateEnv s"
			'(!! mBeta v (Lsyl abpD_stEnvC (bi2i mSetEq))))
		(theorem F abpE_relAt ((R class) (a b set) (bound x y set))
			(string-append "pr a b e. " (rel-env "R") " <-> pr a b e. R /\\ abp_ybStateEnv b")
			(let ((e (cong2 '(Lsyl (bi2i mSetEq) anl) '(Lsyl (bi2i mSetEq) anr))))
				`(bitr3 xEdge @ !! relationAt x y @ exp @ aneqd (ibid (Lsyl xElL ,e) (Lsyl xElL (opsSym ,e)))
					(Lsyl abpD_stEnvC (Lsyl (bi2i mSetEq) anr)))))
		(theorem F abpE_silStep ((P L class) (v w set) (bound s set))
			#"(yb_layout P L /\ v ec. {s | abp_ybStateEnv s}) /\ iterEdge v w (abp_simSilent (yb_step P L)) -> w ec. {s | abp_ybStateEnv s}"
			(uses '(x y) '(Lsyl (!! xRelE x y xSetS xSetS) (Lsyl (bi1i xEdge) anr))
				(let ((x (at 2 1)))
					`(!! opsUse z1 (La1i emptySet) @ Lsyl (bi2i (!! abpE_at s)) @ Lmpd
						(sylc xElL (Lsyl xEq2 @ Lsyl xEq1 @ opsSym @ Lsyl mZeroBridge anr)
							(sylc xElL ,(cong2 (fst (fst x)) `(Lsyl xEq2 ,(snd (fst x)))) ,(snd x))) @ Lmpd
						(Lsyl (bi1i (!! abpE_at s)) ,(snd (fst (up 2)))) (Lsyl abp_ybEnvStep ,(fst (fst (up 2))))))))
		(theorem F abpE_run ((P L class) (b u set))
			#"yb_layout P L -> abp_ybStateEnv b -> abp_simSilentRun (yb_step P L) b u -> abp_ybStateEnv u"
			'(exp @ exp @ !! opsUse n anr @ Lsyl (bi1i (!! abpE_at s)) @ Lsyl (!! xReach v w (!! abpE_silStep s))
				(iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl (bi2i (!! abpE_at s)) (Lsyl anr (Lsyl anl anl)))) anr)))
		(theorem F abpE_hi ((G wff) (I1 P R class) (bound a b x y set)
				(hi #"G -> a ec. I1 -> E. b (b ec. yb_start P /\ pr a b e. R)"))
			(string-append "G -> a ec. I1 -> E. b (b ec. yb_start P /\\ pr a b e. " (rel-env "R") ")")
			'(exp @ Lsyl (!! eximi b @ iand anl @ Lsyl (bi2i abpE_relAt) @ iand anr @ Lsyl abp_ybEnvStart anl)
				(sylc hi anl anr)))
		(theorem F abpE_hu ((G wff) (S1 P L R class) (bound a b u x y set)
				(hu #"G -> abp_ybStateEnv b -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun (yb_step P L) b u /\ run_ub (yb_step P L) u)"))
			(string-append "G -> pr a b e. " (rel-env "R") " -> run_ub S1 a -> " ub-of)
			'(exp @ Lmpd (Lsyl anl (Lsyl (bi1i abpE_relAt) anr)) @ Lmpd (Lsyl anr (Lsyl (bi1i abpE_relAt) anr)) (Lsyl hu anl)))
		(theorem F abpE_hs ((G wff) (S1 P L R class) (bound a b c e u p q x y set) (hl #"G -> yb_layout P L")
				(hs #"G -> abp_ybStateEnv b -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun (yb_step P L) b u /\ (e = mz /\ pr c u e. R \/ run_ub (yb_step P L) u)) \/ E. u E. p E. q (((abp_simSilentRun (yb_step P L) b u /\ pr u (pr e p) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) p q) /\ (pr c q e. R \/ run_ub (yb_step P L) q))"))
			(string-append "G -> pr a b e. " (rel-env "R") " -> pr a (pr e c) e. S1 -> " (hs-of (rel-env "R")))
			(lets
				((sel (λ (p . ss) (fold (λ (acc s) (list 'Lsyl s acc)) p ss)))
					(envb `(Lsyl anr (Lsyl (bi1i abpE_relAt) ,(at 3 1))))
					(run (λ (sr env) `(Lmpd ,sr (Lmpd ,env (Lsyl abpE_run (Lsyl hl ,(up 3)))))))
					(rel (λ (env) `(orim1d (exp (Lsyl (bi2i abpE_relAt) (iand anr (anwl ,env)))))))
					(env-u (run (sel (at 3 3) 'anl 'anl 'anl) envb))
					(env-p `(Lmpd ,(sel (at 3 3) 'anl 'anl 'anr) (Lmpd ,env-u (Lsyl abp_ybEnvStep (Lsyl hl ,(up 3))))))
					(env-q (run (sel (at 3 3) 'anl 'anr) env-p)))
				`(exp @ exp @ Lmpd
					(Lmpd ,(at 2 2) @ Lmpd (Lsyl anl (Lsyl (bi1i abpE_relAt) ,(at 2 1))) @ Lmpd
						(Lsyl anr (Lsyl (bi1i abpE_relAt) ,(at 2 1))) (Lsyl hs ,(up 2)))
					(orimd
						(!! eximd u @ exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ orim1d @ anim2d @ exp @ Lsyl (bi2i abpE_relAt) @
							iand anr (anwl ,(run (sel (at 3 3) 'anl) envb)))
						(!! eximd u @ !! eximd p @ !! eximd q @ exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) ,(rel env-q))))))
		(theorem F pub abp_simRefinesEnv ((G wff) (I1 S1 P L R class) (bound a b c e u p q set)
				(hl #"G -> yb_layout P L")
				(st #"G -> E. b b ec. yb_start P -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. yb_start P /\ pr a b e. R)")
				(hu #"G -> abp_ybStateEnv b -> pr a b e. R -> run_ub S1 a -> E. u (abp_simSilentRun (yb_step P L) b u /\ run_ub (yb_step P L) u)")
				(hs #"G -> abp_ybStateEnv b -> pr a b e. R -> pr a (pr e c) e. S1 -> E. u (abp_simSilentRun (yb_step P L) b u /\ (e = mz /\ pr c u e. R \/ run_ub (yb_step P L) u)) \/ E. u E. p E. q (((abp_simSilentRun (yb_step P L) b u /\ pr u (pr e p) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) p q) /\ (pr c q e. R \/ run_ub (yb_step P L) q))"))
			#"G -> refines (traces I1 S1) (traces (yb_start P) (yb_step P L))"
			'(abp_simRefinesRun st (!! abpE_hi a b x y hi) (!! abpE_hu a b u x y hu) (!! abpE_hs a b c e u p q x y hl hs)))))
