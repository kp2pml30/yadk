# The simulation with the bottom machine as S: every state of S related to one of T has an environment of `abp_ybEnv`
(define-library (backend amd64-bootstrap proof sim env)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/env"))
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (uses names p body) (list 'Lmpd p (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body))))))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))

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
