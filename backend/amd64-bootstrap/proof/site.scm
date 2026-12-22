# `abp_opOk` from facts of each code that the ELF runs within: its runs, and where its steps go
(define-library (backend amd64-bootstrap proof site)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof top) F) backend/amd64-bootstrap/proof/top:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/site"))
		(import-unit F backend/amd64-bootstrap/proof/top:F)

		(def F abp_bAfter ((P L B class) (h b set) (dummy e set)) wff
			#"h = mz /\ b = B \/ E. e (h = pr e mz /\ pr B (pr e b) e. yb_step P L)")
		(def F abp_stepOk ((P L N W C Q D class) (a h b set) (dummy e c p r k u q d set)) wff
			#"~ run_ub (elf_step N) a /\ A. e A. c (pr a (pr e c) e. elf_step N -> E. p E. r E. k ((c = elf_state p r k /\ (paLT Q p /\ paLT p (pAdd Q D))) /\ (e = mz /\ abp_agree N c b \/ (~ e = mz /\ h = mz) /\ E. u (pr b (pr e u) e. yb_step P L /\ abp_agree N c u))) \/ E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q E. d abp_at N W C c u q d)))")
		(def F abp_siteOk ((P L N W C A B Q D class) (dummy a h b set)) wff
			#"A. a A. h A. b (((abp_goRun N Q D A a h /\ abp_bAfter P L B h b) /\ (abp_agree N a b /\ abp_ybStateEnv b)) -> run_ub (yb_step P L) b \/ abp_stepOk P L N W C Q D a h b)")
		(def F abp_sitesOk ((P L N W C class) (dummy a b q d set)) wff
			#"A. a A. b A. q A. d (((abp_at N W C a b q d \/ abp_pre N W C a b q d) /\ abp_rcx a) -> abp_siteOk P L N W C a b q d)")
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		# E. X of the goal from K, which has `X = t` last in its context
		(define (put-at x k) `(!! put ,x (Lsyl (Lcom12 (exp ,k)) (bi2i mSetEq))))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))

		(theorem F abpO_ubC ((S class) (u t set)) #"u = t -> (run_ub S u <-> run_ub S t)" (proof (by congr)))
		(theorem F abpO_relE ((P L N W C class) (s t set) (bound x y q d h z i w e a b set))
			#"pr s t e. abp_rel P L N W C -> s = mz /\ t = mz \/ E. x E. y E. q E. d (((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ E. h E. z E. i E. w ((z = pr x mz /\ w = pr s h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ t = y \/ E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L)) /\ abp_agree N s t))))"
			'(Lsyl (!! eex a @ !! eex b @ mpbid (Lsyl abp_topBodyC anl) anr) (!! xRelE a b xSetS xSetS)))
		(theorem F abpO_ub ((P L N R class) (s t set) (bound e c u set))
			#"run_ub (yb_step P L) t -> abp_simAt P L N R s t"
			(let ((stay (λ (k) `(!! put u (Lsyl (Lcom12 (exp (iand (Lsyl abp_simSilent0 anr) ,k))) (bi2i mSetEq))))))
				(with-dummies (p o)
					`(iand (exp ,(stay '(mpbird (Lsyl abpO_ubC anr) anll)))
						(!! iald e @ !! iald c @ exp @ orld ,(stay '(orrd @ mpbird (Lsyl abpO_ubC anr) anll)))))))
		(theorem F abpO_atC ((N W C A B A2 B2 Q D class))
			#"A = A2 /\ B = B2 -> (abp_at N W C A B Q D <-> abp_at N W C A2 B2 Q D)" (proof (by congr)))
		(theorem F abpO_stepC ((S class) (s e set) (C C2 class)) #"C = C2 -> (pr s (pr e C) e. S <-> pr s (pr e C2) e. S)"
			(proof (by congr)))
		(theorem F abpO_disjC ((B B2 C C2 class) (e h set))
			#"B = B2 /\ C = C2 -> (e = mz /\ B = pr C h \/ ~ e = mz /\ B = pr C (pr e h) <-> e = mz /\ B2 = pr C2 h \/ ~ e = mz /\ B2 = pr C2 (pr e h))"
			(proof (by congr)))
		(theorem F abpO_atAgree ((N W C A B D class) (bound q r k m g j t set)) #"abp_at N W C A B q D -> abp_agree N A B"
			`(!! eex r @ !! eex k @ !! eex m @ !! eex g @ !! eex j @ !! eex t
				,(ex '(q r k m g j) '(iand (Lsyl anl anl) (Lsyl anr (Lsyl anr anr))))))
		(theorem F abpO_relAt ((P L N W C class) (c u set) (bound x y q d h z i w e a b r k m g j t set))
			#"abp_at N W C c u q d -> abp_rcx c -> pr c u e. abp_rel P L N W C"
			(let ((zw `(mEqTrd ,(at 7 5) (mEqTrd (sylc xPairEq ,(at 7 2) (opsSym ,(at 7 4))) (opsSym anr)))))
				(list 'exp (wits '((x xSetS) (y xSetS) (h (xSetN pZeroNat)) (z (xSetP xSetS (xSetN pZeroNat))) (i emptySet) (w (xSetP xSetS xSetS)))
					`(Lsyl (!! abp_topRelI x y q d h z i w e a b)
						(orrd ,(ex '(x y q d)
							`(iand (iand (orld (mpbid (Lsyl abpO_atC (iand (opsSym ,(at 7 2)) (opsSym ,(at 7 3)))) ,(fst (up 6))))
									(mpbid (Lsyl abp_rcxC (opsSym ,(at 7 2))) ,(snd (up 6))))
								,(ex '(h z i w)
									`(iand (iand ,(at 7 5) anr)
										(iand (mpbid (Lsyl foldR (Lsyl (bi1i mSetEq) ,zw)) (Lsyl foldZero ,(at 7 6)))
											(iand (orld (iand ,(at 7 4) (opsSym ,(at 7 3)))) (Lsyl (!! abpO_atAgree q r k m g j t) ,(fst (up 6)))))))))))))))
		(theorem F abpO_relEnd ((P L N W C class) (c v set) (bound q d x y h z i w e a b r k m g j t set))
			#"(c = mz /\ v = mz \/ E. q E. d abp_at N W C c v q d) -> abp_rcx c -> pr c v e. abp_rel P L N W C"
			'(exp @ Lmpd anl @ eord (exp @ Lsyl (!! abp_topRelI x y q d h z i w e a b) (orld anr))
				(exp @ Lmpd (Lsyl anr anl) @ Lsyl (!! eex q @ !! eex d @ !! abpO_relAt x y q d h z i w e a b r k m g j t) anr)))
		(theorem F abpO_goEdge ((N Q D class) (bound s c e p r k h v w a b set))
			#"((pr s (pr e c) e. elf_step N /\ (c = elf_state p r k /\ (paLT Q p /\ paLT p (pAdd Q D)))) /\ (v = pr s h /\ (e = mz /\ w = pr c h \/ ~ e = mz /\ w = pr c (pr e h)))) -> iterEdge v w (abp_go N Q D)"
			(let ((ceq (pth 'anll 'anl 'anr 'anl)))
				(wits '((a xSetS) (b xSetS))
					`(Lsyl (bi2i xEdge) @ Lsyl (!! xRelI a b xSetS xSetS)
						,(ex '(a b)
							`(iand (iand anlr anr)
								,(ex '(s h e p r k)
									`(iand (iand (mEqTrd anlr ,(pth 'anll 'anr 'anl)) (mpbid (Lsyl abpO_stepC ,ceq) ,(pth 'anll 'anl 'anl)))
										(iand ,(pth 'anll 'anl 'anr 'anr)
											(mpbird (Lsyl abpO_disjC (iand anr (opsSym ,ceq))) ,(pth 'anll 'anr 'anr)))))))))))
		(theorem F abpO_relGo ((P L N W C class) (bound x y q d h z i w e c u j v a b set))
			#"(((((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ z = pr x mz) /\ foldVal z (abp_go N q d) j v) /\ (zSucc j i /\ iterEdge v w (abp_go N q d))) /\ (w = pr c h /\ ((h = mz /\ u = y \/ E. e (h = pr e mz /\ pr y (pr e u) e. yb_step P L)) /\ abp_agree N c u)) -> pr c u e. abp_rel P L N W C"
			`(Lsyl (!! abp_topRelI x y q d h z i w e a b)
				(orrd ,(ex '(x y q d)
					`(iand ,(pth 'anl 'anl 'anl 'anl)
						,(ex '(h z i w)
							`(iand (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl))
								(iand (Lmpd ,(pth 'anl 'anr 'anr) (Lmpd ,(pth 'anl 'anr 'anl) (Lsyl (!! foldSucc j i v w) ,(pth 'anl 'anl 'anr))))
									(Lsyl anr anr)))))))))
		(theorem F abpO_hs1 ((P L R class) (c t e set) (bound u set))
			#"e = mz /\ pr c t e. R -> E. u (abp_simSilentRun (yb_step P L) t u /\ (e = mz /\ pr c u e. R \/ run_ub (yb_step P L) u))"
			(put-at 'u `(iand (Lsyl abp_simSilent0 anr)
				(orld (iand ,(pth 'anl 'anl) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(pth 'anl 'anr)))))))
		(theorem F abpO_hs2 ((P L R class) (c t e v set) (bound u f o set))
			#"pr t (pr e v) e. yb_step P L /\ pr c v e. R -> E. u E. f E. o (((abp_simSilentRun (yb_step P L) t u /\ pr u (pr e f) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) f o) /\ (pr c o e. R \/ run_ub (yb_step P L) o))"
			(put-at 'u (put-at 'f (put-at 'o
				`(iand
					(iand
						(iand (Lsyl abp_simSilent0 ,(at 4 2))
							(sylc xElL (sylc xPairEq (opsSym ,(at 4 2)) (Lsyl xEq2 (opsSym ,(at 4 3)))) (Lsyl anl ,(up 3))))
						(Lsyl abp_simSilent0 (mEqTrd anr (opsSym ,(at 4 3)))))
					(orld (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl anr ,(up 3)))))))))
		(theorem F abpO_evNe ((P L class) (h t y set) (bound e set))
			#"E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L) -> ~ h = mz"
			'(!! eex e @ mpbird (noteqd (Lsyl Teqeq1 anl)) (La1i (xPairNe xSetS))))
		(theorem F abpO_bAfter0 ((P L class) (h t y set) (bound e set))
			#"h = mz /\ (h = mz /\ t = y \/ E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L)) -> t = y"
			'(Lmpd anr @ eord (exp @ Lsyl anr anr) (exp @ sylc absurd (Lsyl abpO_evNe anr) (Lsyl anl anl))))
		# A step within the code with an event: the bottom takes its step, and the run goes on from the same start
		(theorem F abpO_insEv ((P L N W C class) (bound x y q d h z i w e c s t p r k v u f o set))
			#"(((((((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ ((z = pr x mz /\ w = pr s h) /\ foldVal z (abp_go N q d) i w)) /\ abp_bAfter P L y h t) /\ pr s (pr e c) e. elf_step N) /\ ((c = elf_state p r k /\ (paLT q p /\ paLT p (pAdd q d))) /\ (~ e = mz /\ h = mz))) /\ E. v (pr t (pr e v) e. yb_step P L /\ abp_agree N c v)) -> E. u (abp_simSilentRun (yb_step P L) t u /\ (e = mz /\ pr c u e. abp_rel P L N W C \/ run_ub (yb_step P L) u)) \/ E. u E. f E. o (((abp_simSilentRun (yb_step P L) t u /\ pr u (pr e f) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) f o) /\ (pr c o e. abp_rel P L N W C \/ run_ub (yb_step P L) o))"
			(let* ((bv (pth 'anl 'anl 'anl)) (b (pth bv 'anl)) (vv (pth bv 'anr)) (a (pth b 'anl)) (y (pth b 'anr))
					(run (pth a 'anl 'anl 'anr)) (h2 (pth 'anl 'anl 'anr)) (hmz (pth y 'anr 'anr))
					(ystep `(sylc xElL (Lsyl xEq1 (Lsyl (!! abpO_bAfter0 g) (iand ,hmz ,(pth a 'anl 'anr)))) ,(pth vv 'anl)))
					(edge `(Lsyl (!! abpO_goEdge s c e p r k h w w2 a1 b1)
						(iand (iand ,(pth a 'anr) ,(pth y 'anl))
							(iand ,(pth run 'anl 'anr)
								(orrd (iand ,(pth y 'anr 'anl) (mEqTrd anr (Lsyl xEq2 (mEqTrd ,h2 (Lsyl xEq2 (opsSym ,hmz)))))))))))
					(rel `(Lsyl (!! abpO_relGo x y q d h2 z i2 w2 e c v i w a1 b1)
						(iand (iand (iand (iand ,(pth a 'anl 'anl 'anl) ,(pth run 'anl 'anl)) ,(pth run 'anr)) (iand (Lsyl anr anl) ,edge))
							(iand anr (iand (orrd (Lsyl (!! iex e) (iand ,h2 ,ystep))) ,(pth vv 'anr)))))))
				(begin
					`(imp @ Lcom12 @ !! eex v @ Lcom12 @ exp
						,(wits '((h2 (xSetP xSetS (xSetN pZeroNat))) (i2 successorExists) (w2 (xSetP xSetS xSetS)))
							`(orrd (Lsyl (!! abpO_hs2 u f o) (iand ,(pth vv 'anl) ,rel))))))))
		# A step that stays within the code
		(theorem F abpO_ins ((P L N W C class) (bound x y q d h z i w e c s t p r k v u f o set))
			#"((((((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ ((z = pr x mz /\ w = pr s h) /\ foldVal z (abp_go N q d) i w)) /\ abp_bAfter P L y h t) /\ pr s (pr e c) e. elf_step N) /\ E. p E. r E. k ((c = elf_state p r k /\ (paLT q p /\ paLT p (pAdd q d))) /\ (e = mz /\ abp_agree N c t \/ (~ e = mz /\ h = mz) /\ E. v (pr t (pr e v) e. yb_step P L /\ abp_agree N c v)))) -> E. u (abp_simSilentRun (yb_step P L) t u /\ (e = mz /\ pr c u e. abp_rel P L N W C \/ run_ub (yb_step P L) u)) \/ E. u E. f E. o (((abp_simSilentRun (yb_step P L) t u /\ pr u (pr e f) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) f o) /\ (pr c o e. abp_rel P L N W C \/ run_ub (yb_step P L) o))"
			(let* ((c4 (pth 'anl 'anl)) (a (pth c4 'anl 'anl)) (y (pth c4 'anl 'anr 'anl))(z5 (pth c4 'anr)) (run (pth a 'anl 'anl 'anr))
					(edge `(Lsyl (!! abpO_goEdge s c e p r k h w w2 a1 b1)
						(iand (iand ,(pth a 'anr) ,y) (iand ,(pth run 'anl 'anr) (orld (iand ,(pth z5 'anl) anr))))))
					(rel `(Lsyl (!! abpO_relGo x y q d h z i2 w2 g c t i w a1 b1)
						(iand (iand (iand (iand ,(pth a 'anl 'anl 'anl) ,(pth run 'anl 'anl)) ,(pth run 'anr)) (iand (Lsyl anr anl) ,edge))
							(iand anr (iand ,(pth a 'anl 'anr) ,(pth z5 'anr)))))))
				(begin
					`(imp @ Lcom12 @ !! eex p @ !! eex r @ !! eex k @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
						(exp ,(wits '((i2 successorExists) (w2 (xSetP xSetS xSetS)))
							`(orld (Lsyl (!! abpO_hs1 u) (iand ,(pth z5 'anl) ,rel)))))
						(exp @ Lsyl (!! abpO_insEv x y q d h z i w e c s t p r k v u f o)
							(iand (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anr 'anl))) ,(pth 'anr 'anr)))))))
		# A step that leaves the code
		(theorem F abpO_lea ((P L N W C class) (bound c t e v u f o q2 d2 set))
			#"E. v ((e = mz /\ v = t \/ pr t (pr e v) e. yb_step P L) /\ (c = mz /\ v = mz \/ E. q2 E. d2 abp_at N W C c v q2 d2)) -> abp_rcx c -> E. u (abp_simSilentRun (yb_step P L) t u /\ (e = mz /\ pr c u e. abp_rel P L N W C \/ run_ub (yb_step P L) u)) \/ E. u E. f E. o (((abp_simSilentRun (yb_step P L) t u /\ pr u (pr e f) e. yb_step P L) /\ abp_simSilentRun (yb_step P L) f o) /\ (pr c o e. abp_rel P L N W C \/ run_ub (yb_step P L) o))"
			(let* ((rel '(Lsyl (!! abpO_relEnd q2 d2 x1 y1 h1 z1 i1 w1 e1 a1 b1 r1 k1 m1 g1 j1 t1) anr))
					(relx `(Lmpd (Lsyl anr anl) (Lsyl ,rel (Lsyl anl anl)))))
				(begin
					`(!! eex v @ exp @ Lmpd (Lsyl anl anl) @ eord
						(exp @ orld @ Lsyl (!! abpO_hs1 u)
							(iand (Lsyl anl anr) (sylc xElL (Lsyl xEq2 (Lsyl anr anr)) ,relx)))
						(exp @ orrd @ Lsyl (!! abpO_hs2 u f o) (iand anr ,relx))))))
		(theorem F abpO_stepSim ((P L N W C class) (bound x y q d h z i w s t set))
			#"((((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ ((z = pr x mz /\ w = pr s h) /\ foldVal z (abp_go N q d) i w)) /\ (abp_bAfter P L y h t /\ abp_agree N s t)) /\ abp_stepOk P L N W C q d s h t -> abp_simAt P L N (abp_rel P L N W C) s t"
			(let* ((g (pth 'anl 'anl))
					(go (ex '(z i w) (pth g 'anl 'anl 'anr)))
					(rs `(Lmpd ,(pth g 'anl 'anl 'anl 'anr) (Lsyl abp_rcxGo ,go)))
					(rc `(Lmpd ,(pth 'anl 'anr) (Lmpd ,rs (La1i abp_rcxStep)))))
				(with-dummies (e1 c1 p1 r1 k1 v1 q1 d1)
					`(iand (exp @ sylc absurd ,(pth 'anl 'anr 'anl) anr)
						(!! iald e @ !! iald c @ exp @ Lmpd (Lmpd anr (Lsyl eal (Lsyl eal ,(pth 'anl 'anr 'anr)))) @ eord
							(exp @ Lsyl (!! abpO_ins x y q d h z i w e c s t p r k v u f o)
								(iand (iand (iand ,(pth g 'anl 'anl) ,(pth g 'anl 'anr 'anl)) ,(pth 'anl 'anr)) anr))
							(exp @ Lmpd ,rc @ Lsyl (!! abpO_lea c t e v u f o q2 d2) anr))))))
		(theorem F abpO_core3 ((P L N W C class) (bound s t x y q d h z i w e set))
			#"((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) -> E. h E. z E. i E. w ((z = pr x mz /\ w = pr s h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ t = y \/ E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L)) /\ abp_agree N s t))) -> abp_sitesOk P L N W C /\ abp_ybStateEnv t -> abp_simAt P L N (abp_rel P L N W C) s t"
			(let* ((site (pth 'anl 'anl)) (rest (pth 'anl 'anr)) (zw (pth rest 'anl)) (fold (pth rest 'anr 'anl))
					(baf (pth rest 'anr 'anr 'anl)) (agr (pth rest 'anr 'anr 'anr))
					(hyp `(iand (iand ,(ex '(z i w) `(iand ,zw ,fold)) ,baf) (iand ,agr ,(pth 'anr 'anr))))
					(dis `(Lmpd ,hyp (Lsyl eal (Lsyl eal (Lsyl eal (Lmpd ,site (Lsyl eal (Lsyl eal (Lsyl eal (Lsyl eal ,(pth 'anr 'anl))))))))))))
				(begin
					`(Lcom12 @ !! eex h @ !! eex z @ !! eex i @ !! eex w @ Lcom12 @ exp @ exp @ Lmpd ,dis @ eord
						(exp @ Lsyl (!! abpO_ub e1 c1 u1) anr)
						(exp @ Lsyl (!! abpO_stepSim x y q d h z i w s t)
							(iand (Lsyl (iand (iand ,site (iand ,zw ,fold)) (iand ,baf ,agr)) anl) anr))))))
		(theorem F abpO_core ((P L N W C class) (bound s t x y q d h z i w e set))
			#"abp_sitesOk P L N W C /\ ((abp_ybStateEnv t /\ (s = mz /\ t = mz \/ E. x E. y E. q E. d (((abp_at N W C x y q d \/ abp_pre N W C x y q d) /\ abp_rcx x) /\ E. h E. z E. i E. w ((z = pr x mz /\ w = pr s h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ t = y \/ E. e (h = pr e mz /\ pr y (pr e t) e. yb_step P L)) /\ abp_agree N s t)))))) /\ ~ s = mz) -> abp_simAt P L N (abp_rel P L N W C) s t"
			`(Lmpd ,(pth 'anr 'anl 'anr) @ eord (exp @ sylc absurd ,(pth 'anl 'anr 'anr) ,(pth 'anr 'anl))
				(exp @ Lmpd (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl 'anl)) @ Lsyl
					(!! eex x @ !! eex y @ !! eex q @ !! eex d @ imp (!! abpO_core3 s t x y q d h z i w e)) anr)))
		(theorem F pub abp_opSim ((P L N W C class)) #"abp_sitesOk P L N W C -> abp_opOk P L N W C"
			(begin
				`(!! iald s @ !! iald t @ exp @ Lsyl (!! abpO_core s t x y q d h z i w e)
					(iand anl (iand (iand ,(pth 'anr 'anl 'anl) (Lsyl (!! abpO_relE x y q d h z i w e a b) ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anr))))))))
