# The site of a do: the ELF within its code, the bottom by its 1 silent step with no value
(define-library (backend amd64-bootstrap proof dosite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/dosite"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(def F abp_doEnd ((P L N W F G M K R K2 class) (dummy n set)) wff
			#"((abp_regs R /\ elf_image K2 N = W) /\ abp_cellsEq K K2) /\ E. n (yb_op P L F G M mz n mz /\ abp_mem N K2 n)")
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(define (sub-by c) `(exp @ mpbid (Lsyl ,c anr) anl))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# H at hypotheses H1 .. Hn, each a proof in the context
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		(define (lift p from to) (if (= from to) p `(Lsyl ,p ,(up (- to from)))))
		(theorem F abp_doEK ((P L class) (m g f j t set) (bound e r v n set))
			#"pr (yb_state m g (yb_do f j)) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L f g m v n e /\ (v = mz /\ r = yb_state n g j)))"
			`(ax_mp (!! ax_gen k abp_ybDoE)
				,(inst '(xSetP (xSetN (gd0 (gd1 (gd1 pZeroNat)))) (xSetP xSetS xSetS))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))
		(theorem F abp_doFC ((P L M G J T class) (bound e r v n set) (F F2 class))
			#"F = F2 -> ((pr (yb_state M G (yb_do F J)) T e. yb_step P L -> E. e E. r (T = pr e r /\ E. v E. n (yb_op P L F G M v n e /\ (v = mz /\ r = yb_state n G J)))) <-> (pr (yb_state M G (yb_do F2 J)) T e. yb_step P L -> E. e E. r (T = pr e r /\ E. v E. n (yb_op P L F2 G M v n e /\ (v = mz /\ r = yb_state n G J)))))"
			(proof (by congr)))
		(theorem F abp_doEF ((P L F class) (m g j t set) (bound e r v n set) (hf #"xSet F"))
			#"pr (yb_state m g (yb_do F j)) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L F g m v n e /\ (v = mz /\ r = yb_state n g j)))"
			`(ax_mp (!! ax_gen f abp_doEK) ,(inst 'hf (sub-by 'abp_doFC))))
		(theorem F abp_doStepC ((P L M G F J V N E M2 G2 F2 J2 V2 N2 E2 class))
			#"(((((M = M2 /\ G = G2) /\ F = F2) /\ J = J2) /\ V = V2) /\ N = N2) /\ E = E2 -> ((yb_op P L F G M V N E /\ V = mz -> pr (yb_state M G (yb_do F J)) (pr E (yb_state N G J)) e. yb_step P L) <-> (yb_op P L F2 G2 M2 V2 N2 E2 /\ V2 = mz -> pr (yb_state M2 G2 (yb_do F2 J2)) (pr E2 (yb_state N2 G2 J2)) e. yb_step P L))"
			(proof (by congr)))
		# the equalities of `abp_doStepC` with the I-th from `x = X` and the others reflexive
		(define (eqs i) (fold (λ (acc j) `(iand ,acc ,(if (= j i) 'anr same))) (if (= i 1) 'anr same) '(2 3 4 5 6 7)))
		(define (sub-by2 c es) `(exp @ mpbid (Lsyl ,c ,es) anl))
		(define (step-sub i) (sub-by2 'abp_doStepC (eqs i)))
		# `abp_ybDo` at its 1st variable `e`, then the others, in the order of `abp_doStepC`'s equalities reversed
		(theorem F abp_doStep ((P L F class) (m g j n set) (hf #"xSet F"))
			#"yb_op P L F g m mz n mz /\ mz = mz -> pr (yb_state m g (yb_do F j)) (pr mz (yb_state n g j)) e. yb_step P L"
			(let* ((s0 '(!! abp_ybDo zm zg zf zj zv zn ze))
					(gen (λ (x p i hx) `(ax_mp (!! ax_gen ,x ,p) ,(inst hx (step-sub i))))))
				(gen 'zm (gen 'zg (gen 'zj (gen 'zn (gen 'zf (gen 'zv (gen 'ze s0 7 'abp_mzSet) 5 'abp_mzSet) 3 'hf) 6 'xSetS) 4 'xSetS) 2 'xSetS) 1 'xSetS)))
		# the bottom's step with a pair of sets as its result
		(theorem F abp_doStepE ((P L F class) (m g j n set) (bound p e1 r set) (hf #"xSet F"))
			#"yb_op P L F g m mz n mz -> E. p E. e1 E. r (pr (yb_state m g (yb_do F j)) p e. yb_step P L /\ (p = pr e1 r /\ (e1 = mz /\ r = yb_state n g j)))"
			(let* ((hs '(xSetP xSetS (xSetP xSetS xSetS)))
					(step `(Lsyl (abp_doStep hf) (iand ,(up 3) ,same)))
					(step2 `(sylc xElL (Lsyl xEq2 (opsSym ,(at 3 1))) ,step))
					(peq `(mEqTrd ,(at 3 1) (Lsyl congr_pr (iand (opsSym ,(at 3 2)) (opsSym ,(at 3 3)))))))
				`(!! xPut p (xSetP abp_mzSet ,hs) @ !! xPut e1 abp_mzSet @ !! xPut r ,hs @ iand ,step2 (iand ,peq (iand ,(at 3 2) ,(at 3 3))))))
		(theorem F abp_doOp ((P L F class) (m g j t set) (bound e r v n set) (hf #"xSet F"))
			#"pr (yb_state m g (yb_do F j)) t e. yb_step P L -> E. v E. n E. e (yb_op P L F g m v n e /\ v = mz)"
			'(Lsyl (!! eximi v excom) @ Lsyl excom @ Lsyl (!! eximi e @ !! eex r @ Lsyl (!! eximi v @ !! eximi n (iand anl (Lsyl anl anr))) anr)
				(abp_doEF hf)))
		# The end of the code with the bottom's step to `r`: the bottom steps with it to the start of the next code
		(theorem F abp_doFin ((P L N W C Q D class) (g j t k b c e p r2 k2 d e1 r n set) (bound u q2 d2 set) (hq #"xSet (pAdd Q D)"))
			#"pr j (pr t (pr (pAdd Q D) d)) e. C /\ paLT mz d -> abp_cells k g t -> c = elf_state (pAdd Q D) r2 k2 -> e = mz -> (abp_regs r2 /\ elf_image k2 N = W) /\ abp_cellsEq k k2 -> pr b p e. yb_step P L -> p = pr e1 r -> e1 = mz /\ abp_mem N k2 n -> r = yb_state n g j -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((hy (λ (d i) (if (= i 1) (up d) (at d (- i 1)))))
					(pe `(mEqTrd ,(hy 9 7) (Lsyl congr_pr (iand (mEqTrd ,(fst (hy 9 8)) (opsSym ,(hy 9 4))) (opsSym ,(at 9 9))))))
					(step `(sylc xElL (Lsyl congr_pr (iand ,same ,pe)) ,(hy 9 6)))
					(h (λ (i) (hy 11 i)))
					(el (h 5))
					(cells `(Lmpd ,(h 2) (Lsyl abp_cellsKeep ,(snd el))))
					(base `(Lmpd ,(snd (h 8)) (Lmpd ,cells (Lmpd ,(fst (fst el)) (Lmpd ,(h 1)
						(Lsyl (abp_atI xSetS xSetS xSetS xSetS xSetS xSetS) ,(snd (fst el))))))))
					(ueq `(mEqTrd ,(at 11 9) ,(h 9)))
					(at* `(mpbird (Lsyl abp_letAtC (iand (iand ,(h 3) ,ueq) (iand ,(at 11 10) ,(at 11 11)))) ,base)))
				(exps 8 `(!! xPut u xSetS @ iand (orrd ,step) (orrd @ !! xPut q2 hq @ !! xPut d2 xSetS ,at*)))))
		(theorem F abp_doEndCase ((P L N W C Q D F class) (m g j t k b c e set) (bound r2 k2 d u q2 d2 n p1 e11 r1 set) (hf #"xSet F") (hq #"xSet (pAdd Q D)"))
			#"abp_cells k g t -> e = mz -> b = yb_state m g (yb_do F j) -> E. d (pr j (pr t (pr (pAdd Q D) d)) e. C /\ paLT mz d) -> E. r2 E. k2 (c = elf_state (pAdd Q D) r2 k2 /\ abp_doEnd P L N W F g m k r2 k2) -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((m6 (at 6 6)) (step `(sylc xElL (Lsyl xEq1 (opsSym ,(at 6 2))) ,(fst m6)))
					(fin (app '(!! abp_doFin u q2 d2 hq) (at 6 3) (up 6) (fst (at 6 4)) (at 6 1) (fst (snd (at 6 4))) step (fst (snd m6))
						`(iand ,(fst (snd (snd m6))) ,(snd (at 6 5))) (snd (snd (snd m6)))))
					(pair (drop `(Lsyl (!! abp_doStepE p1 e11 r1 hf) ,(fst (at 5 5))) '(p1 e11 r1) fin)))
				(with-dummies (s1) (exps 2 (cases '(d) (cases '(r2 k2) (drop (snd (snd (at 4 4))) '(n) pair)))))))
		(theorem F pub abp_doSite ((P L N W C Q D F class) (r k m g j t set) (bound a h e c r2 k2 d v n set)
				(hf #"xSet F") (hq #"xSet (pAdd Q D)"))
			#"E. d (pr j (pr t (pr (pAdd Q D) d)) e. C /\ paLT mz d) -> (abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)) /\ elf_image k N = W -> A. a A. h (abp_goRun N Q D (elf_state Q r k) a h -> E. v E. n E. e (yb_op P L F g m v n e /\ v = mz) -> ~ run_ub (elf_step N) a /\ abp_opElf N Q D m a h e c (E. r2 E. k2 (c = elf_state (pAdd Q D) r2 k2 /\ abp_doEnd P L N W F g m k r2 k2))) -> abp_siteOk P L N W C (elf_state Q r k) (yb_state m g (yb_do F j)) Q D"
			(let* ((hy (at 4 3))
					(op `(Lsyl (!! abp_doOp e r0 v n hf) ,(at 4 4)))
					(run `(Lmpd ,op (Lmpd ,(fst (fst hy)) ,(at 4 2))))
					(beq `(sylc (!! abp_letB0 e) (Lsyl abp_letElfH ,(snd run)) ,(snd (fst hy))))
					(beq0 `(sylc (!! abp_letNoStep e p) ,(at 4 4) ,(snd (fst hy))))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 ,beq0)) (La1i (xPairNe xSetS))))
					(none `(iand ,ne (mtd ,(at 4 4) (Lsyl abp_letStepC ,beq0))))
					(bstep `(sylc xElL (Lsyl xEq1 (opsSym ,beq)) ,(at 4 4)))
					(oe '(Lmpd anr (Lsyl anr anl)))
					(g (up 3)) (hk '(xSetP (xSetN (gd0 (gd1 (gd1 pZeroNat)))) (xSetP hf xSetS)))
					(win `(orld ,(app `(!! abp_letWin p1 r1 k1 u1 ,hk) (fst (lift oe 2 3)) (snd (fst g)) (at 3 3))))
					(end `(orrd ,(app '(!! abp_doEndCase r2 k2 d u1 q2 d2 n1 p3 e3 r3 hf hq) (fst (fst (fst g))) (fst (lift oe 2 3)) (snd (fst g))
						(snd (fst (fst g))) (at 3 3))))
					(each `(!! alimd e @ !! alimd c @ exp @ exp @ Lmpd ,(snd oe) @ eord (exp ,win) (exp ,end)))
					(facts `(iand (iand (iand ,(fst (snd (fst (at 4 1)))) ,(up 4)) ,beq) ,bstep))
					(step `(orrd @ iand ,(fst run) (Lmpd (Lsyl abp_letElfS ,(snd run)) (Lsyl ,each ,facts)))))
				`(exp @ !! alimd a @ !! alimd h @ exp @ !! iald b @ exp @ casesd ,(cases '(p) step) (exp @ orld ,none))))))
