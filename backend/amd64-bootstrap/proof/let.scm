# The site of a let: the ELF within its code, the bottom by its 1 silent step
(define-library (backend amd64-bootstrap proof let)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof site) F) backend/amd64-bootstrap/proof/site:)
		(prefix (only (backend amd64-bootstrap proof eff) F) backend/amd64-bootstrap/proof/eff:)
		(prefix (only (backend amd64-bootstrap proof inv) F) backend/amd64-bootstrap/proof/inv:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/let"))
		(import-unit F backend/amd64-bootstrap/proof/site:F)
		(import-unit F backend/amd64-bootstrap/proof/eff:F)
		(import-unit F backend/amd64-bootstrap/proof/inv:F)
		(def F abp_letEnd ((P L N W F G M K X V R K2 class) (dummy v n e s set)) wff
			#"((abp_regs R /\ elf_image K2 N = W) /\ (abp_mem N K2 M /\ abp_cellsBut K K2 X)) /\ A. v A. n A. e (yb_op P L F G M v n e -> (n = M /\ e = mz) /\ E. s (v = pr V s /\ mem_raw_loadRel K2 (abp_cell X) u8 s))")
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
		(theorem F abp_letKC ((M G A T S class) (R wff) (K K2 class))
			#"K = K2 -> ((K = A -> pr (yb_state M G K) T e. S -> R) <-> (K2 = A -> pr (yb_state M G K2) T e. S -> R))"
			(proof (by congr)))
		(theorem F abp_letEK ((P L class) (m g x f j t set) (bound e r v n set))
			#"pr (yb_state m g (yb_let x f j)) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L f g m v n e /\ (~ v = mz /\ r = yb_state n (yb_set g x v) j)))"
			`(ax_mp (!! ax_gen k abp_ybLetE)
				,(inst '(xSetP (xSetN (gd1 (gd0 (gd1 pZeroNat)))) (xSetP xSetS (xSetP xSetS xSetS)))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))
		(theorem F abp_letFC ((P L M G X J T class) (bound e r v n set) (F F2 class))
			#"F = F2 -> ((pr (yb_state M G (yb_let X F J)) T e. yb_step P L -> E. e E. r (T = pr e r /\ E. v E. n (yb_op P L F G M v n e /\ (~ v = mz /\ r = yb_state n (yb_set G X v) J)))) <-> (pr (yb_state M G (yb_let X F2 J)) T e. yb_step P L -> E. e E. r (T = pr e r /\ E. v E. n (yb_op P L F2 G M v n e /\ (~ v = mz /\ r = yb_state n (yb_set G X v) J)))))"
			(proof (by congr)))
		# `abp_ybLetE` at the op `F`
		(theorem F abp_letEF ((P L F class) (m g x j t set) (bound e r v n set) (hf #"xSet F"))
			#"pr (yb_state m g (yb_let x F j)) t e. yb_step P L -> E. e E. r (t = pr e r /\ E. v E. n (yb_op P L F g m v n e /\ (~ v = mz /\ r = yb_state n (yb_set g x v) j)))"
			`(ax_mp (!! ax_gen f abp_letEK) ,(inst 'hf (sub-by 'abp_letFC))))
		(theorem F abp_letOp ((P L F class) (m g x j t set) (bound e r v n set) (hf #"xSet F"))
			#"pr (yb_state m g (yb_let x F j)) t e. yb_step P L -> E. v E. n E. e yb_op P L F g m v n e"
			'(Lsyl (!! eximi v excom) @ Lsyl excom @ Lsyl (!! eximi e @ !! eex r @ Lsyl (!! eximi v @ !! eximi n anl) anr)
				(abp_letEF hf)))
		(theorem F abp_cellsSetC ((K G T K2 X Z class) (U U2 class))
			#"U = U2 -> ((pNat X /\ paLT X u1000 -> abp_cells K G T -> abp_cellsBut K K2 X -> mem_raw_loadRel K2 (abp_cell X) u8 Z -> abp_cells K2 (yb_set G X (pr U Z)) (yb_set T X U)) <-> (pNat X /\ paLT X u1000 -> abp_cells K G T -> abp_cellsBut K K2 X -> mem_raw_loadRel K2 (abp_cell X) u8 Z -> abp_cells K2 (yb_set G X (pr U2 Z)) (yb_set T X U2)))"
			(proof (by congr)))
		(theorem F abp_cellsSetV ((K G T K2 V class) (x z set) (hv #"xSet V"))
			#"pNat x /\ paLT x u1000 -> abp_cells K G T -> abp_cellsBut K K2 x -> mem_raw_loadRel K2 (abp_cell x) u8 z -> abp_cells K2 (yb_set G x (pr V z)) (yb_set T x V)"
			`(ax_mp (!! ax_gen u abp_cellsSet) ,(inst 'hv (sub-by 'abp_cellsSetC))))
		(theorem F abp_letB0 ((P L B class) (h b set) (bound e set)) #"h = mz -> abp_bAfter P L B h b -> b = B"
			'(exp @ Lmpd anr @ eord (exp @ Lsyl anr anr)
				(exp @ sylc absurd (Lsyl (!! eex e @ mpbird (noteqd (Lsyl Teqeq1 anl)) (La1i (xPairNe xSetS))) anr) (Lsyl anl anl))))
		(theorem F abp_letAgC ((N C B P R K M G J P2 R2 K2 M2 G2 J2 class))
			#"(P = P2 /\ R = R2) /\ (K = K2 /\ (M = M2 /\ (G = G2 /\ J = J2))) -> (((C = elf_state P R K /\ B = yb_state M G J) /\ abp_mem N K M) <-> ((C = elf_state P2 R2 K2 /\ B = yb_state M2 G2 J2) /\ abp_mem N K2 M2))"
			(proof (by congr)))
		(theorem F abp_letAgree ((N J class) (c b p r k m g set) (hj #"xSet J"))
			#"c = elf_state p r k -> b = yb_state m g J -> abp_mem N k m -> abp_agree N c b"
			(let ((eqs `(iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6)))))))
				(with-dummies (p1 r1 k1 m1 g1 j1)
					`(exp @ exp @ xPut xSetS @ xPut xSetS @ xPut xSetS @ xPut xSetS @ xPut xSetS @ xPut hj @
						mpbird (Lsyl abp_letAgC ,eqs) ,(up 6)))))
		# A step that stays within the code: silent, the bottom where it is
		(theorem F abp_letWin ((P L N Q D K class) (m g b c e h set) (bound p r k u set) (hk #"xSet K"))
			#"e = mz -> b = yb_state m g K -> abp_inWin N Q D m c -> E. p E. r E. k ((c = elf_state p r k /\ (paLT Q p /\ paLT p (pAdd Q D))) /\ (e = mz /\ abp_agree N c b \/ (~ e = mz /\ h = mz) /\ E. u (pr b (pr e u) e. yb_step P L /\ abp_agree N c u)))"
			`(exp @ !! eximd p @ !! eximd r @ !! eximd k @ exp @
				iand (iand ,(fst 'anr) ,(fst (snd 'anr)))
					(orld @ iand (Lsyl anl anl)
						(Lmpd ,(snd (snd 'anr)) (Lmpd (Lsyl anr anl) (Lsyl (abp_letAgree hk) ,(fst 'anr)))))))
		(theorem F abp_letYsC ((N G X V J N2 V2 class)) #"N = N2 /\ V = V2 -> yb_state N (yb_set G X V) J = yb_state N2 (yb_set G X V2) J"
			(proof (by congr)))
		(theorem F abp_letAtC ((N W C A B Q D A2 B2 Q2 D2 class))
			#"(A = A2 /\ B = B2) /\ (Q = Q2 /\ D = D2) -> (abp_at N W C A B Q D <-> abp_at N W C A2 B2 Q2 D2)" (proof (by congr)))
		# The end of the code with the bottom's step to `r`: the bottom steps with it to the start of the next code
		(theorem F abp_letFin ((P L N W C Q D V class) (m g x j t k b c e p r2 k2 d e1 r n v s set) (bound u q2 d2 set)
				(hv #"xSet V") (hq #"xSet (pAdd Q D)"))
			#"pr j (pr (yb_set t x V) (pr (pAdd Q D) d)) e. C /\ paLT mz d -> pNat x /\ paLT x u1000 -> abp_cells k g t -> c = elf_state (pAdd Q D) r2 k2 -> e = mz -> (abp_regs r2 /\ elf_image k2 N = W) /\ (abp_mem N k2 m /\ abp_cellsBut k k2 x) -> pr b p e. yb_step P L -> p = pr e1 r -> n = m /\ e1 = mz -> r = yb_state n (yb_set g x v) j -> v = pr V s /\ mem_raw_loadRel k2 (abp_cell x) u8 s -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((hy (λ (d i) (if (= i 1) (up d) (at d (- i 1)))))
					(pe `(mEqTrd ,(hy 11 8) (Lsyl congr_pr (iand (mEqTrd ,(snd (hy 11 9)) (opsSym ,(hy 11 5))) (opsSym ,(at 11 11))))))
					(step `(sylc xElL (Lsyl congr_pr (iand ,same ,pe)) ,(hy 11 7)))
					(h (λ (i) (hy 13 i)))
					(el (h 6))
					(cells `(Lmpd ,(snd (h 11)) (Lmpd ,(snd (snd el)) (Lmpd ,(h 3) (Lsyl (abp_cellsSetV hv) ,(h 2))))))
					(base `(Lmpd ,(fst (snd el)) (Lmpd ,cells (Lmpd ,(fst (fst el)) (Lmpd ,(h 1)
						(Lsyl (abp_atI xSetS xSetS xSetS (abp_setSet xSetS (xSetP xSetS (xSetP hv xSetS))) xSetS
							(abp_setSet xSetS (xSetP xSetS hv))) ,(snd (fst el))))))))
					(ueq `(mEqTrd ,(at 13 11) (mEqTrd ,(h 10) (Lsyl abp_letYsC (iand ,(fst (h 9)) ,(fst (h 11)))))))
					(at* `(mpbird (Lsyl abp_letAtC (iand (iand ,(h 4) ,ueq) (iand ,(at 13 12) ,(at 13 13)))) ,base)))
				(exps 10 `(!! xPut u xSetS @ iand (orrd ,step) (orrd @ !! xPut q2 hq @ !! xPut d2 xSetS ,at*)))))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# H at hypotheses H1 .. Hn, each a proof in the context
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(define (letE-step hf beq step) `(Lsyl (!! abp_letEF e1 r v n ,hf) (sylc xElL (Lsyl xEq1 ,beq) ,step)))
		(theorem F abp_letAnd ((A B G Q wff) (h #"B -> G /\ A -> Q")) #"A /\ B -> G -> Q"
			'(exp @ sylc h (Lsyl anr anl) (iand anr (Lsyl anl anl))))
		(theorem F abp_letEndCase ((P L N W C Q D F V class) (m g x j t k b c e p set) (bound r2 k2 d u q2 d2 set)
				(hf #"xSet F") (hv #"xSet V") (hq #"xSet (pAdd Q D)"))
			#"pNat x /\ paLT x u1000 -> abp_cells k g t -> e = mz -> b = yb_state m g (yb_let x F j) -> pr b p e. yb_step P L -> E. d (pr j (pr (yb_set t x V) (pr (pAdd Q D) d)) e. C /\ paLT mz d) -> E. r2 E. k2 (c = elf_state (pAdd Q D) r2 k2 /\ abp_letEnd P L N W F g m k x V r2 k2) -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((out (λ (d) `(Lmpd ,(fst (at d 8)) (Lsyl (!! eal e1) (Lsyl (!! eal n) (Lsyl (!! eal v) ,(snd (snd (at d 6)))))))))
					(fin (app '(!! abp_letFin u q2 d2 hv hq) (at 9 5) (up 9) (at 9 1) (fst (at 9 6)) (at 9 2)
						(fst (snd (at 9 6))) (at 9 4) (at 9 7) (fst (out 9)) (snd (snd (at 9 8))) (at 9 9))))
				(with-dummies (s1 s2 s3 s4 s5) (exps 4 (cases '(d) (cases '(r2 k2)
					`(Lmpd ,(letE-step 'hf (at 6 3) (at 6 4))
						(Lcom12 @ !! eex e1 @ !! eex r @ abp_letAnd @ !! eex v @ !! eex n @ Lcom12 @ exp
							,(drop (snd (out 8)) '(s) fin)))))))))
		(theorem F abp_letElfH ((N Q D M A H class) (bound e c set) (F (wff c))) #"abp_opElf N Q D M A H e c F -> H = mz"
			(with-dummies (p r k) '(Lsyl anl anl)))
		(theorem F abp_letElfS ((N Q D M A H class) (bound e c set) (F (wff c)))
			#"abp_opElf N Q D M A H e c F -> A. e A. c (pr A (pr e c) e. elf_step N -> e = mz /\ (abp_inWin N Q D M c \/ F))"
			(with-dummies (p r k) 'anr))
		(theorem F abp_letNoStep ((P L B class) (h b set) (bound e p set))
			#"~ E. p pr B p e. yb_step P L -> abp_bAfter P L B h b -> b = B"
			'(exp @ Lmpd anr @ eord (exp @ Lsyl anr anr)
				(exp @ sylc absurd (Lsyl anl anl) @ Lsyl (!! eex e @ !! xPut p (xSetP xSetS xSetS) @
					sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl anr anl)) anr)))
		(theorem F abp_letStepC ((S B class) (b set) (bound p set)) #"b = B -> E. p pr b p e. S -> E. p pr B p e. S"
			'(!! eximd p @ exp @ sylc xElL (Lsyl xEq1 anl) anr))
		(define (lift p from to) (if (= from to) p `(Lsyl ,p ,(up (- to from)))))
		(theorem F pub abp_letSite ((P L N W C Q D F V class) (r k m g x j t set) (bound a h e c r2 k2 d v n set)
				(hf #"xSet F") (hv #"xSet V") (hq #"xSet (pAdd Q D)"))
			#"(pNat x /\ paLT x u1000) /\ E. d (pr j (pr (yb_set t x V) (pr (pAdd Q D) d)) e. C /\ paLT mz d) -> (abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)) /\ elf_image k N = W -> A. a A. h (abp_goRun N Q D (elf_state Q r k) a h -> E. v E. n E. e yb_op P L F g m v n e -> ~ run_ub (elf_step N) a /\ abp_opElf N Q D m a h e c (E. r2 E. k2 (c = elf_state (pAdd Q D) r2 k2 /\ abp_letEnd P L N W F g m k x V r2 k2))) -> abp_siteOk P L N W C (elf_state Q r k) (yb_state m g (yb_let x F j)) Q D"
			# split on a step from B at depth 4, with ((H1 /\ H2) /\ H3) /\ (the run /\ ...) before it
			(let* ((hy (at 4 3))
					(op `(Lsyl (!! abp_letOp e r0 v n hf) ,(at 4 4)))
					(run `(Lmpd ,op (Lmpd ,(fst (fst hy)) ,(at 4 2))))
					(beq `(sylc (!! abp_letB0 e) (Lsyl abp_letElfH ,(snd run)) ,(snd (fst hy))))
					(beq0 `(sylc (!! abp_letNoStep e p) ,(at 4 4) ,(snd (fst hy))))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 ,beq0)) (La1i (xPairNe xSetS))))
					(none `(iand ,ne (mtd ,(at 4 4) (Lsyl abp_letStepC ,beq0))))
					(bstep `(sylc xElL (Lsyl xEq1 (opsSym ,beq)) ,(at 4 4)))
					# each ELF step, in the context ((((Hx /\ cells) /\ E. d _) /\ b = B) /\ the bottom's step) /\ S /\ the ELF's
					(oe '(Lmpd anr (Lsyl anr anl)))
					(g (up 3)) (hk '(xSetP (xSetN (gd1 (gd0 (gd1 pZeroNat)))) (xSetP xSetS (xSetP hf xSetS))))
					(win `(orld ,(app `(!! abp_letWin p1 r1 k1 u1 ,hk) (fst (lift oe 2 3)) (snd (fst g)) (at 3 3))))
					(end `(orrd ,(app '(!! abp_letEndCase r2 k2 d u1 q2 d2 hf hv hq) (fst (fst (fst (fst g)))) (snd (fst (fst (fst g))))
						(fst (lift oe 2 3)) (snd (fst g)) (snd g) (snd (fst (fst g))) (at 3 3))))
					(each `(!! alimd e @ !! alimd c @ exp @ exp @ Lmpd ,(snd oe) @ eord (exp ,win) (exp ,end)))
					(facts `(iand (iand (iand (iand ,(fst (up 4)) ,(fst (snd (fst (at 4 1))))) ,(snd (up 4))) ,beq) ,bstep))
					(step `(orrd @ iand ,(fst run) (Lmpd (Lsyl abp_letElfS ,(snd run)) (Lsyl ,each ,facts)))))
				`(exp @ !! alimd a @ !! alimd h @ exp @ !! iald b @ exp @ casesd ,(cases '(p) step) (exp @ orld ,none))))))
