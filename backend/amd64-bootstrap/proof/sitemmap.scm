# The site of `let x = mmap n`: the ELF within its code, the bottom by its 1 silent step to the ELF's outcome of mmap
(define-library (backend amd64-bootstrap proof sitemmap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof opmmap) F) backend/amd64-bootstrap/proof/opmmap:)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:)
		(prefix (only (backend amd64-bootstrap proof ops) F) backend/amd64-bootstrap/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sitemmap"))
		(import-unit F backend/amd64-bootstrap/proof/opmmap:F)
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(import-unit F backend/amd64-bootstrap/proof/ops:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# H at hypotheses H1 .. Hn, each a proof in the context
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# CTX -> E. V P by K at CTX /\ V = A, HP of CTX -> xSet A
		(define (put-c v hp k) `(Lmpd ,hp (!! eximd ,v (exp ,k))))
		(define (lift p from to) (if (= from to) p `(Lsyl ,p ,(up (- to from)))))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(define bv-set `(xSetP abp_mzSet (abpD_natSet ,(bkM-nat 64))))
		(define mm-set `(xSetP (abpD_natSet ,(bkM-nat 4)) (xSetP (abpD_natSet ,(bkM-nat 2)) xSetS)))
		(define d37 "(Tb1 (Tb0 (Tb1 u4)))")
		(theorem F abp_mmLetC ((P L M G X F J V N E M2 G2 X2 F2 J2 V2 N2 E2 class))
			#"((M = M2 /\ G = G2) /\ (X = X2 /\ F = F2)) /\ ((J = J2 /\ V = V2) /\ (N = N2 /\ E = E2)) -> ((yb_op P L F G M V N E /\ ~ V = mz -> pr (yb_state M G (yb_let X F J)) (pr E (yb_state N (yb_set G X V) J)) e. yb_step P L) <-> (yb_op P L F2 G2 M2 V2 N2 E2 /\ ~ V2 = mz -> pr (yb_state M2 G2 (yb_let X2 F2 J2)) (pr E2 (yb_state N2 (yb_set G2 X2 V2) J2)) e. yb_step P L))"
			(proof (by congr)))
		(define (eqs8 i)
			(let ((e (λ (j) (if (= i j) 'anr same))))
				`(iand (iand (iand ,(e 1) ,(e 2)) (iand ,(e 3) ,(e 4))) (iand (iand ,(e 5) ,(e 6)) (iand ,(e 7) ,(e 8))))))
		(define (gen-let x p i hv) `(ax_mp (!! ax_gen ,x ,p) ,(inst hv `(exp @ mpbid (Lsyl abp_mmLetC ,(eqs8 i)) anl))))
		# `abp_ybLet` at the op `F`, the value `V` and the event `E`
		(theorem F abp_mmYbLet ((P L F V E class) (m g x j n set) (hf #"xSet F") (hv #"xSet V") (he #"xSet E"))
			#"yb_op P L F g m V n E /\ ~ V = mz -> pr (yb_state m g (yb_let x F j)) (pr E (yb_state n (yb_set g x V) j)) e. yb_step P L"
			(gen-let 'zm (gen-let 'zg (gen-let 'zx (gen-let 'zf (gen-let 'zj (gen-let 'zv (gen-let 'zn (gen-let 'ze
				'(!! abp_ybLet zm zg zx zf zj zv zn ze) 8 'he) 7 'xSetS) 6 'hv) 5 'xSetS) 4 'hf) 3 'xSetS) 2 'xSetS) 1 'xSetS))
		(theorem F abp_mmOpAt ((P L class) (g m n set) (bound v n2 e y0 r0 set))
			#"E. v E. n2 E. e yb_op P L (linux_amd64_mmap n) g m v n2 e -> E. y0 yb_at g n (yb_bv u40) y0"
			'(!! eex v @ !! eex n2 @ !! eex e @ Lsyl (!! eximi y0 @ !! eex r0 @ Lsyl anl anl) @ Lsyl anr (!! abp_opMmapE y0 r0)))
		(theorem F abp_mmYC ((G Y0 B N W M K X R K2 Y Y2 class))
			#"Y = Y2 -> ((yb_at G Y0 B Y /\ abp_mmEnd N W M K X Y R K2) <-> (yb_at G Y0 B Y2 /\ abp_mmEnd N W M K X Y2 R K2))"
			(proof (by congr)))
		# the end of `abp_elfMm` with the cell's value of the bottom's mmap
		(theorem F abp_mmEndW ((N W Q class) (m k x g n y0 ce set) (bound r2 k2 y set))
			#"yb_at g n (yb_bv u40) y0 -> E. r2 E. k2 (ce = elf_state Q r2 k2 /\ abp_mmEnd N W m k x y0 r2 k2) -> E. r2 E. k2 E. y (ce = elf_state Q r2 k2 /\ (yb_at g n (yb_bv u40) y /\ abp_mmEnd N W m k x y r2 k2))"
			(under '(r2 k2) `(!! xPut y xSetS (iand ,(fst (at 2 1)) (mpbird (Lsyl abp_mmYC ,(at 2 2)) (iand ,(up 2) ,(snd (at 2 1))))))))
		(define hyp1 "xSet W /\\ (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N))")
		(define hyp2 "pNat q /\\ ((pNat x /\\ paLT x u1000) /\\ abp_kMmap W q x n)")
		(define hyp3 "(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W")
		(define (elf-end q d) (str "~ run_ub (elf_step N) a /\\ abp_opElf N " q " " d " m a h e c (E. r2 E. k2 E. y (c = elf_state (pAdd " q " " d
			") r2 k2 /\\ (yb_at g n (yb_bv u40) y /\\ abp_mmEnd N W m k x y r2 k2)))"))
		# the ELF's run from the code's start, given the bottom's value of the cell of `n`
		(theorem F abp_mmRun ((N W class) (q r k m g x n t a h set) (bound e c r2 k2 y y0 set))
			(str hyp1 " -> " hyp2 " -> " hyp3 " -> abp_goRun N q " d37 " (elf_state q r k) a h -> E. y0 yb_at g n (yb_bv u40) y0 -> "
				(elf-end "q" d37))
			(let* ((h1 (up 5)) (h2 (at 5 1)) (h3 (at 5 2)) (yat (at 5 4)) (gb (at 5 5))
					(cy `(sylc (abp_cellOf xSetS ,bv-set xSetS) ,(fst (snd (fst h3))) ,yat))
					(load (snd cy))
					(ha `(iand ,(fst h2) (iand (iand ,(snd (snd h2)) (iand ,(snd (fst cy)) ,(fst (snd h2))))
						(iand (iand ,(fst h1) ,(fst (snd (fst (snd load))))) ,(snd h1)))))
					(hb `(iand (iand (iand ,(fst (fst h3)) ,(snd (snd (fst h3)))) (La1i abp_cellsId)) ,load))
					(run (app '(!! abp_elfMm e c r2 k2 p1 s1 m1 p2 s2 m2 p3 s3 m3 p4 s4 m4 p5 s5 m5 p6 s6 m6 p7 s7 m7 p8 s8 m8 p9 s9 m9
						p10 s10 m10 p11 s11 m11 e12 p12 s12 m12) ha hb (snd h3) (fst (fst gb)) (snd gb) (snd (fst gb)))))
				(exps 3 (cases '(y0) (drop (at 4 3) '(z1 i1 w1)
					`(iand ,(fst run) (Lmpd ,(snd run) (Lsyl (!! abp_opElfW e c (!! abp_mmEndW r2 k2 y)) ,yat))))))))
		# the end of the code: the bottom steps by mmap with the ELF's outcome to the start of the next code
		(theorem F abp_mmEndCase ((P L N W C Q D class) (m g x j t k b c e n set) (bound r2 k2 d u q2 d2 y set))
			#"xSet (pAdd Q D) -> pNat x /\ paLT x u1000 -> abp_cells k g t -> e = mz -> b = yb_state m g (yb_let x (linux_amd64_mmap n) j) -> E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd Q D) d)) e. C /\ paLT mz d) -> E. r2 E. k2 E. y (c = elf_state (pAdd Q D) r2 k2 /\ (yb_at g n (yb_bv u40) y /\ abp_mmEnd N W m k x y r2 k2)) -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((gset `(abp_setSet xSetS (xSetP xSetS (xSetP ,bv-set xSetS))))
					(tset `(abp_setSet xSetS (xSetP xSetS ,bv-set)))
					(uset `(xSetP xSetS (xSetP ,gset xSetS)))
					(bstep `(Lsyl (abp_mmYbLet ,mm-set (xSetP ,bv-set xSetS) abp_mzSet)
						(iand (Lsyl abp_opMmap (iand ,(fst (snd (at 8 6))) ,(fst (fst (at 8 7))))) (La1i (xPairNe ,bv-set)))))
					(eq `(Lsyl congr_pr (iand (opsSym ,(at 8 4)) (Lsyl congr_pr (iand (opsSym ,(at 8 3)) (opsSym ,(at 8 8)))))))
					(step `(sylc xElL ,eq ,bstep))
					(h (λ (i) (at 10 i)))
					(mme (snd (snd (h 6))))
					(cells (app `(abp_cellsSetV ,bv-set) (h 1) (h 2) (snd (fst mme)) (snd (h 7))))
					(base (app `(abp_atI xSetS xSetS xSetS ,gset xSetS ,tset) (snd (fst (fst mme))) (h 5) (fst (fst (fst mme))) cells
						(snd (fst (h 7)))))
					(at* `(mpbird (Lsyl abp_letAtC (iand (iand ,(fst (h 6)) ,(h 8)) (iand ,(h 9) ,(h 10)))) ,base)))
				(with-dummies (v4 n4 v5 n5 v6 n6) (exps 4 (cases '(d) (cases '(r2 k2 y) (drop (snd (snd (snd (at 6 6)))) '(v3 n3)
					`(!! xPut u ,uset @ iand (orrd ,step) (orrd ,(put-c 'q2 (up 8) `(!! xPut d2 xSetS ,at*)))))))))))
		# `abp_letSite` for mmap, whose memory after it is the ELF's
		(theorem F abp_mmSiteG ((P L N W C Q D class) (r k m g x j t n set) (bound a h e c r2 k2 d y0 y set))
			(str "xSet (pAdd Q D) /\\ ((pNat x /\\ paLT x u1000) /\\ E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd Q D) d)) e. C /\\ paLT mz d)) -> "
				hyp3 " -> A. a A. h (abp_goRun N Q D (elf_state Q r k) a h -> E. y0 yb_at g n (yb_bv u40) y0 -> " (elf-end "Q" "D")
				") -> abp_siteOk P L N W C (elf_state Q r k) (yb_state m g (yb_let x (linux_amd64_mmap n) j)) Q D")
			# split on a step from B at depth 4, with (H1 /\ H2) /\ H3 /\ (the run /\ ...) before it
			(let* ((hy (at 4 3))
					(op `(Lsyl (!! abp_letOp e1 r1 v1 n1 ,mm-set) ,(at 4 4)))
					(opat `(Lsyl (!! abp_mmOpAt v1 n1 e1 y0 r0) ,op))
					(run `(Lmpd ,opat (Lmpd ,(fst (fst hy)) ,(at 4 2))))
					(beq `(sylc (!! abp_letB0 e) (Lsyl abp_letElfH ,(snd run)) ,(snd (fst hy))))
					(beq0 `(sylc (!! abp_letNoStep e p) ,(at 4 4) ,(snd (fst hy))))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 ,beq0)) (La1i (xPairNe xSetS))))
					(none `(iand ,ne (mtd ,(at 4 4) (Lsyl abp_letStepC ,beq0))))
					# each ELF step, in the context ((((Hx /\ cells) /\ E. d _) /\ b = B) /\ xSet (pAdd Q D)) /\ S /\ the ELF's
					(oe '(Lmpd anr (Lsyl anr anl)))
					(g (up 3)) (hk `(xSetP (xSetN (gd1 (gd0 (gd1 pZeroNat)))) (xSetP xSetS (xSetP ,mm-set xSetS))))
					(win `(orld ,(app `(!! abp_letWin p1 r1 k1 u1 ,hk) (fst (lift oe 2 3)) (snd (fst g)) (at 3 3))))
					(end `(orrd ,(app '(!! abp_mmEndCase r2 k2 d u1 q2 d2 y) (snd g) (fst (fst (fst (fst g)))) (snd (fst (fst (fst g))))
						(fst (lift oe 2 3)) (snd (fst g)) (snd (fst (fst g))) (at 3 3))))
					(each `(!! alimd e @ !! alimd c @ exp @ exp @ Lmpd ,(snd oe) @ eord (exp ,win) (exp ,end)))
					(facts `(iand (iand (iand (iand ,(fst (snd (up 4))) ,(fst (snd (fst (at 4 1))))) ,(snd (snd (up 4)))) ,beq) ,(fst (up 4))))
					(step `(orrd @ iand ,(fst run) (Lmpd (Lsyl abp_letElfS ,(snd run)) (Lsyl ,each ,facts)))))
				`(exp @ !! alimd a @ !! alimd h @ exp @ !! iald b @ exp @ casesd ,(cases '(p) step) (exp @ orld ,none))))
		(theorem F pub abp_mmapSite ((P L N W C class) (q r k m g j t x n set) (bound d set))
			(str "E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd q " d37 ") d)) e. C /\\ paLT mz d) /\\ (" hyp1 ") -> " hyp2 " -> " hyp3
				" -> abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x (linux_amd64_mmap n) j)) q " d37)
			(let* ((hq `(Lsyl abpD_natSet (sylc pAddNat ,(fst (at 2 1)) (La1i ,(bkM-nat 37)))))
					(h1 `(iand ,hq (iand ,(fst (snd (at 2 1))) ,(fst (up 2)))))
					(go `(!! iald a @ !! iald h ,(app '(!! abp_mmRun e c r2 k2 y y0) (snd (up 2)) (at 2 1) (at 2 2)))))
				(exps 2 (app '(!! abp_mmSiteG a h e c r2 k2 d y0 y) h1 (at 2 2) go))))
	))
