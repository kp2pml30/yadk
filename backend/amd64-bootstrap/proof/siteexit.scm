# The site of an exit: the ELF within its pushes, pops and syscall, the bottom by its exit step with the word of the cell
(define-library (backend amd64-bootstrap proof siteexit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:)
		(prefix (only (backend amd64-bootstrap proof sitebi) F) backend/amd64-bootstrap/proof/sitebi:)
		(prefix (only (backend amd64-bootstrap proof progex) F) backend/amd64-bootstrap/proof/progex:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/siteexit"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(import-unit F backend/amd64-bootstrap/proof/sitebi:F)
		(import-unit F backend/amd64-bootstrap/proof/progex:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# the ith of the hypotheses of a context of depth d
		(define (hh d i) (if (= i 1) (up d) (at d (- i 1))))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# H at hypotheses H1 .. Hn, each a proof in the context
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		(define q6 "(pAdd q (Tb0 (Tb1 u1)))")
		(define q7 "(pAdd q (Tb1 (Tb1 u1)))")
		(define q9 "(pAdd q (Tb1 u4))")
		(define q10 "(pAdd q (Tb0 (Tb1 u2)))")
		(define d12 "(Tb0 (Tb0 (Tb1 u1)))")
		(define ops (str "pNat q /\\ (((abp_cPush W q /\\ abp_disp W q u2 Y) /\\ abp_cPopRdi W " q6 ") /\\ ((abp_cPush8 W " q7 " /\\ a64_at W " q7
			" u1 x_exitNr) /\\ (abp_cPopRax W " q9 " /\\ abp_cSys W " q10 ")))"))
		(define set0 '(xSetN pZeroNat))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		# the equalities of `abx_exitC` with the I-th from `x = X` and the others reflexive
		(define (eqs i) (fold (λ (acc j) `(iand ,acc ,(if (= j i) 'anr '(La1i mEqId)))) (if (= i 1) 'anr '(La1i mEqId)) '(2 3 4)))
		(define (gen x p i) `(ax_mp (!! ax_gen ,x ,p) ,(inst 'xSetS `(exp @ mpbid (Lsyl abx_exitC ,(eqs i)) anl))))
		(theorem F abx_exitC ((P L M G Y W M2 G2 Y2 W2 class))
			#"(((M = M2 /\ G = G2) /\ Y = Y2) /\ W = W2) -> ((yb_at G Y (yb_bv u40) W -> pr (yb_state M G (linux_amd64_exit Y)) (pr (linux_amd64_exitEvent W) mz) e. yb_step P L) <-> (yb_at G2 Y2 (yb_bv u40) W2 -> pr (yb_state M2 G2 (linux_amd64_exit Y2)) (pr (linux_amd64_exitEvent W2) mz) e. yb_step P L))"
			(proof (by congr)))
		# `abp_ybExit` at the variables
		(theorem F abx_ybExitF ((P L class) (m g y w set))
			#"yb_at g y (yb_bv u40) w -> pr (yb_state m g (linux_amd64_exit y)) (pr (linux_amd64_exitEvent w) mz) e. yb_step P L"
			(gen 'zm (gen 'zg (gen 'zc (gen 'zw '(!! abp_ybExit zm zg zc zw) 4) 3) 2) 1))
		# the ops of the ELF's lemmas from the code and the cell's bounds
		(theorem F abx_exOps ((W Y class) (q set))
			(str "pNat q /\\ abp_kExit W q Y -> (pNat Y /\\ paLT Y u1000) -> " ops)
			(let* ((ke (snd (up 1))) (kp (fst (fst ke))) (cell (at 1 1)))
				(exps 1 `(iand ,(fst (up 1)) (iand (iand (iand ,(fst kp) (iand ,(snd kp) ,cell)) ,(snd (fst ke)))
					(iand ,(fst (snd ke)) ,(snd (snd ke))))))))
		(theorem F abx_exH ((N Q M A H X class)) #"abp_exOp N Q M A H X -> H = mz"
			(with-dummies (p r k e c) '(Lsyl anl anl)))
		(theorem F abx_exS ((N Q M A H X class) (bound e c set))
			#"abp_exOp N Q M A H X -> A. e A. c (pr A (pr e c) e. elf_step N -> ((e = mz /\ abp_inWin N Q (Tb0 (Tb0 (Tb1 u1))) M c) \/ (e = linux_amd64_exitEvent X /\ c = mz)))"
			(with-dummies (p r k) 'anr))
		# the progress and the ELF's steps of the run
		(theorem F abx_exGo ((N W Y M class) (q r k a h x set) (bound z1 i1 w1 set))
			(str ops " -> (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N)) -> xSet W -> abp_regs r -> abp_mem N k M -> elf_image k N = W -> mem_raw_loadRel k (abp_cell Y) u8 x -> abp_goRun N q " d12 " (elf_state q r k) a h -> ~ run_ub (elf_step N) a /\\ abp_exOp N q M a h x")
			(let* ((m8 (at 8 8))
					(prog (app '(!! abp_progExit e c p1 s1 m1 p2 s2 m2 p3 s3 m3 p4 s4 m4 e5 p5 s5 m5) (up 8) (hh 8 2) (hh 8 3) (hh 8 4) (hh 8 5) (hh 8 6)
						(fst (fst m8)) (snd m8) (snd (fst m8)) (hh 8 7)))
					(elf (app '(!! abp_elfExit e c p1 s1 m1 p2 s2 m2 p3 s3 m3 p4 s4 m4 e5 p5 s5 m5) (up 8) (hh 8 4) (hh 8 5) (hh 8 7) (hh 8 6)
						(fst (fst m8)) (snd m8) (snd (fst m8)))))
				(exps 7 (drop (hh 7 8) '(z1 i1 w1) `(iand ,prog ,elf)))))
		# each step of the ELF stays within the code or is the exit, which the bottom's exit step meets
		(theorem F abx_exEach ((P L N W C class) (q y m g w b a h set) (bound e c pb rb kb u q2 d2 set))
			(str "yb_at g y (yb_bv u40) w -> b = yb_state m g (linux_amd64_exit y) -> "
				"A. e A. c (pr a (pr e c) e. elf_step N -> ((e = mz /\\ abp_inWin N q " d12 " m c) \\/ (e = linux_amd64_exitEvent w /\\ c = mz))) -> "
				"A. e A. c (pr a (pr e c) e. elf_step N -> E. pb E. rb E. kb ((c = elf_state pb rb kb /\\ (paLT q pb /\\ paLT pb (pAdd q " d12 "))) /\\ "
				"(e = mz /\\ abp_agree N c b \\/ (~ e = mz /\\ h = mz) /\\ E. u (pr b (pr e u) e. yb_step P L /\\ abp_agree N c u))) \\/ "
				"E. u ((e = mz /\\ u = b \\/ pr b (pr e u) e. yb_step P L) /\\ (c = mz /\\ u = mz \\/ E. q2 E. d2 abp_at N W C c u q2 d2)))")
			(let* ((hk '(xSetP (xSetN (gd0 (gd0 (gd1 pZeroNat)))) (xSetP (xSetN (gd1 (gd1 pZeroNat))) xSetS)))
					(u (λ (d) `(Lmpd ,(at d 3) ,(at d 2))))
					(win `(orld ,(app `(!! abp_letWin pb rb kb u ,hk) (fst (at 4 4)) (at 4 1) (snd (at 4 4)))))
					(eq `(Lsyl congr_pr (iand (opsSym ,(at 5 1)) (Lsyl congr_pr (iand (opsSym ,(fst (at 5 4))) (opsSym ,(at 5 5)))))))
					(end `(orrd (!! xPut u ,set0 (iand (orrd (sylc xElL ,eq (Lsyl abx_ybExitF ,(up 5)))) (orld (iand ,(snd (at 5 4)) ,(at 5 5))))))))
				(exps 1 `(!! alimd e (!! alimd c (exp (exp (Lmpd ,(u 3) (eord (exp ,win) (exp ,end))))))))))
		(define hyp1 "(xSet W /\\ (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N)))")
		(define hyp2 "pNat q /\\ abp_kExit W q y")
		(define hyp3 "(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W")
		(define bst "(yb_state m g (linux_amd64_exit y))")
		(define hyp4 (str "((abp_goRun N q " d12 " (elf_state q r k) a h /\\ abp_bAfter P L " bst " h b) /\\ (abp_agree N a b /\\ abp_ybStateEnv b))"))
		# the bottom steps, with the word of the cell
		(theorem F abx_exLeaf ((P L N W C class) (q r k m g y t a h b set) (bound w1 set))
			(str hyp1 " -> " hyp2 " -> (" hyp3 ") -> " hyp4 " -> E. w1 yb_at g y (yb_bv u40) w1 -> run_ub (yb_step P L) b \\/ abp_stepOk P L N W C q " d12 " a h b")
			(let* ((bv `(xSetP abp_mzSet (abpD_natSet ,(bkM-nat 64))))
					(r3 (hh 4 3)) (mm (hh 4 4)) (ya (hh 4 5))
					(cy `(sylc (abp_cellOf xSetS ,bv xSetS) ,(fst (snd (fst r3))) ,ya))
					(ops (app 'abx_exOps (hh 4 2) (snd (fst cy))))
					(run (app '(!! abx_exGo zz1 zi1 zw1) ops (snd (hh 4 1)) (fst (hh 4 1)) (fst (fst r3)) (snd (snd (fst r3))) (snd r3) (snd cy)
						(fst (fst mm))))
					(beq `(sylc (!! abp_letB0 e) (Lsyl abx_exH ,(snd run)) ,(snd (fst mm))))
					(each (app '(!! abx_exEach e c pb rb kb u q2 d2) ya beq `(Lsyl abx_exS ,(snd run)))))
				(exps 3 (cases '(w1) `(orrd (iand ,(fst run) ,each))))))
		# the code at `q` of an exit meets `abp_siteOk`
		(theorem F pub abp_exitSite ((P L N W C class) (q r k m g y t set))
			(str hyp1 " -> " hyp2 " -> (" hyp3 ") -> abp_siteOk P L N W C (elf_state q r k) " bst " q " d12)
			(let* ((leaf (app 'abx_exLeaf (hh 5 1) (hh 5 2) (hh 5 3) (hh 5 4)))
					(k5 `(Lmpd (Lsyl (!! eximi w1 anl) ,(snd (at 5 5))) ,leaf))
					(step (drop `(Lsyl (!! abp_ybExitE e1 s w1) ,(at 4 4)) '(e1 s) k5))
					(hy (at 4 3))
					(beq0 `(sylc (!! abp_letNoStep e pp) ,(at 4 4) ,(snd (fst hy))))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 ,beq0)) (La1i (xPairNe xSetS))))
					(none `(iand ,ne (mtd ,(at 4 4) (Lsyl abp_letStepC ,beq0)))))
				`(exp (exp (!! iald a (!! iald h (!! iald b (exp (casesd ,(cases '(pp) step) (exp (orld ,none)))))))))))
	))
