# The site of `do mem_raw_forget y x`: the do's site at the ELF's facts of the code of PUSH imm8 0; POP rax
(define-library (backend amd64-bootstrap proof siteforget)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof dosite) F) backend/amd64-bootstrap/proof/dosite:)
		(prefix (only (backend amd64-bootstrap proof progforget) F) backend/amd64-bootstrap/proof/progforget:)
		(prefix (only (backend amd64-bootstrap proof valforget) F) backend/amd64-bootstrap/proof/valforget:)
		(prefix (only (backend amd64-bootstrap proof ops) F) backend/amd64-bootstrap/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/siteforget"))
		(import-unit F backend/amd64-bootstrap/proof/dosite:F)
		(import-unit F backend/amd64-bootstrap/proof/progforget:F)
		(import-unit F backend/amd64-bootstrap/proof/valforget:F)
		(import-unit F backend/amd64-bootstrap/proof/ops:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path ,(cases vs k)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# F applied to the proofs A, then BS
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		(define bv64-set `(xSetP abp_mzSet (abpD_natSet ,(bkM-nat 64))))
		(define (nat-of l) (fst (snd (fst (snd l)))))
		(define fg "(mem_raw_forget y x)")
		(define d3 "(Tb1 u1)")
		(define guard (str "E. v E. n E. e (yb_op P L " fg " g m v n e /\\ v = mz)"))
		(define h2 "xSet W /\\ (pNat N /\\ ~ paLT u10000000 (pAdd u400000 N))")
		(define ops "pNat q /\\ (abp_kPush8 W q mz /\\ abp_cPopRax W (pAdd q u2))")
		(define h4 "(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W")
		(define facts "E. p1 E. x1 (yb_at g y (yb_bv u40) p1 /\\ (yb_at g x (yb_bv u40) x1 /\\ mem_raw_writable m p1 x1))")
		# the names and the window that a forget outcome has
		(theorem F abp_fgFacts ((P L class) (g m y x set) (bound v n e p1 x1 set))
			(str guard " -> " facts)
			(with-dummies (w1) '(!! eex v (!! eex n (!! eex e (Lsyl (!! eximi p1 (!! eximi x1 (iand anl (iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))))
				(Lsyl anr (Lsyl (! abp_opForgetE P L g m v n e y x p1 x1) anl))))))))
		# the end of the ELF within the code as `abp_doEnd` asks, with a forget outcome of the window
		(theorem F abp_fgEnd ((P L N W Q class) (k g m t y x c set) (bound r2 k2 p1 x1 n2 w2 j2 b2 set))
			(str "(abp_cells k g t /\\ abp_mem N k m) /\\ " facts " -> "
				"E. r2 E. k2 (c = elf_state Q r2 k2 /\\ ((abp_regs r2 /\\ elf_image k2 N = W) /\\ (abp_mem N k2 m /\\ abp_cellsEq k k2))) -> "
				"E. r2 E. k2 (c = elf_state Q r2 k2 /\\ abp_doEnd P L N W " fg " g m k r2 k2)")
			(let* ((lift (λ (p) `(Lsyl ,p anl)))
					(yat (fst (at 2 1))) (xat (fst (snd (at 2 1)))) (wr (snd (snd (at 2 1))))
					(m1 (at 2 2))
					(cy `(sylc (abp_cellOf xSetS ,bv64-set xSetS) ,(fst (up 2)) ,yat))
					(ldk (snd cy))
					(mem2 (fst (snd (snd m1))))
					(fn (ap '(!! abp_forgetNew n2 w2 j2 b2 xSetS) (nat-of ldk) mem2 wr))
					(op `(Lsyl abp_opForget (iand ,(lift yat) (iand ,(lift xat) ,(fst 'anr)))))
					(en `(Lmpd ,fn (!! eximd n2 (exp (iand ,op ,(snd 'anr)))))))
				`(imp ,(cases '(p1 x1) (under '(r2 k2) `(iand ,(fst m1)
					(iand (iand ,(fst (snd m1)) ,(snd (snd (snd m1)))) ,en)))))))
		(define conj (str "~ run_ub (elf_step N) a /\\ abp_opElf N q " d3 " m a h e c (E. r2 E. k2 (c = elf_state (pAdd q " d3 ") r2 k2 /\\ "
			"abp_doEnd P L N W " fg " g m k r2 k2))"))
		# the ELF's facts at a reached state
		(theorem F abp_fgRun ((P L N W class) (q r k m g t y x a h zz i w set) (bound e c r2 k2 v n p1 x1 n2 w2 j2 b2 set))
			(str h2 " -> " ops " -> " h4 " -> zz = pr (elf_state q r k) mz -> foldVal zz (abp_go N q " d3 ") i w -> w = pr a h -> " guard " -> " conj)
			(let* ((hh (at 6 2)) (h2 (up 6)) (ops (at 6 1))
					(regs (fst (fst hh))) (cells (fst (snd (fst hh)))) (mem (snd (snd (fst hh)))) (img (snd hh))
					(prog (ap 'abp_progForget ops (snd h2) (fst h2) regs mem img (at 6 3) (at 6 4) (at 6 5)))
					(gf `(iand (iand ,cells ,mem) (Lsyl (!! abp_fgFacts v n e p1 x1) ,(at 6 6))))
					(elf `(Lmpd ,(ap '(!! abp_elfForget e c r2 k2) ops regs mem img (at 6 3) (at 6 4) (at 6 5))
						(Lsyl (!! abp_opElfW e c (!! abp_fgEnd r2 k2 p1 x1 n2 w2 j2 b2)) ,gf))))
				(exps 6 `(iand ,prog ,elf))))
		(theorem F abp_fgGo ((P L N W class) (q r k m g t y x a h set) (bound e c r2 k2 v n p1 x1 n2 w2 j2 b2 z1 i1 w1 set))
			(str h2 " -> " ops " -> " h4 " -> abp_goRun N q " d3 " (elf_state q r k) a h -> " guard " -> " conj)
			(let ((run (ap '(!! abp_fgRun e c r2 k2 v n p1 x1 n2 w2 j2 b2) (up 4) (at 4 1) (at 4 2)
					(fst (fst (at 4 3))) (snd (at 4 3)) (snd (fst (at 4 3))) (at 4 4))))
				(exps 2 (cases '(z1 i1 w1) `(exp ,run)))))
		(define (ls q d f)
			(str "E. d (pr j (pr t (pr (pAdd " q " " d ") d)) e. C /\\ paLT mz d) -> "
				"(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"A. a A. h (abp_goRun N " q " " d " (elf_state " q " r k) a h -> E. v E. n E. e (yb_op P L " f " g m v n e /\\ v = mz) -> "
				"~ run_ub (elf_step N) a /\\ abp_opElf N " q " " d " m a h e c (E. r2 E. k2 (c = elf_state (pAdd " q " " d ") r2 k2 /\\ "
				"abp_doEnd P L N W " f " g m k r2 k2))) -> "
				"abp_siteOk P L N W C (elf_state " q " r k) (yb_state m g (yb_do " f " j)) " q " " d))
		(theorem F abp_fgLsC ((P L N W C D F class) (r k m g j t set) (bound a h e c r2 k2 d v n set) (Q Q2 class))
			(str "Q = Q2 -> ((" (ls "Q" "D" "F") ") <-> (" (ls "Q2" "D" "F") "))")
			(proof (by congr)))
		# `abp_doSite` at `q`, through the natural `pThe (bSingle q)`, a set whatever `q` is
		(theorem F abp_fgLsQ ((P L N W C class) (r k m g j t y x q set) (bound a h e c r2 k2 d v n set))
			(str "pNat q -> " (ls "q" d3 fg))
			(let* ((hf `(xSetP (abpD_natSet ,(bkM-nat 2)) (xSetP (abpD_natSet ,(bkM-nat 2)) (xSetP xSetS xSetS))))
					(hq `(abpD_natSet (pAddNat (! pTheNat (bSingle q)) ,(bkM-nat 3))))
					(eq '(sylc (! pTheid (bSingle q) q x1) Lid (La1i (!! ax_gen y1 (La1i biid))))))
				`(mpbid (Lsyl (!! abp_fgLsC a h e c r2 k2 d v n) ,eq) (La1i (!! abp_doSite a h e c r2 k2 d v n ,hf ,hq)))))
		(theorem F pub abp_forgetSite ((P L N W C class) (q r k m g j t y x set) (bound d set))
			(str "E. d (pr j (pr t (pr (pAdd q " d3 ") d)) e. C /\\ paLT mz d) /\\ (" h2 ") -> " ops " -> " h4
				" -> abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_do " fg " j)) q " d3)
			(let* ((all `(!! iald a @ !! iald h ,(ap '(!! abp_fgGo e c r2 k2 v n p1 x1 n2 w2 j2 b2 z1 i1 w1)
						(snd (up 2)) (at 2 1) (at 2 2)))))
				(exps 2 `(Lmpd ,all (Lmpd ,(at 2 2) (Lmpd ,(fst (up 2))
					(Lsyl (!! abp_fgLsQ a h e c r2 k2 d v n) ,(fst (at 2 1)))))))))
		))
