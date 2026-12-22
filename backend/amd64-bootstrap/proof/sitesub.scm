# The site of `let x = sub y z` of 64 bits: the let's site at the ELF's facts of the code of a 64-bit sub
(define-library (backend amd64-bootstrap proof sitesub)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:)
		(prefix (only (backend amd64-bootstrap proof valsub) F) backend/amd64-bootstrap/proof/valsub:)
		(prefix (only (backend amd64-bootstrap proof opsub) F) backend/amd64-bootstrap/proof/opsub:)
		(prefix (only (backend amd64-bootstrap proof progsub) F) backend/amd64-bootstrap/proof/progsub:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sitesub"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(import-unit F backend/amd64-bootstrap/proof/valsub:F)
		(import-unit F backend/amd64-bootstrap/proof/opsub:F)
		(import-unit F backend/amd64-bootstrap/proof/progsub:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# F applied to the proofs A, then BS
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		(define bv-set '(xSetP abp_mzSet xSetS))
		(define d21 "(Tb1 (Tb0 (Tb1 u2)))")
		(define sub "(yb_sub y z)")
		(define bv "(yb_bv u40)")
		# `abp_letSite` at the code `Q` of `D` octets, the op `F` and the type `V`
		(define (ls q d f v)
			(str "(pNat x /\\ paLT x u1000) /\\ E. d (pr j (pr (yb_set t x " v ") (pr (pAdd " q " " d ") d)) e. C /\\ paLT mz d) -> "
				"(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"A. a A. h (abp_goRun N " q " " d " (elf_state " q " r k) a h -> E. v E. n E. e yb_op P L " f " g m v n e -> "
				"~ run_ub (elf_step N) a /\\ abp_opElf N " q " " d " m a h e c (E. r2 E. k2 (c = elf_state (pAdd " q " " d ") r2 k2 /\\ "
				"abp_letEnd P L N W " f " g m k x " v " r2 k2))) -> "
				"abp_siteOk P L N W C (elf_state " q " r k) (yb_state m g (yb_let x " f " j)) " q " " d))
		(theorem F abp_sub64LsC ((P L N W C D F V class) (r k m g x j t set) (bound a h e c r2 k2 d v n set) (Q Q2 class))
			(str "Q = Q2 -> ((" (ls "Q" "D" "F" "V") ") <-> (" (ls "Q2" "D" "F" "V") "))")
			(proof (by congr)))
		# `abp_letSite` at `q`, through the natural `pThe (bSingle q)`, a set whatever `q` is
		(theorem F abp_sub64LsQ ((P L N W C class) (r k m g x j t y z q set) (bound a h e c r2 k2 d v n set))
			(str "pNat q -> " (ls "q" d21 sub bv))
			(let* ((hf `(xSetP (abpD_natSet ,(bkM-nat 1)) (xSetP (abpD_natSet ,(bkM-nat 1)) (xSetP xSetS xSetS))))
					(hv `(xSetP abp_mzSet (abpD_natSet ,(bkM-nat 64))))
					(hq `(abpD_natSet (pAddNat (! pTheNat (bSingle q)) ,(bkM-nat 21))))
					(eq '(sylc (! pTheid (bSingle q) q x1) Lid (La1i (!! ax_gen y1 (La1i biid))))))
				`(mpbid (Lsyl (!! abp_sub64LsC a h e c r2 k2 d v n) ,eq) (La1i (!! abp_letSite a h e c r2 k2 d v n ,hf ,hv ,hq)))))
		(define fact #"(mem_raw_loadRel k (abp_cell y) u8 a1 /\ mem_raw_loadRel k (abp_cell z) u8 b1) /\ ((pNat y /\ paLT y u1000) /\ (pNat z /\ paLT z u1000))")
		# an outcome of the sub: the 2 names in their cells and below 4096
		(theorem F abp_sub64Ld ((P L class) (k g m t y z set) (bound v n e a1 b1 set))
			(str "abp_cells k g t -> E. v E. n E. e yb_op P L (yb_sub y z) g m v n e -> E. a1 E. b1 (" fact ")")
			(let* ((cell (λ (p) `(sylc (abp_cellOf xSetS ,bv-set xSetS) ,(up 2) ,p)))
					(body (at 2 2))
					(cy (cell (fst (snd (fst (snd body))))))
					(cz (cell (snd (snd (fst (snd body))))))
					(k `(iand (iand ,(snd cy) ,(snd cz)) (iand ,(snd (fst cy)) ,(snd (fst cz)))))
					(x `(!! eximd a1 @ !! eximd b1 @ Lcom12 @ !! eex s1 @ Lcom12 @ exp ,k)))
				(cases '(v n e) `(Lmpd ,(snd '(Lsyl (!! abp_opSubE w1 a1 b1 s1) anr)) (Lcom12 @ !! eex w1 @ Lcom12 ,x)))))
		# the outcome's value from the loads that the ELF's end has
		(theorem F abp_sub64Val ((P L class) (k g m t x y z k2 set) (bound a2 b2 s2 v n e s set))
			#"(abp_cells k g t /\ abp_ybMap t) /\ pr y (yb_bv u40) e. t -> E. a2 E. b2 E. s2 ((mem_raw_loadRel k (abp_cell y) u8 a2 /\ mem_raw_loadRel k (abp_cell z) u8 b2) /\ (mem_raw_loadRel k2 (abp_cell x) u8 s2 /\ (x_word s2 /\ a64_wrap (pAdd s2 b2) = a2))) -> A. v A. n A. e (yb_op P L (yb_sub y z) g m v n e -> (n = m /\ e = mz) /\ E. s (v = pr (yb_bv u40) s /\ mem_raw_loadRel k2 (abp_cell x) u8 s))"
			(cases '(a2 b2 s2) (ap '(!! abp_sub64Out v n e s) (up 1) (at 1 1))))
		# the end of the ELF within the sub as `abp_letEnd` asks
		(theorem F abp_sub64End ((P L N W Q class) (k g m t x y z c set) (bound r2 k2 a2 b2 s2 set))
			#"(abp_cells k g t /\ abp_ybMap t) /\ pr y (yb_bv u40) e. t -> E. r2 E. k2 (c = elf_state Q r2 k2 /\ ((abp_regs r2 /\ elf_image k2 N = W) /\ (abp_mem N k2 m /\ (abp_cellsBut k k2 x /\ E. a2 E. b2 E. s2 ((mem_raw_loadRel k (abp_cell y) u8 a2 /\ mem_raw_loadRel k (abp_cell z) u8 b2) /\ (mem_raw_loadRel k2 (abp_cell x) u8 s2 /\ (x_word s2 /\ a64_wrap (pAdd s2 b2) = a2))))))) -> E. r2 E. k2 (c = elf_state Q r2 k2 /\ abp_letEnd P L N W (yb_sub y z) g m k x (yb_bv u40) r2 k2)"
			(let ((b (snd (at 1 1))))
				(under '(r2 k2) `(iand ,(fst (at 1 1))
					(iand (iand ,(fst b) (iand ,(fst (snd b)) ,(fst (snd (snd b)))))
						(Lmpd ,(snd (snd (snd b))) (Lsyl (!! abp_sub64Val a2 b2 s2 v1 n1 e1 s1) ,(up 1))))))))
		(define h2 #"(abp_ybMap t /\ pr y (yb_bv u40) e. t) /\ (xSet W /\ (pNat N /\ ~ paLT u10000000 (pAdd u400000 N)))")
		(define h3 #"pNat q /\ (((abp_cGet W q /\ abp_kDisp W q (Tb1 u1) y) /\ (abp_cSub W (pAdd q (Tb1 (Tb1 u1))) /\ abp_kDisp W (pAdd q (Tb1 (Tb1 u1))) (Tb1 u1) z)) /\ (abp_cPut W (pAdd q (Tb0 (Tb1 (Tb1 u1)))) /\ abp_disp W (pAdd q (Tb0 (Tb1 (Tb1 u1)))) (Tb1 u1) x))")
		(define h4 #"(abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)) /\ elf_image k N = W")
		(define conj (str "~ run_ub (elf_step N) a /\\ abp_opElf N q " d21 " m a h e c (E. r2 E. k2 (c = elf_state (pAdd q " d21 ") r2 k2 /\\ abp_letEnd P L N W " sub " g m k x " bv " r2 k2))"))
		# the ELF's facts at a reached state, from the loads and bounds of an outcome
		(theorem F abp_sub64Run ((P L N W class) (q r k m g x t y z a h zz i w a1 b1 set) (bound e c r2 k2 set))
			(str h2 " -> " h3 " -> " h4 " -> zz = pr (elf_state q r k) mz -> foldVal zz (abp_go N q " d21 ") i w -> w = pr a h -> " fact " -> " conj)
			(let* ((o (at 6 1)) (bd (snd (at 6 6))) (hh (at 6 2)) (h2 (up 6))
					(ops `(iand ,(fst o) (iand (iand (iand ,(fst (fst (fst (snd o)))) (iand ,(snd (fst (fst (snd o)))) ,(fst bd)))
						(iand ,(fst (snd (fst (snd o)))) (iand ,(snd (snd (fst (snd o)))) ,(snd bd)))) ,(snd (snd o)))))
					(regs (fst (fst hh))) (cells (fst (snd (fst hh)))) (mem (snd (snd (fst hh)))) (img (snd hh))
					(prog (ap 'abp_progSub64 ops (snd (snd h2)) (fst (snd h2)) regs mem img (at 6 3) (at 6 4) (at 6 5)
						(fst (at 6 6))))
					(gf `(iand (iand ,cells ,(fst (fst h2))) ,(snd (fst h2))))
					(elf `(Lmpd ,(ap '(!! abp_elfSub64 e c r2 k2 a2 b2 s2) ops regs mem img (at 6 3) (at 6 4) (at 6 5))
						(Lsyl (!! abp_opElfW e c (!! abp_sub64End r2 k2 a2 b2 s2)) ,gf))))
				(exps 6 `(iand ,prog ,elf))))
		(theorem F abp_sub64Go ((P L N W class) (q r k m g x t y z a h set) (bound e c r2 k2 v n set))
			(str h2 " -> " h3 " -> " h4 " -> abp_goRun N q " d21 " (elf_state q r k) a h -> E. v E. n E. e yb_op P L " sub " g m v n e -> " conj)
			(let* ((run (ap '(!! abp_sub64Run e c r2 k2) (up 4) (at 4 1) (at 4 2) (fst (fst (at 4 3))) (snd (at 4 3))
						(snd (fst (at 4 3))) (at 4 4)))
					(ld `(Lsyl (!! abp_sub64Ld v n e a1 b1) ,(fst (snd (fst (at 3 2)))))))
				(exps 2 (cases '(z1 i1 w1) `(syld ,ld ,(cases '(a1 b1) run))))))
		(theorem F pub abp_sub64Site ((P L N W C class) (q r k m g x j t y z set) (bound d set))
			(str "((pNat x /\\ paLT x u1000) /\\ E. d (pr j (pr (yb_set t x (yb_bv u40)) (pr (pAdd q " d21 ") d)) e. C /\\ paLT mz d)) /\\ ("
				h2 ") -> " h3 " -> " h4 " -> abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x " sub " j)) q " d21)
			(let* ((all `(!! iald a @ !! iald h ,(ap '(!! abp_sub64Go e c r2 k2 v n) (snd (up 2)) (at 2 1) (at 2 2)))))
				(exps 2 `(Lmpd ,all (Lmpd ,(at 2 2) (Lmpd ,(fst (up 2))
					(Lsyl (!! abp_sub64LsQ a h e c r2 k2 d v n) ,(fst (at 2 1)))))))))))
