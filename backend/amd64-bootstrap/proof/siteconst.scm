# The site of `let x = const w c`: the let's site at the ELF's facts of the code of a constant
(define-library (backend amd64-bootstrap proof siteconst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof siteadd) F) backend/amd64-bootstrap/proof/siteadd:)
		(prefix (only (backend amd64-bootstrap proof valconst) F) backend/amd64-bootstrap/proof/valconst:)
		(prefix (only (backend amd64-bootstrap proof opconst) F) backend/amd64-bootstrap/proof/opconst:)
		(prefix (only (backend amd64-bootstrap proof progconst) F) backend/amd64-bootstrap/proof/progconst:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/siteconst"))
		(import-unit F backend/amd64-bootstrap/proof/siteadd:F)
		(import-unit F backend/amd64-bootstrap/proof/valconst:F)
		(import-unit F backend/amd64-bootstrap/proof/opconst:F)
		(import-unit F backend/amd64-bootstrap/proof/progconst:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (str . xs) (fold string-append "" xs))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		# CTX -> E. VS M -> E. VS Q by K at CTX /\ M
		(define (under vs k) (foldr (λ (v e) `(!! eximd ,v ,e)) `(exp ,k) vs))
		# F applied to the proofs A, then BS
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		(define d17 "(Tb1 u8)")
		(define const "(yb_const w c)")
		(define bv "(yb_bv w)")
		# `abp_letSite` at the code `Q` of `D` octets, the op `F` and the type `V`
		(define (ls q d f v)
			(str "(pNat x /\\ paLT x u1000) /\\ E. d (pr j (pr (yb_set t x " v ") (pr (pAdd " q " " d ") d)) e. C /\\ paLT mz d) -> "
				"(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m)) /\\ elf_image k N = W -> "
				"A. a A. h (abp_goRun N " q " " d " (elf_state " q " r k) a h -> E. v E. n E. e yb_op P L " f " g m v n e -> "
				"~ run_ub (elf_step N) a /\\ abp_opElf N " q " " d " m a h e c2 (E. r2 E. k2 (c2 = elf_state (pAdd " q " " d ") r2 k2 /\\ "
				"abp_letEnd P L N W " f " g m k x " v " r2 k2))) -> "
				"abp_siteOk P L N W C (elf_state " q " r k) (yb_state m g (yb_let x " f " j)) " q " " d))
		# `abp_letSite` at `q`, through the natural `pThe (bSingle q)`, a set whatever `q` is
		(theorem F abp_constLsQ ((P L N W C class) (r k m g x j t w c q set) (bound a h e c2 r2 k2 d v n set))
			(str "pNat q -> " (ls "q" d17 const bv))
			(let* ((hf '(xSetP abp_mzSet (xSetP abp_mzSet (xSetP xSetS xSetS))))
					(hv '(xSetP abp_mzSet xSetS))
					(hq `(abpD_natSet (pAddNat (! pTheNat (bSingle q)) ,(bkM-nat 17))))
					(eq '(sylc (! pTheid (bSingle q) q x1) Lid (La1i (!! ax_gen y1 (La1i biid))))))
				`(mpbid (Lsyl (!! abp_add64LsC a h e c2 r2 k2 d v n) ,eq) (La1i (!! abp_letSite a h e c2 r2 k2 d v n ,hf ,hv ,hq)))))
		(define hx #"pNat x /\ paLT x u1000")
		(define h2 #"xSet W /\ (pNat N /\ ~ paLT u10000000 (pAdd u400000 N))")
		(define h3 #"pNat q /\ (abp_kMovI W q c /\ abp_kPut W (pAdd q (Tb0 (Tb1 u2))) x)")
		(define h4 #"(abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)) /\ elf_image k N = W")
		(define conj (str "~ run_ub (elf_step N) a /\\ abp_opElf N q " d17 " m a h e c2 (E. r2 E. k2 (c2 = elf_state (pAdd q " d17 ") r2 k2 /\\ abp_letEnd P L N W " const " g m k x " bv " r2 k2))"))
		# the end of the ELF within the constant as `abp_letEnd` asks
		(theorem F abp_constEnd ((P L N W Q class) (k g m x w c q ce set) (bound r2 k2 set))
			#"x_imm W q = c -> E. r2 E. k2 (ce = elf_state Q r2 k2 /\ ((abp_regs r2 /\ elf_image k2 N = W) /\ (abp_mem N k2 m /\ (abp_cellsBut k k2 x /\ mem_raw_loadRel k2 (abp_cell x) u8 (x_imm W q))))) -> E. r2 E. k2 (ce = elf_state Q r2 k2 /\ abp_letEnd P L N W (yb_const w c) g m k x (yb_bv w) r2 k2)"
			(let* ((b (snd (at 1 1)))
					(ld `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,same (iand ,same ,(up 1))))) ,(snd (snd (snd b))))))
				(under '(r2 k2) `(iand ,(fst (at 1 1))
					(iand (iand ,(fst b) (iand ,(fst (snd b)) ,(fst (snd (snd b))))) (Lsyl (!! abp_constOut v1 n1 e1 s1) ,ld))))))
		# the ELF's facts at a reached state
		(theorem F abp_constRun ((P L N W class) (q r k m g x t w c a h zz i w2 set) (bound e c2 r2 k2 set))
			(str hx " -> " h2 " -> " h3 " -> " h4 " -> zz = pr (elf_state q r k) mz -> foldVal zz (abp_go N q " d17 ") i w2 -> w2 = pr a h -> " conj)
			(let* ((o (at 6 2)) (km (fst (snd o))) (kp (snd (snd o))) (hh (at 6 3)) (g2 (at 6 1))
					(ops `(iand ,(fst o) (iand (iand ,(fst km) ,(fst (snd km))) (iand ,(fst kp) (iand ,(snd kp) ,(up 6))))))
					(regs (fst (fst hh))) (mem (snd (snd (fst hh)))) (img (snd hh))
					(prog (ap 'abp_progConst ops (snd g2) (fst g2) regs mem img (at 6 4) (at 6 5) (at 6 6)))
					(elf `(Lmpd ,(ap 'abp_elfConst ops regs mem img (at 6 4) (at 6 5) (at 6 6))
						(Lsyl (!! abp_opElfW e c2 (!! abp_constEnd r2 k2)) ,(snd (snd km))))))
				(exps 6 `(iand ,prog ,elf))))
		(theorem F abp_constGo ((P L N W class) (q r k m g x t w c a h set) (bound e c2 r2 k2 v n set))
			(str hx " -> " h2 " -> " h3 " -> " h4 " -> abp_goRun N q " d17 " (elf_state q r k) a h -> E. v E. n E. e yb_op P L " const " g m v n e -> " conj)
			(let ((run (ap '(!! abp_constRun e c2 r2 k2) (up 4) (at 4 1) (at 4 2) (at 4 3) (fst (fst (at 4 4))) (snd (at 4 4))
						(snd (fst (at 4 4))))))
				(exps 3 (cases '(z1 i1 w1) `(Lsyl ax_1 ,run)))))
		(theorem F pub abp_constSite ((P L N W C class) (q r k m g x j t w c set) (bound d set))
			(str "(" hx " /\\ E. d (pr j (pr (yb_set t x " bv ") (pr (pAdd q " d17 ") d)) e. C /\\ paLT mz d)) /\\ (" h2 ") -> " h3 " -> " h4 " -> abp_siteOk P L N W C (elf_state q r k) (yb_state m g (yb_let x " const " j)) q " d17)
			(let* ((all `(!! iald a @ !! iald h ,(ap '(!! abp_constGo e c2 r2 k2 v n) (fst (fst (up 2))) (snd (up 2)) (at 2 1) (at 2 2)))))
				(exps 2 `(Lmpd ,all (Lmpd ,(at 2 2) (Lmpd ,(fst (up 2))
					(Lsyl (!! abp_constLsQ a h e c2 r2 k2 d v n) ,(fst (at 2 1)))))))))))
