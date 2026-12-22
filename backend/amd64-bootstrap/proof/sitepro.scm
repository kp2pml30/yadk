# The site of the prologue: the ELF within its 2 moves, the bottom not stepping
(define-library (backend amd64-bootstrap proof sitepro)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:)
		(prefix (only (backend amd64-bootstrap proof oppro) F) backend/amd64-bootstrap/proof/oppro:)
		(prefix (only (backend amd64-bootstrap proof progpro) F) backend/amd64-bootstrap/proof/progpro:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sitepro"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(import-unit F backend/amd64-bootstrap/proof/oppro:F)
		(import-unit F backend/amd64-bootstrap/proof/progpro:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# a proof of the context lifted past `n` more
		(define (lift n p) (if (= n 0) p `(Lsyl ,(lift (- n 1) p) anl)))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		# CTX -> E. VS M -> Q by K at CTX /\ M, VS not in CTX or Q
		(define (cases vs k) `(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs)))
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		# The ELF and the bottom agree on a memory the bottom has as empty
		(theorem F abp_proAgree ((N class) (c b p r k j set))
			#"c = elf_state p r k -> b = yb_state mz mz j -> abp_mem N k mz -> abp_agree N c b"
			(let ((eqs `(iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6)))))))
				(with-dummies (p1 r1 k1 m1 g1 j1)
					`(exp @ exp @ xPut xSetS @ xPut xSetS @ xPut xSetS @ xPut abp_mzSet @ xPut abp_mzSet @ xPut xSetS @
						mpbird (Lsyl abp_letAgC ,eqs) ,(up 6)))))
		# A step that stays within the code: silent, the bottom where it is
		(theorem F abp_proWin ((P L N Q D class) (j b c e h set) (bound p r k u set))
			#"e = mz -> b = yb_state mz mz j -> abp_inWin N Q D mz c -> E. p E. r E. k ((c = elf_state p r k /\ (paLT Q p /\ paLT p (pAdd Q D))) /\ (e = mz /\ abp_agree N c b \/ (~ e = mz /\ h = mz) /\ E. u (pr b (pr e u) e. yb_step P L /\ abp_agree N c u)))"
			`(exp @ !! eximd p @ !! eximd r @ !! eximd k @ exp @
				iand (iand ,(fst 'anr) ,(fst (snd 'anr)))
					(orld @ iand (Lsyl anl anl)
						(Lmpd ,(snd (snd 'anr)) (Lmpd (Lsyl anr anl) (Lsyl abp_proAgree ,(fst 'anr)))))))
		(theorem F abp_proCells ((K class)) #"abp_cells K mz mz"
			'(!! ax_gen y @ !! ax_gen t @ !! ax_gen v @ !! eex x @ Lsyl (absurd mNoBits) anr))
		# `xPut` with the set known in the context
		(theorem F abp_proPut ((G wff) (bound x set) (A class) (P (wff x)) (ha #"G -> xSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd ha @ !! eximd x @ exp h))
		# The ELF leaves the code at the start of the next, the bottom where it was
		(theorem F abp_proFin ((P L N W C class) (q j b c e set) (bound d r2 k2 u q2 d2 set))
			#"pNat q -> e = mz -> b = yb_state mz mz j -> E. d (pr j (pr mz (pr (pAdd q (Tb0 (Tb1 u2))) d)) e. C /\ paLT mz d) -> E. r2 E. k2 (c = elf_state (pAdd q (Tb0 (Tb1 u2))) r2 k2 /\ ((abp_regs r2 /\ elf_image k2 N = W) /\ abp_mem N k2 mz)) -> E. u ((e = mz /\ u = b \/ pr b (pr e u) e. yb_step P L) /\ (c = mz /\ u = mz \/ E. q2 E. d2 abp_at N W C c u q2 d2))"
			(let* ((pq (up 4)) (he (snd (up 3))) (hb (snd (up 2))) (hc0 (snd (up 1)))
					(hc (fst 'anr)) (hrg (fst (fst (snd 'anr)))) (himg (snd (fst (snd 'anr)))) (hmem (snd (snd 'anr)))
					(hq `(Lsyl abpD_natSet (Lmpd (La1i ,(bkM-nat 10)) (Lsyl pAddNat ,pq))))
					(ueq `(mEqTrd ,(lift 2 'anr) ,(lift 3 hb)))
					(base `(Lmpd ,(lift 3 hmem) (Lmpd (La1i abp_proCells) (Lmpd ,(lift 3 hrg) (Lmpd ,(lift 3 hc0)
						(Lsyl (abp_atI xSetS xSetS abp_mzSet abp_mzSet xSetS abp_mzSet) ,(lift 3 himg)))))))
					(at* `(mpbird (Lsyl abp_letAtC (iand (iand ,(lift 3 hc) ,ueq) (iand ,(lift 1 'anr) anr))) ,base)))
				(exps 2 (cases '(d) (cases '(r2 k2)
					`(!! xPut u xSetS @ iand (orld (iand ,(lift 1 he) anr))
						(orrd @ !! abp_proPut q2 ,(lift 1 hq) @ !! xPut d2 xSetS ,at*)))))))
		(theorem F pub abp_proSite ((P L N W C class) (q r k j set) (bound d set))
			#"E. d (pr j (pr mz (pr (pAdd q (Tb0 (Tb1 u2))) d)) e. C /\ paLT mz d) /\ xSet W -> (pNat q /\ abp_kPro W q) /\ (abp_mem N k mz /\ elf_image k N = W) -> abp_siteOk P L N W C (elf_state q r k) (yb_state mz mz j) q (Tb0 (Tb1 u2))"
			(let* ((c0 (up 1)) (h12 (fst c0)) (h1 (fst h12)) (h2 (snd h12))
					(ent (fst h1)) (xw (snd h1))
					(pk (fst h2)) (mem (fst (snd h2))) (img (snd (snd h2))) (pnq (fst pk))
					(xx (snd c0)) (ba (snd (fst xx)))
					(zeq (fst (fst 'anr))) (weq (snd (fst 'anr))) (fold (snd 'anr))
					(opelf (app '(!! abp_elfPro e c r2 k2) pk mem img zeq fold weq))
					(nr (app 'abp_progPro pk xw img zeq fold weq))
					(beq `(sylc (!! abp_letB0 e) (Lsyl abp_letElfH ,opelf) ,ba))
					(facts `(iand (iand ,ent ,beq) ,pnq))
					# the context of `each`: ((((Cent /\ b = B) /\ pNat q) /\ the ELF's) /\ its step
					(cb (snd (up 2))) (cent (fst (fst (up 2)))) (bq (snd (fst (up 2))))
					(oe `(Lmpd anr ,(snd (up 1))))
					(win `(orld ,(app '(!! abp_proWin p1 r1 k1 u1) (lift 1 (fst oe)) (lift 1 bq) 'anr)))
					(end `(orrd ,(app '(!! abp_proFin d r2 k2 u1 q21 d21) (lift 1 cb) (lift 1 (fst oe)) (lift 1 bq) (lift 1 cent) 'anr)))
					(each `(!! alimd e @ !! alimd c @ exp @ exp @ Lmpd ,(snd oe) @ eord (exp ,win) (exp ,end)))
					(k1 `(orrd (iand ,nr (Lmpd (Lsyl abp_letElfS ,opelf) (Lsyl ,each ,facts))))))
				`(exp (!! iald a (!! iald h (!! iald b (exp ,(drop (fst (fst 'anr)) '(z1 i1 w1) k1))))))))
	))
