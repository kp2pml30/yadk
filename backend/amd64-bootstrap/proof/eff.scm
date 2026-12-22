# The ops' code on the ELF, state by state: each step from a state of the op, and the result after its last
(define-library (backend amd64-bootstrap proof eff)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-bootstrap proof sym) F) backend/amd64-bootstrap/proof/sym:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/eff"))
		(import-unit F backend/amd64-bootstrap/proof/sym:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(theorem F pub abp_elfStep ((N V class) (p r k u set) (bound q r2 k2 set))
			#"elf_image k N = V -> (~ x_byte V p = x_escape \/ ~ a64_at V p u1 x_syscall) -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins V p r k q r2 k2 /\ elf_image k2 N = V))"
			# in the context of the 3 hypotheses and a disjunct, at depth 3
			(let* ((img (λ (c) `(Lsyl ,(up 3) ,c)))
					(ne1 `(mtd ,(at 3 3) (exp (mEqTrd (opsSym (Lsyl congr_x_byte (iand ,(img 'anl) ,same))) anr))))
					(ne2 `(mtd ,(at 3 3) (exp (mpbid (Lsyl congr_a64_at (iand ,(img 'anl) (iand ,same (iand ,same ,same)))) anr))))
					(b (at 4 4))
					(k `(iand ,(fst b) (iand (mpbid (Lsyl abp_insC2 (iand (iand ,(up 4) ,same) (iand ,same ,same))) ,(fst (snd b)))
						(mEqTrd ,(snd (snd b)) ,(up 4)))))
					(keep `(!! eximd q (!! eximd r2 (!! eximd k2 (exp ,k)))))
					(case (λ (lem ne) `(exp (Lmpd (sylc (!! ,lem q r2 k2) ,ne ,(at 3 2)) ,keep)))))
				`(exp @ exp @ Lmpd ,(at 2 1) @ eord ,(case 'abp_elfOne ne1) ,(case 'abp_elfIns ne2))))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(theorem F abp_cellValJ ((K G T Y U V X class) (y t v set))
			#"(yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K (abp_cell y) u8 v) -> v = V -> t = U -> y = Y -> yb_at G Y U V -> mem_raw_loadRel K (abp_cell Y) u8 X -> X = V"
			(let* ((ey (at 5 3)) (ev (at 5 1))
					(at-y `(mpbird (Lsyl congr_yb_at (iand ,same (iand ,ey (iand ,(at 5 2) ,ev)))) ,(at 5 4)))
					(lv (snd `(Lmpd ,at-y ,(up 5))))
					(lv2 `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand (Lsyl Taddeq2 (Lsyl Tmuleq2 ,ey)) (iand ,same ,ev)))) ,lv)))
				`(exp @ exp @ exp @ exp @ exp @ sylc abp_loadUniq ,(at 5 5) ,lv2)))
		(theorem F pub abp_cellVal ((K G T Y U V X class) (hy #"xSet Y") (hu #"xSet U") (hv #"xSet V"))
			#"abp_cells K G T -> yb_at G Y U V -> mem_raw_loadRel K (abp_cell Y) u8 X -> X = V"
			(with-dummies (y u t v)
				`(Lsyl ,(inst 'hy (inst 'hu (inst 'hv 'abp_cellValJ))) anr)))))
