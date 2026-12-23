# The process at an instruction between a register and a cell
(define-library (backend amd64-baseline proof cellop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (bootstrap sx lib context) mp*)
		(prefix (only (backend amd64-bootstrap proof ea) F) backend/amd64-bootstrap/proof/ea:)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:)
		(prefix (only (backend amd64-baseline proof regop) F) backend/amd64-baseline/proof/regop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/cellop"))
		(import-unit F backend/amd64-bootstrap/proof/ea:F)
		(import-unit F backend/amd64-bootstrap/proof/mem:F)
		(import-unit F backend/amd64-baseline/proof/regop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (flip p) `(Lsyl Teqcom ,p))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))

		(def F abl_rcAt ((V P O J A class)) wff
			#"(a64_at V P u1 O /\ cpu_two V P u2 mz J cpu_rsp) /\ ((a64_at V P (Tb1 u1) cpu_x25 /\ (cpu_four V P u4 /\ cpu_d4 V P u4 = A)) /\ (paLT A u80000000 /\ (pNat O /\ (pNat J /\ pNat A))))")
		(define d4 (pth 'anr 'anl 'anr 'anr))
		(define d4-lt `(mpbird (Lsyl word_ltCongL ,d4) ,(pth 'anr 'anr 'anl)))
		(theorem F pub abl_rcIs ((V P O J A class)) #"abl_rcAt V P O J A -> cpu_cellAt V P O J A"
			`(iand anl (iand ,(pth 'anr 'anl 'anl) (orrd (iand ,same (iand ,(pth 'anr 'anl 'anr 'anl) (orld (iand ,d4-lt ,(flip d4)))))))))
		(theorem F pub abl_rcOnly ((V P O J A C D B class)) #"abl_rcAt V P O J A /\ cpu_cellAt V P C D B -> (C = O /\ D = J) /\ B = A"
			`(iand
				(iand (mEqTrd ,(flip (pth 'anr 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anl 'anr))
					,(fst `(Lsyl (ax_mp pZeroNat abl_twoOne) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anl 'anl 'anr)))))
				(mEqTrd ,(mp* 'abp_sxPos `(Lsyl ,d4-lt anl) (snd (mp* 'abp_imm4 same (pth 'anr 'anr 'anr)))) (Lsyl ,d4 anl))))

		# the store's opcode is not one of `cpu_quadOp`
		(theorem F abl_storeNo ((O class)) #"O = cpu_x89 -> ~ abl_quad O"
			(let ((no (λ (v) `(mtbird Teqeq1 (La1i ,(bkM-ne 137 v))))) (nor (λ (p q) `(mpbird (La1i notor) (iand ,p ,q)))))
				(nor (nor (no 139) (no 3)) (nor (no 43) (nor (no 35) (nor (no 11) (no 59)))))))
		(theorem F abl_opQuad ((R S O J X class)) #"cpu_quadOp R S O J X -> abl_quad O"
			(with-dummies (y f) '(orim (orim anl anl) (orim anl (orim anl (orim anl anl))))))
		(theorem F abl_loadQuad ((K A R S O J class) (bound x set)) #"E. x (mem_raw_loadRel K A u8 x /\ cpu_quadOp R S O J x) -> abl_quad O"
			'(!! eex x (Lsyl abl_opQuad anr)))
		(theorem F abl_loadIs ((K R S O J A Y C D B class) (bound x set))
			#"((C = O /\ D = J) /\ B = A) /\ mem_raw_loadRel K A u8 Y -> E. x (mem_raw_loadRel K B u8 x /\ cpu_quadOp R S C D x) -> cpu_quadOp R S O J Y"
			`(Lcom12 (!! eex x (Lcom12 (exp (mpbid ,(cg 'congr_cpu_quadOp same same (pth 'anl 'anl 'anl 'anl) (pth 'anl 'anl 'anl 'anr)
					(mp* 'abp_loadUniq `(mpbid ,(cg 'congr_mem_raw_loadRel same (pth 'anl 'anl 'anr) same same) ,(pth 'anr 'anl)) (pth 'anl 'anr)))
				,(pth 'anr 'anr)))))))

		(define at-nat '(Lsyl anr hw))
		(define next `(sylc pAddNat ,at-nat (La1i ,(bkM-nat 8))))
		# the numbers O, J and A from the `abl_rcAt` at P, and `cpu_cellAt` of o, j and a, the last 3 of D names, equal to them
		(define (num rc . path) `(Lsyl ,(apply pth (append '(anr anr anr) path)) ,rc))
		(define (cell-at rc d) `(mpbird ,(cg 'congr_cpu_cellAt same same (at d (- d 2)) (at d (- d 1)) (at d d)) (Lsyl abl_rcIs ,rc)))
		(theorem F pub abl_goLoad ((G wff) (N X W O J A Y class) (p r k set) (bound s s3 set)
				(hw #"G -> abl_atCode N W p k") (hc #"G -> abl_rcAt W p O J A /\ abl_quad O") (hy #"G -> xSet Y /\ mem_raw_loadRel k A u8 Y")
				(hs #"G -> E. s3 cpu_quadOp r s3 O J Y") (hx #"G /\ cpu_quadOp r s O J Y -> abl_go N X (pAdd p u8) s k"))
			#"G -> abl_go N X p r k"
			(let* ((rc (λ (d) `(Lsyl (Lsyl anl hc) ,(up d))))
					# G /\ regCell /\ the form's names: the load, then the store, which no op of `cpu_quadOp` is
					(only `(Lsyl abl_rcOnly (iand ,(rc 2) ,(pth 'anr 'anl)))))
				(with-dummies (y)
				`(!! abl_goKeep q s m q2 s2 m2 s3 hw ,next hs
					(orld (orld (orld (orrd ,(put 'o (num (rc 1) 'anl) (put 'j (num (rc 2) 'anr 'anl) (put 'a (num (rc 3) 'anr 'anr)
						`(iand ,(cell-at (rc 4) 3) (iand ,same (orld (iand
							(!! abl_put x (Lsyl (Lsyl anl hy) ,(up 4)) (iand
								(mpbird ,(cg 'congr_mem_raw_loadRel same (at 4 3) same (at 4 4)) (Lsyl (Lsyl anr hy) ,(up 5)))
								(mpbird ,(cg 'congr_cpu_quadOp same same (at 4 1) (at 4 2) (at 4 4)) (Lsyl anr ,(up 4)))))
							,same)))))))))))
					,(cases-ex '(Lmpd anr (Lsyl abl_regCellOf (Lsyl (iand (Lsyl anl (Lsyl anl hc)) (Lsyl anr hc)) anl))) '(o j a)
						`(Lmpd ,(pth 'anr 'anr 'anr) (eord
							(exp (iand (iand ,(pth 'anl 'anr 'anr 'anl) ,(pth 'anr 'anr))
								(Lmpd ,(pth 'anr 'anl) (Lsyl abl_loadIs (iand (Lsyl ,only anl) (Lsyl (Lsyl anr hy) ,(up 3)))))))
							(exp (sylc absurd (Lsyl abl_storeNo (mEqTrd ,(flip `(Lsyl ,(fst (fst only)) anl)) ,(pth 'anr 'anl)))
								(Lsyl (Lsyl anr hc) ,(up 3)))))))
					hx))))
		(theorem F pub abl_goStore ((G wff) (N X W J A class) (p r k set) (bound m m3 set)
				(hw #"G -> abl_atCode N W p k") (hc #"G -> abl_rcAt W p cpu_x89 J A")
				(hs #"G -> E. m3 (mem_raw_storeRel k A u8 (x_reg r J) m3 /\ elf_image m3 N = W)")
				(hx #"G /\ (mem_raw_storeRel k A u8 (x_reg r J) m /\ elf_image m N = W) -> abl_go N X (pAdd p u8) r m"))
			#"G -> abl_go N X p r k"
			(let* ((rc (λ (d) `(Lsyl hc ,(up d))))
					(only `(Lsyl abl_rcOnly (iand ,(rc 2) ,(pth 'anr 'anl))))
					# G /\ m3 /\ the successor /\ the names of the form
					(st (λ (d k) `(Lsyl anr ,(at d k)))))
				(with-dummies (y z)
				`(!! abl_goStep q s m q2 s2 m2 (Lsyl ,(pth 'anl 'anl) hw) (Lsyl ,(pth 'anl 'anr) hw)
					,(cases-ex 'hs '(m3) `(!! abl_put q2 (Lsyl (Lsyl abl_natSet ,next) anl) (!! abl_put s2 (La1i xSetS) (!! abl_put m2 (La1i xSetS)
						(iand
							(orld (orld (orld (orrd ,(put 'o (num (rc 4) 'anl) (put 'j (num (rc 5) 'anr 'anl) (put 'a (num (rc 6) 'anr 'anr)
								`(iand ,(cell-at (rc 7) 6) (iand ,(at 6 1) (orrd (iand ,(at 6 4) (iand
									(mpbird ,(cg 'congr_mem_raw_storeRel same (at 6 6) same (cg 'congr_x_reg same (at 6 5)) (at 6 3)) (Lsyl anl ,(at 6 0)))
									,(at 6 2)))))))))))))
							(mEqTrd ,(cg 'congr_bytes_slice (at 3 3) same same) (Lsyl anr ,(at 3 0))))))))
					(Lmpd (Lmpd ,(pth 'anr 'anl) (Lsyl abl_cellRegOf (Lsyl (Lsyl anl hc) anl)))
						(Lcom12 ,(binds 'eex '(o j a) `(Lcom12 (exp (Lmpd ,(pth 'anr 'anr 'anr) (eord
							(exp (sylc absurd (Lsyl abl_storeNo (Lsyl ,(fst (fst only)) anl)) (Lsyl abl_loadQuad ,(pth 'anr 'anl))))
							(exp (mpbird ,(cg 'abl_goEq (pth 'anl 'anr 'anr 'anl) (pth 'anr 'anr 'anr) same)
								(Lsyl hx (iand ,(up 3) (iand
									(mpbid ,(cg 'congr_mem_raw_storeRel same `(Lsyl ,(snd only) anl) same (cg 'congr_x_reg same `(Lsyl ,(snd (fst only)) anl)) same)
										,(pth 'anr 'anr 'anl))
									,(pth 'anl 'anl 'anr 'anr)))))))))))))))))))
