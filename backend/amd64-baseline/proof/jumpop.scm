# The jumps at the end of a block
(define-library (backend amd64-baseline proof jumpop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-cl1)
		(only (bootstrap sx lib context) mp*)
		(prefix (only (backend amd64-baseline proof doesconst) F) backend/amd64-baseline/proof/doesconst:)
		(prefix (only (backend amd64-baseline proof jumpar) F) backend/amd64-baseline/proof/jumpar:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/jumpop"))
		(import-unit F backend/amd64-baseline/proof/doesconst:F)
		(import-unit F backend/amd64-baseline/proof/jumpar:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define set3 '(xSetP xSetS (xSetP xSetS xSetS)))

		(def F abl_jumps ((N V P R K T class) (dummy q s m set)) wff
			#"(xSet V /\ elf_image K N = V) /\ ((cpu_reg V P R K T R K /\ cpu_reg V P R (elf_data K N) T R (elf_data K N)) /\ A. q A. s A. m (cpu_reg V P R K q s m -> q = T /\ (s = R /\ m = K)))")
		(theorem F abl_jumpsE ((N V P R K T class)) #"abl_jumps N V P R K T -> (xSet V /\ elf_image K N = V) /\ (cpu_reg V P R K T R K /\ cpu_reg V P R (elf_data K N) T R (elf_data K N))"
			(with-dummies (q s m) '(anim2 anl)))
		(theorem F abl_jumpsTo ((N V P R K T class) (bound q s m set))
			#"abl_jumps N V P R K T -> cpu_reg V P R K q s m -> q = T /\ (s = R /\ m = K)"
			`(Lsyl (Lsyl (!! eal m) (Lsyl (!! eal s) (!! eal q))) ,(pth 'anr 'anr)))
		(theorem F pub abl_jumpsHas ((N V T class) (p r k set) (bound w set))
			#"abl_jumps N V p r k T /\ xSet T -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lmpd
				(!! abl_put q anr (!! abl_put s (La1i xSetS) (!! abl_put d (La1i abp_dataSet)
					(mpbird ,(cg 'congr_cpu_reg same same same same (at 3 1) (at 3 2) (at 3 3)) (Lsyl ,(pth 'abl_jumpsE 'anr 'anr) (Lsyl anl ,(up 3)))))))
				(Lsyl (!! abl_newHas q s d w) (Lsyl (Lsyl anl abl_jumpsE) anl))))
		(theorem F pub abl_jumpsStep ((N V T class) (p r k e c set))
			#"abl_jumps N V p r k T -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> e = mz /\ c = elf_state T r k"
			(let* ((code '(Lsyl abl_jumpsE (Lsyl anl anl)))
					(only `(Lmpd (mpbird (Lsyl ylElL (Lsyl congr_pr (iand ,same anr))) (Lsyl anr anl))
						(Lsyl (!! abl_newOnly q s m) (iand (Lsyl ,(pth 'anl 'anr) ,code) ,(fst (snd code))))))
					(inj `(xInjD xSetS xSetS (xSetN pZeroNat) ,set3 (mEqTrd (opsSym (Lsyl anr anl)) ,(pth 'anr 'anl))))
					(to `(Lmpd ,(pth 'anr 'anr 'anl) (Lsyl (!! abl_jumpsTo q s m) ,(pth 'anl 'anl 'anl)))))
				`(exp (!! opsUse u (La1i (xSetP xSetS xSetS)) (Lmpd ,only (Lcom12 ,(binds 'eex '(q s m) `(Lcom12 (exp
					(iand ,(fst inj) (mEqTrd ,(snd inj) ,(cg 'congr_pr (fst to) (cg 'congr_pr (fst (snd to)) (snd (snd to)))))))))))))))

		(theorem F abl_jmpIn ((V P R K N S K2 class)) #"cpu_jmp V P R K N S K2 -> cpu_reg V P R K N S K2" '(orld (orld (orrd (orrd (orrd Lid))))))
		# with the code in memory and without it
		(define (both form) (let ((jmp `(Lsyl abl_jmpIn (iand (iand ,same ,same) ,form)))) `(iand ,jmp ,jmp)))
		(define (only-by to) `(!! iald q (!! iald s (!! iald m (exp ,to)))))
		# the clash of octets 0 with value A by PA and B by PB
		(define (clash a pa b pb) (bkM-cl1 a 1 `(bkM_rgC ,(bkM-nat a) ,pa) b `(bkM_rgC ,(bkM-nat b) ,pb)))
		(define rel #"((pNat (pAdd P (Tb1 u2)) /\ pNat T) /\ (pNat (cpu_d4 V P u1) /\ pNat C)) /\ ((paLT (pAdd P (Tb1 u2)) u80000000 /\ paLT T u80000000) /\ pAdd (pAdd (cpu_d4 V P u1) (pMul u100000000 C)) (pAdd P (Tb1 u2)) = pAdd T u100000000)")
		(theorem F abl_immTo ((V P T C N class) (bound d set))
			(string-append rel #" -> E. d (cpu_imm V P u1 u4 d /\ N = a64_wrap (pAdd (pAdd P (Tb1 u2)) d)) -> N = T")
			`(Lcom12 (!! eex d (Lcom12 (exp (mEqTrd ,(pth 'anr 'anr) (Lsyl abl_relTo (iand anl
				(Lsyl anr (Lmpd ,(pth 'anr 'anl) (La1i (ax_mp mEqId abp_imm4))))))))))))
		(theorem F pub abl_jumpsRel ((N V P R K T C class))
			(string-append #"((xSet V /\ elf_image K N = V) /\ (a64_at V P mz cpu_xE9 /\ cpu_four V P u1)) /\ (" rel ") -> abl_jumps N V P R K T")
			(let* ((at (pth 'anl 'anr 'anl)) (four (pth 'anl 'anr 'anr)) (h (λ (p) `(Lsyl ,p anl)))
					(go `(Lmpd (Lsyl (!! abl_relEx d) anr) (!! eximd d (exp (iand (orrd (iand ,same (iand ,(h four) ,(pth 'anr 'anl)))) (opsSym ,(pth 'anr 'anr)))))))
					(j `(Lmpd anr (Lsyl abl_jumpOf ,(h at))))
					(to `(Lmpd ,(pth 'anr 'anr) (Lsyl (!! abl_immTo d) ,(pth 'anl 'anl 'anr)))))
				(with-dummies (d2) `(iand ,(pth 'anl 'anl) (iand ,(both `(orld (iand ,at ,go)))
					,(only-by `(Lmpd (Lsyl anr ,j) (eord (exp (iand ,to (Lsyl (Lsyl anl ,j) anl)))
						(exp ,(clash 233 `(Lsyl ,at ,(pth 'anl 'anl)) 255 (pth 'anr 'anl 'anl)))))))))))
		(theorem F pub abl_jumpsReg ((N V P R K class))
			#"(xSet V /\ elf_image K N = V) /\ (a64_at V P mz cpu_xFF /\ a64_at V P u1 cpu_xE1) -> abl_jumps N V P R K (x_reg R x_rcx)"
			(let* ((at (pth 'anr 'anl)) (j `(Lmpd anr (Lsyl abl_jumpRegOf (Lsyl ,at anl)))))
				(with-dummies (d d2 d3 d4) `(iand anl (iand ,(both `(orrd (iand anr ,same)))
					,(only-by `(Lmpd (Lsyl anr ,j) (eord (exp ,(clash 233 (pth 'anr 'anl) 255 `(Lsyl ,at ,(pth 'anl 'anl))))
						(exp (iand ,(pth 'anr 'anr) (Lsyl (Lsyl anl ,j) anl)))))))))))))
