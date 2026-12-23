# The process at an instruction of `cpu_ins`: the old relation has a step there, so its steps are all there are
(define-library (backend amd64-baseline proof goins)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof prog) F) backend/amd64-bootstrap/proof/prog:)
		(prefix (only (backend amd64-baseline proof goes) F) backend/amd64-baseline/proof/goes:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/goins"))
		(import-unit F backend/amd64-baseline/proof/goes:F)
		(import-unit F backend/amd64-bootstrap/proof/prog:F)
		(define F (congr-lemmas F '((cpu_ins 7 #t))))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define set2 '(xSetP xSetS xSetS))
		(define set3 `(xSetP xSetS ,set2))
		(define set0 '(xSetN pZeroNat))

		(theorem F abl_insHas ((N V class) (a p r k set) (bound w q s m set))
			#"(xSet V /\ elf_image k N = V) /\ a = elf_state p r k -> E. q E. s E. m (cpu_ins V p r k q s m /\ elf_image m N = V) -> E. w pr a w e. elf_step N"
			`(Lcom12 ,(binds 'eex '(q s m) `(Lcom12 (exp (!! xPut w (xSetP ,set0 ,set3) (mpbird (Lsyl abl_elL (Lsyl congr_pr (iand ,(pth 'anl 'anl 'anr) anr)))
				(Lsyl (Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lmpd ,(pth 'anl 'anl 'anr) (Lsyl abp_elfGo ,(pth 'anl 'anl 'anl))))) anl))))))))
		(theorem F abl_insBack ((N V class) (a p r k e d set) (bound w q s m set))
			#"((elf_image k N = V /\ (~ x_byte V p = x_escape \/ ~ a64_at V p u1 x_syscall)) /\ a = elf_state p r k) /\ (E. w pr a w e. elf_step N /\ pr a (pr e d) e. elf_regStep N) -> E. q E. s E. m ((e = mz /\ d = elf_state q s m) /\ (cpu_ins V p r k q s m /\ elf_image m N = V))"
			`(!! opsUse u (La1i ,set2) (Lmpd
				(Lmpd (mpbid (Lsyl abl_elL (Lsyl congr_pr (iand ,(pth 'anl 'anl 'anr) (opsSym anr))))
						(sylc (!! abl_only w ,set2) ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr)))
					(sylc (!! abp_elfStep q s m) ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anl 'anr)))
				,(binds 'eximd '(q s m) `(exp (iand (xInjD xSetS xSetS ,set0 ,set3 (mEqTrd (opsSym ,(pth 'anl 'anr)) ,(pth 'anr 'anl))) ,(pth 'anr 'anr)))))))
		(theorem F pub abl_goIns ((G wff) (N X V class) (p r k set) (bound q s m q2 s2 m2 set) (hv #"G -> xSet V") (hi #"G -> elf_image k N = V")
				(hn #"G -> ~ x_byte V p = x_escape \/ ~ a64_at V p u1 x_syscall")
				(hs #"G -> E. q2 E. s2 E. m2 (cpu_ins V p r k q2 s2 m2 /\ elf_image m2 N = V)")
				(hx #"G /\ (cpu_ins V p r k q s m /\ elf_image m N = V) -> abl_go N X q s m"))
			#"G -> abl_go N X p r k"
			(let ((old '(Lmpd (Lsyl hs anl) (Lsyl (!! abl_insHas w q2 s2 m2) (iand (iand (Lsyl hv anl) (Lsyl hi anl)) anr)))))
				`(!! iald a (exp (!! abl_sureStep w e d
					(Lsyl (!! eximi w abl_more) ,old)
					(Lmpd (Lsyl (!! abl_insBack w q s m) (iand (iand (iand (Lsyl hi ,(pth 'anl 'anl)) (Lsyl hn ,(pth 'anl 'anl))) ,(pth 'anl 'anr)) (iand (Lsyl ,old anl) anr)))
						(Lcom12 ,(binds 'eex '(q s m) `(Lcom12 (exp (iand ,(pth 'anr 'anl 'anl)
							(Lsyl (!! abl_goAt d) (iand ,(pth 'anr 'anl 'anr) (Lsyl hx (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anr))))))))))))))))))
