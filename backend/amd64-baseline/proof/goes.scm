# The process at an instruction of `cpu_reg`: its steps are those of `cpu_reg`, and where they lead
(define-library (backend amd64-baseline proof goes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof exist) F) backend/amd64-bootstrap/proof/exist:)
		(prefix (only (backend amd64-baseline proof old) F) backend/amd64-baseline/proof/old:)
		(prefix (only (backend amd64-baseline proof sure) F) backend/amd64-baseline/proof/sure:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/goes"))
		(import-unit F backend/amd64-baseline/proof/old:F)
		(import-unit F backend/amd64-bootstrap/proof/exist:F)
		(import-unit F backend/amd64-baseline/proof/sure:F)
		(define F
			(congr-lemmas F
				'((cpu_and 3 #t) (cpu_or 3 #t) (cpu_less 2 #t) (cpu_signedLt 2 #t) (cpu_cmpSigned 3 #t)
					(cpu_two 6 #t) (cpu_quadOp 5 #t) (cpu_cellAt 5 #t) (cpu_baseAt 5 #t) (cpu_regReg 7 #t) (cpu_regCell 7 #t)
					(cpu_regImm 7 #t) (cpu_regAt 7 #t) (cpu_regOctet 7 #t) (cpu_regShift 7 #t) (cpu_regLow 7 #t) (cpu_regWord 7 #t)
					(cpu_jmp 7 #t) (cpu_regMul 7 #t) (cpu_regWide 7 #t) (cpu_signed 7 #t)
					(cpu_bitXor 3 #t) (cpu_neg 1 #t) (cpu_sar 3 #t) (cpu_abs 3 #t) (cpu_regXor 7 #t) (cpu_regSar 7 #t) (cpu_regShiftCl 7 #t)
					(cpu_regSx 7 #t) (cpu_cqo 7 #t) (cpu_regIdiv 7 #t) (cpu_regMore 7 #t) (cpu_reg 7 #t))))
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (to a b) `(mEqTrd ,a (opsSym ,b)))
		(define (ex names p) (foldr (λ (x p) `(Lsyl (!! iex ,x) ,p)) p names))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (uses ws body) (foldr (λ (x b) `(!! opsUse ,(car x) ,(cadr x) ,b)) body ws))
		(define set3 '(xSetP xSetS (xSetP xSetS xSetS)))
		(define set0 '(xSetN pZeroNat))

		(def F abl_go ((N X P R K class) (dummy a set)) wff #"A. a (a = elf_state P R K -> abp_simSure (elf_regStep N) X a)")
		(theorem F abl_goAt ((N X class) (p r k set) (bound a set)) #"a = elf_state p r k /\ abl_go N X p r k -> abp_simSure (elf_regStep N) X a"
			'(Lmpd anl (Lsyl (!! eal a) anr)))
		(theorem F pub abl_goNow ((N X class) (p r k set)) #"elf_state p r k e. X -> abl_go N X p r k"
			`(Lsyl (!! eex x (!! iald a (exp (Lsyl abl_sureNow (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) (mEqTrd anr (opsSym ,(pth 'anl 'anl))))) ,(pth 'anl 'anr))))))
				(bi1i (!! df_clel x))))
		(theorem F pub abl_goVia ((G wff) (N X Y class) (p r k set) (bound c set) (ha #"G -> abl_go N Y p r k")
				(hc #"G /\ c ec. Y -> abp_simSure (elf_regStep N) X c"))
			#"G -> abl_go N X p r k"
			`(!! iald a (exp (!! abl_sureVia c (Lsyl (!! abl_goAt a) (iand anr (Lsyl ha anl))) (Lsyl hc (iand ,(pth 'anl 'anl) anr))))))

		(theorem F abl_newGo ((N V class) (p r k q s m d set))
			#"xSet V -> elf_image k N = V -> cpu_reg V p r k q s m -> cpu_reg V p r (elf_data k N) q s d -> elf_image m N = V -> pr (elf_state p r k) (pr mz (elf_state q s m)) e. elf_regStep N"
			(let* ((ws `((va ,(up 4)) (sa (La1i ,set3)) (ta (La1i (xSetP ,set0 ,set3))) (pa (La1i xSetS)) (ra (La1i xSetS))
						(ka (La1i xSetS)) (ea (La1i ,set0)) (ua (La1i ,set3)) (qa (La1i xSetS)) (rb (La1i xSetS)) (kb (La1i xSetS))
						(da (La1i xSetS))))
					(d (+ 4 (length ws)))
					(w (λ (x) (at d (+ 5 (- (length ws) (length (memq x (map car ws))))))))
					(st (λ (a b c) (cg 'congr_pr (w a) (cg 'congr_pr (w b) (w c)))))
					(img (λ (x) (cg 'congr_bytes_slice (w x) same same)))
					# the run I on K to the memory of the name M, at the names of the step
					(run (λ (i k m) (let ((s (λ (x) `(opsSym ,(w x))))) `(orrd (mpbid ,(cg 'congr_cpu_reg (s 'va) (s 'pa) (s 'ra) k (s 'qa) (s 'rb) (s m)) ,(at d i))))))
					(ins `(iand ,(run 2 `(opsSym ,(w 'ka)) 'kb) (Lsyl (!! iex da) ,(run 3 `(Lsyl abp_elfDataC (opsSym ,(w 'ka))) 'da))))
					(body (ex '(sa ta) `(iand (iand ,(w 'sa) ,(w 'ta))
						,(ex '(pa ra ka ea ua va) `(iand
							(iand (iand ,(to (w 'sa) (st 'pa 'ra 'ka)) ,(to (w 'ta) (cg 'congr_pr (w 'ea) (w 'ua))))
								,(to (w 'va) `(mEqTrd ,(img 'ka) ,(at d 1))))
							(orld ,(ex '(qa rb kb) `(iand ,(to (w 'ua) (st 'qa 'rb 'kb))
								(iand (orld (iand ,(w 'ea) ,ins)) (mEqTrd ,(img 'kb) (mEqTrd ,(at d 4) (opsSym ,(w 'va))))))))))))))
				`(exp @ exp @ exp @ exp ,(uses ws `(Lsyl (!! xRelI sa ta ,set3 (xSetP ,set0 ,set3)) ,body)))))

		(theorem F pub abl_newHas ((N V class) (p r k set) (bound q s d w set))
			#"xSet V /\ elf_image k N = V -> E. q E. s E. d cpu_reg V p r (elf_data k N) q s d -> E. w pr (elf_state p r k) w e. elf_regStep N"
			(let ((go `(Lmpd (mEqTrd ,(snd (at 2 2)) ,(snd (up 2))) (Lmpd ,(at 2 1) (Lmpd ,(fst (at 2 2))
					(Lmpd ,(snd (up 2)) (Lsyl abl_newGo ,(fst (up 2))))))))
					(to `(Lsyl congr_pr (iand ,same (opsSym anr)))))
				`(Lcom12 ,(binds 'eex '(q s d) `(Lcom12 (exp (Lmpd (Lsyl (!! abl_dataReg m) anr) (Lcom12 (!! eex m (Lcom12 (exp
					(!! xPut w (xSetP ,set0 ,set3) (sylc xElL ,to (Lsyl ,go anl))))))))))))))

		(theorem F abl_sysCall ((V class) (p set)) #"x_sysPrefix V p -> abl_call V p"
			`(Lsyl abl_callI (iand ,(pth 'anr 'anl) (iand ,(pth 'anl 'anr) (opsSym ,(pth 'anr 'anr))))))
		(theorem F abl_trapCall ((V Q class) (p set)) #"x_trap V p Q -> abl_call V p"
			(let ((no (λ (v) `(absurd ,(bkM-ne 5 v)))))
				`(eori (Lsyl (eori (eori ,(no 184) ,(no 186)) (eori ,(no 190) ,(no 191))) ,(pth 'anl 'anl 'anr)) (Lsyl abl_sysCall anl))))
		# a step whose state, code and octets are those of the instruction: G /\ the step's equations /\ what it does
		(theorem F abl_newBody ((N V Q T M class) (p r k u s0 t0 pa ra ka ea ua va set) (bound q s m d set))
			#"((elf_image k N = V /\ cpu_reg V p r k Q T M) /\ (s0 = elf_state p r k /\ t0 = u)) /\ ((s0 = elf_state pa ra ka /\ t0 = pr ea ua) /\ va = elf_image ka N) -> E. q E. s E. m (ua = elf_state q s m /\ ((ea = mz /\ ((cpu_ins va pa ra ka q s m \/ cpu_reg va pa ra ka q s m) /\ E. d (cpu_ins va pa ra (elf_data ka N) q s d \/ cpu_reg va pa ra (elf_data ka N) q s d)) \/ x_trap va pa q /\ elf_syscall ka ra s m ea) /\ elf_image m N = va)) \/ x_sysPrefix va pa /\ (x_reg ra x_rax = x_exitNr /\ (ea = linux_amd64_exitEvent (x_reg ra x_rdi) /\ ua = mz)) -> E. q E. s E. m (u = pr mz (elf_state q s m) /\ (cpu_reg V p r k q s m /\ elf_image m N = V))"
			(let* ((e1 `(mEqTrd (opsSym ,(pth 'anl 'anr 'anl)) ,(pth 'anr 'anl 'anl)))
					(i1 `(xInjD xSetS (xSetP xSetS xSetS) xSetS (xSetP xSetS xSetS) ,e1))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(code `(mEqTrd ,(pth 'anr 'anr) (mEqTrd (Lsyl congr_bytes_slice (iand (opsSym ,(snd i2)) (iand ,same ,same))) ,(pth 'anl 'anl 'anl))))
					# G /\ (va = V /\ (p = pa /\ (r = ra /\ k = ka))) from here on
					(eqs (λ (d) (ands (list `(Lsyl ,(pth 'anr 'anl) ,(up d)) `(opsSym (Lsyl ,(pth 'anr 'anr 'anl) ,(up d)))
						`(opsSym (Lsyl ,(pth 'anr 'anr 'anr 'anl) ,(up d))) `(opsSym (Lsyl ,(pth 'anr 'anr 'anr 'anr) ,(up d))) same same same))))
					(apart (λ (d) `(Lsyl (! abl_apart va pa ra ka Q T M ra ka q s m) (mpbird (Lsyl congr_cpu_reg ,(eqs d)) (Lsyl ,(pth 'anl 'anl 'anr) ,(up (+ d 1)))))))
					# the last conjunct is `ea = mz /\ ..` and so on, after `ua = .. /\ (.. /\ ..)`
					(hit `(iand (mEqTrd (opsSym (Lsyl ,(pth 'anl 'anr 'anr) ,(up 3)))
							(mEqTrd (Lsyl ,(pth 'anr 'anl 'anr) ,(up 3)) (Lsyl congr_pr (iand ,(pth 'anr 'anl) ,(pth 'anl 'anr 'anl)))))
						(iand (Lmpd ,(pth 'anr 'anr 'anl) (eord (exp (sylc absurd (Lsyl anl ,(apart 3)) anr))
								(exp (mpbid (Lsyl congr_cpu_reg ,(eqs 3)) anr))))
							(mEqTrd ,(pth 'anl 'anr 'anr 'anr) (Lsyl ,(pth 'anr 'anl) ,(up 2))))))
					(trap `(sylc absurd (Lsyl anr ,(apart 2)) (Lsyl abl_trapCall ,(pth 'anr 'anl))))
					(goes `(!! eximd q (!! eximd s (!! eximd m (exp (Lmpd ,(pth 'anr 'anr 'anl) (eord (exp ,hit) (exp ,trap))))))))
					(exit `(exp (sylc absurd (Lsyl anr ,(apart 1)) (Lsyl abl_sysCall ,(pth 'anr 'anl))))))
				`(Lmpd (iand ,code (iand ,(fst i1) ,i2)) (exp (eord ,goes ,exit)))))
		(theorem F pub abl_newOnly ((N V Q T M class) (p r k u set) (bound q s m set))
			#"elf_image k N = V /\ cpu_reg V p r k Q T M -> pr (elf_state p r k) u e. elf_regStep N -> E. q E. s E. m (u = pr mz (elf_state q s m) /\ (cpu_reg V p r k q s m /\ elf_image m N = V))"
			`(exp (Lmpd (Lsyl (!! xRelE sa ta ,set3 xSetS) anr) (Lsyl
				(Lcom12 (!! eex sa (!! eex ta (Lcom12 (exp (sylc (Lcom12 ,(binds 'eex '(pa ra ka ea ua va) `(Lcom12 (exp (sylc (!! abl_newBody q s m d)
						(iand anl ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))))
					(iand anl ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))))
				anl))))
		(theorem F abl_hasAt ((S A class) (a set) (bound w set)) #"a = A -> E. w pr A w e. S -> E. w pr a w e. S"
			`(Lsyl bi2 (!! exeqd w (Lsyl ylElL (Lsyl congr_pr (iand Lid ,same))))))
		(theorem F abl_goLift ((V P R N class) (k set) (bound q s d m set))
			#"E. q E. s E. d cpu_reg V P R (elf_data k N) q s d -> E. q E. s E. m cpu_reg V P R k q s m"
			(binds 'eximi '(q s) '(!! eex d (Lsyl (!! eximi m anl) (!! abl_dataReg m)))))
		(theorem F abl_goBack ((N V Q T M class) (a p r k e d set) (bound q s m set))
			#"((elf_image k N = V /\ cpu_reg V p r k Q T M) /\ a = elf_state p r k) /\ pr a (pr e d) e. elf_regStep N -> E. q E. s E. m ((e = mz /\ d = elf_state q s m) /\ (cpu_reg V p r k q s m /\ elf_image m N = V))"
			`(!! opsUse u (La1i (xSetP xSetS xSetS)) (Lmpd
				(Lmpd (mpbid (Lsyl ylElL (Lsyl congr_pr (iand ,(pth 'anl 'anl 'anr) (opsSym anr)))) ,(pth 'anl 'anr))
					(Lsyl (!! abl_newOnly q s m) ,(pth 'anl 'anl 'anl)))
				,(binds 'eximd '(q s m) `(exp (iand (xInjD xSetS xSetS ,set0 ,set3 (mEqTrd (opsSym ,(pth 'anl 'anr)) ,(pth 'anr 'anl))) ,(pth 'anr 'anr)))))))
		(theorem F pub abl_goStep ((G wff) (N X V class) (p r k set) (bound q s m q2 s2 m2 set) (hv #"G -> xSet V") (hi #"G -> elf_image k N = V")
				(hs #"G -> E. q2 E. s2 E. m2 cpu_reg V p r (elf_data k N) q2 s2 m2")
				(hx #"G /\ (cpu_reg V p r k q s m /\ elf_image m N = V) -> abl_go N X q s m"))
			#"G -> abl_go N X p r k"
			`(!! iald a (exp (!! abl_sureStep w e d
				(Lmpd (Lsyl (Lmpd hs (Lsyl (!! abl_newHas q2 s2 m2 w) (iand hv hi))) anl) (Lsyl (!! abl_hasAt w) anr))
				(Lmpd (Lsyl (Lsyl (!! abl_goLift q2 s2 m2 k2) hs) ,(pth 'anl 'anl)) (Lcom12 ,(binds 'eex '(q2 s2 k2) `(Lcom12 (exp (Lmpd
					(Lsyl (!! abl_goBack q s m) (iand (iand (iand (Lsyl hi ,(pth 'anl 'anl 'anl)) anr) ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr)))
					(Lsyl (Lcom12 ,(binds 'eex '(q s m) `(Lcom12 (exp (iand ,(pth 'anr 'anl 'anl)
						(Lsyl (!! abl_goAt d) (iand ,(pth 'anr 'anl 'anr) (Lsyl hx (iand anl ,(pth 'anr 'anr))))))))))
						,(pth 'anl 'anl 'anl))))))))))))))
