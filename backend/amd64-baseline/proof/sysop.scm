# What the process does at SYSCALL: the call in its memory is one in the bottom's memory
(define-library (backend amd64-baseline proof sysop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-ne)
		(prefix (only (backend amd64-bootstrap proof callsys) F) backend/amd64-bootstrap/proof/callsys:)
		(prefix (only (backend amd64-bootstrap proof opmmap) F) backend/amd64-bootstrap/proof/opmmap:)
		(prefix (only (backend amd64-bootstrap proof progbr) F) backend/amd64-bootstrap/proof/progbr:)
		(prefix (only (backend amd64-baseline proof goes) F) backend/amd64-baseline/proof/goes:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sysop"))
		(import-unit F backend/amd64-baseline/proof/goes:F)
		(import-unit F backend/amd64-bootstrap/proof/callsys:F)
		(import-unit F backend/amd64-bootstrap/proof/opmmap:F)
		(import-unit F backend/amd64-bootstrap/proof/progbr:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define set3 '(xSetP xSetS (xSetP xSetS xSetS)))
		(define set0 '(xSetN pZeroNat))
		(define ones #xffffffffffffffff)
		(define ones-set `(xSetN ,(bkM-nat ones)))

		(def F abl_atSys ((N V M P K class)) wff #"(abp_cSys V P /\ pNat P) /\ ((xSet V /\ elf_image K N = V) /\ abp_mem N K M)")
		(def F abl_ask ((N V M P R K F B L C class)) wff
			#"abl_atSys N V M P K /\ ((x_reg R x_rdi = F /\ x_reg R x_rsi = B) /\ (x_reg R x_rdx = L /\ x_reg R x_rax = C))")
		(def F abl_back ((N V P R K D S K2 M2 class)) wff
			#"(D = elf_state (pAdd P u2) S K2 /\ elf_image K2 N = V) /\ (x_callEffect R S (x_reg S x_rax) /\ (abp_mem N K2 M2 /\ abp_cellsEq K K2))")
		(theorem F abl_readCells ((N K M F B L R K2 E class)) #"(mem_raw_readable M B L /\ abp_mem N K M) /\ linux_amd64_readRel K F B L R K2 E -> abp_cellsEq K K2"
			`(Lmpd (Lsyl anr anr) (Lcom12 (!! eex w (!! eex d (Lcom12 (exp
				(mpbird (Lsyl abp_scCeC ,(pth 'anr 'anl 'anr)) (Lsyl (sylc abp_scCells anl anr) ,(pth 'anl 'anl))))))))))
		# getdents64 is a read with another event
		(theorem F abl_listCells ((N K M F B L R K2 E class)) #"(mem_raw_readable M B L /\ abp_mem N K M) /\ linux_amd64_listRel K F B L R K2 E -> abp_cellsEq K K2"
			`(Lmpd anr (!! opsElim d (exp (Lsyl abl_readCells (iand ,(pth 'anl 'anl) (Lsyl anl anr)))))))
		(theorem F abl_listTo ((N K F B L R K2 E class) (m set) (bound n set))
			#"((mem_raw_readable m B L /\ pNat B) /\ abp_mem N K m) /\ linux_amd64_listRel K F B L R K2 E -> E. n (linux_amd64_listRel m F B L R n E /\ abp_mem N K2 n)"
			`(Lmpd anr (!! opsElim d (exp (Lmpd
				(Lmpd ,(pth 'anl 'anl 'anr) (Lmpd ,(pth 'anl 'anl 'anl 'anr) (Lmpd ,(pth 'anl 'anl 'anl 'anl) (Lsyl (!! abp_scRdT n) (Lsyl anl anr)))))
				(!! eximd n (exp (iand (Lsyl (!! iex d) (iand (Lsyl anl anr) (Lsyl (Lsyl anr anr) anl))) (Lsyl anr anr)))))))))
		(theorem F abl_listRelC ((K F B L R K2 E F2 B2 L2 R2 class))
			#"(F = F2 /\ B = B2) /\ (L = L2 /\ R = R2) -> (linux_amd64_listRel K F B L R K2 E <-> linux_amd64_listRel K F2 B2 L2 R2 K2 E)" '(:steps (by congr)))
		(theorem F abl_askRelC ((K C F B L W R E C2 F2 B2 L2 W2 R2 class))
			#"(C = C2 /\ (F = F2 /\ B = B2)) /\ ((L = L2 /\ W = W2) /\ R = R2) -> (linux_amd64_askRel K C F B L W R E <-> linux_amd64_askRel K C2 F2 B2 L2 W2 R2 E)" '(:steps (by congr)))
		# the paths of the bottom's memory are in that of the process
		(theorem F abl_askInIs ((M N class) (bound a k set)) #"ask_in M N <-> A. a A. k (pNat a -> mem_raw_readable M a k -> bytes_slice N a k = bytes_slice M a k)" 'biid)
		(theorem F abl_memIn ((N K M class)) "abp_mem N K M -> ask_in M K"
			`(Lsyl (bi2i (!! abl_askInIs a k)) (!! iald a (!! iald k (exp (Lmpd anl (Lsyl abp_scSlEq anr)))))))
		# P unfolded
		(define (at-sys p) `(Lsyl abl_atSysE ,p))
		(define (ask p) `(Lsyl abl_askE ,p))
		(theorem F abl_atSysE ((N V M P K class)) #"abl_atSys N V M P K -> (abp_cSys V P /\ pNat P) /\ ((xSet V /\ elf_image K N = V) /\ abp_mem N K M)" 'Lid)
		(theorem F abl_askE ((N V M P R K F B L C class))
			#"abl_ask N V M P R K F B L C -> abl_atSys N V M P K /\ ((x_reg R x_rdi = F /\ x_reg R x_rsi = B) /\ (x_reg R x_rdx = L /\ x_reg R x_rax = C))" 'Lid)

		(theorem F abl_fromC ((A B T R class)) #"A = B -> (pr A T e. R <-> pr B T e. R)" `(Lsyl ylElL (Lsyl congr_pr (iand Lid ,same))))
		(theorem F abl_fromEx ((A B R class) (bound w set)) #"A = B -> (E. w pr A w e. R <-> E. w pr B w e. R)" '(!! exeqd w abl_fromC))
		(theorem F abl_onlyAt ((N S T class) (bound w set) (hs #"xSet S") (ht #"xSet T"))
			#"E. w pr S w e. elf_step N /\ pr S T e. elf_regStep N -> pr S T e. elf_step N"
			`(!! opsUse a (La1i hs) (mpbid (Lsyl abl_fromC anr) (sylc (!! abl_only w ht) (mpbird (Lsyl (!! abl_fromEx w) anr) ,(pth 'anl 'anl))
				(mpbird (Lsyl abl_fromC anr) ,(pth 'anl 'anr))))))
		(theorem F abl_moreAt ((N S class) (w set) (hs #"xSet S")) #"pr S w e. elf_step N -> pr S w e. elf_regStep N"
			`(!! opsUse a (La1i hs) (mpbid (Lsyl abl_fromC anr) (Lsyl abl_more (mpbird (Lsyl abl_fromC anr) anl)))))
		(define old-step `(Lsyl (!! abl_onlyAt w ,set3 (xSetP xSetS xSetS)) (iand ,(pth 'anl 'anr) anr)))
		# G /\ the old relation's step /\ a step: what the call does
		(theorem F abl_sysOnly ((N V class) (p r k e c set) (bound w q s m e3 set))
			#"((abp_cSys V p /\ elf_image k N = V) /\ ~ x_reg r x_rax = x_exitNr) /\ E. w pr (elf_state p r k) w e. elf_step N -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m (c = elf_state (pAdd p u2) s m /\ (elf_syscall k r s m e /\ elf_image m N = V))"
			(let* ((g (λ (p) `(Lsyl ,p ,(pth 'anl 'anl 'anl 'anl)))) (img (g 'anr))
					(sys `(Lsyl abx_cSysU (mpbird (Lsyl abx_cSysV ,img) ,(g 'anl))))
					(step `(sylc xElL (Lsyl congr_pr (iand ,same (opsSym anr))) (Lsyl ,old-step anl)))
					(inj `(xInjD xSetS xSetS xSetS ,set3 (mEqTrd (opsSym (Lsyl anr anl)) ,(pth 'anr 'anl))))
					(fin `(iand (mEqTrd ,(snd inj) ,(cg 'congr_pr (pth 'anr 'anr 'anl 'anl) same))
						(iand (mpbird (Lsyl abp_scSysC (iand (iand ,same ,same) (iand ,same (iand ,same ,(fst inj))))) ,(pth 'anr 'anr 'anl 'anr))
							(mEqTrd ,(pth 'anr 'anr 'anr) (Lsyl ,img anl)))))
					(call `(Lcom12 (!! eex q (Lcom12 (!! eximd s (!! eximd m (Lcom12 (!! eex e3 (Lcom12 (exp ,fin)))))))))))
				`(exp (!! opsUse u (La1i (xSetP xSetS xSetS)) (Lmpd (sylc (!! abp_elfSys q s m e3) ,sys ,step)
					(eord ,call (exp (sylc absurd ,(pth 'anl 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl)))))))))
		(theorem F abl_sysHas ((N V class) (p r k set) (bound w s m e set))
			#"(abp_cSys V p /\ pNat p) /\ (xSet V /\ elf_image k N = V) -> E. s E. m E. e (elf_syscall k r s m e /\ elf_image m N = V) -> E. w pr (elf_state p r k) w e. elf_step N"
			`(Lcom12 ,(binds 'eex '(s m e) `(Lcom12 (exp (!! abpD_putD w (Lsyl abpD_prSet (Lsyl abpD_prSet (La1i (xSetP xSetS xSetS))))
				(mpbird (Lsyl ylElL (Lsyl congr_pr (iand ,same anr)))
					(Lsyl (Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lmpd ,(pth 'anl 'anl 'anl) (Lmpd ,(pth 'anl 'anr 'anr) (Lmpd ,(pth 'anl 'anr 'anl)
						(Lsyl abp_scGo ,(pth 'anl 'anl 'anr))))))) anl))))))))

		# as `abp_scExists`
		(theorem F abl_ioExists ((N V M C class) (F B L p r k set) (bound s m e set))
			#"abl_ask N V M p r k F B L C -> ((C = mz \/ C = u1) \/ C = linux_amd64_listNr) -> mem_raw_readable M B L -> pNat B -> E. s E. m E. e (elf_syscall k r s m e /\ elf_image m N = V)"
			(let* ((facts `((memk anl anr anr) (img anl anr anl anr) (rdi anr anl anl) (rsi anr anl anr) (rdx anr anr anl) (rax anr anr anr)))
					# within a case and the register file: (G /\ C = ..) /\ (effect /\ rax)
					(f (λ (x) (let ((l (cdr (assq x facts)))) (if (eq? (car l) 'anl)
						`(Lsyl ,(apply pth (cdr l)) ,(at-sys `(Lsyl anl ,(ask `(Lsyl ,(up 3) anll))))) `(Lsyl ,(apply pth (cdr l)) (Lsyl anr ,(ask `(Lsyl ,(up 3) anll))))))))
					(rd `(Lsyl ,(at 3 2) anll)) (nb `(Lsyl ,(at 3 3) anll)) (ceq '(Lsyl anr anl)) (ce '(Lsyl anl anr)) (raxS '(Lsyl anr anr))
					(rdK `(mpbird (Lsyl abp_scBsC (Lmpd ,rd (Lmpd ,(f 'memk) (Lsyl abp_scSlEq ,nb)))) ,rd))
					(regs-eq `(iand (iand ,(f 'rdi) ,(f 'rsi)) (iand ,(f 'rdx) ,raxS)))
					(err `(La1i (ax_mp ,(bkM-add ones 1) (ax_mp ,(bkM-nat ones) abp_scErr))))
					(hw '(Lsyl (!! eal j) (Lsyl (!! eal i) (La1i (!! abp_scImgW i j)))))
					(img `(mEqTrd (!! abp_scSliceG i j ,rd ,(f 'memk) (La1i ,(bkM-nat #x400000)) ,hw) ,(f 'img)))
					# within m and e
					(fin (λ (sys0 img0)
						`(iand (mpbird (Lsyl abp_scSysC (iand (iand ,same ,same) (iand ,same (iand (Lsyl anr anl) anr)))) (Lsyl ,sys0 anll))
							(mEqTrd ,(cg 'congr_bytes_slice '(Lsyl anr anl) same same) (Lsyl ,img0 anll)))))
					(event (λ (is) (cg 'congr_pr same (cg 'congr_pr same (cg 'congr_pr same (cg 'congr_pr same is))))))
					# the outcome of the read with nothing read, by the window READABLE; within w and d its event is IS
					(nothing (λ (readable is) `(iand ,readable (Lmpd (Lsyl abp_scSliceSet ,readable) (!! eximd w (exp (!! xPut d ,set0
						(iand (iand (mpbird (Lsyl abp_scBsC anlr) (Lsyl ,readable anll)) (opsSym ,(cg 'congr_seq_write same same 'anlr same)))
							(iand ,is (orrd (iand ,err anr)))))))))))
					(rr (nothing rdK `(opsSym ,(event 'anr))))
					(rsys `(iand ,ce (orld (orld (orld (iand (mEqTrd ,(f 'rax) ,ceq) (mpbird (Lsyl abp_scRrC ,regs-eq) ,rr)))))))
					(fin-of `(!! iald j (!! iald b (exp (Lsyl anl (Lsyl (bi1i seq_octetsAt) (Lsyl anr (sylc seq_bound (Lsyl (bi1i seq_bytes) (Lsyl ,rdK anl)) anr))))))))
					(xm `(Lmpd ,fin-of (Lsyl (abp_writeSet (! xSetS k)) ,nb)))
					(xe (λ (number) `(xSetP ,number (xSetP xSetS (xSetP xSetS (xSetP ,ones-set ,set0))))))
					(read `(Lmpd ,xm (!! eximd m (exp (!! xPut e ,(xe set0) ,(fin rsys img))))))
					(lr `(!! xPut v ,set0 (iand ,(nothing `(Lsyl ,rdK anl) (event `(mEqTrd (Lsyl anr anll) (opsSym anr)))) ,(event '(opsSym anr)))))
					(lsys `(iand ,ce (orrd (orld (iand (mEqTrd ,(f 'rax) ,ceq) (mpbird (Lsyl abl_listRelC ,regs-eq) ,lr))))))
					(list `(Lmpd ,xm (!! eximd m (exp (!! xPut e ,(xe `(xSetN ,(bkM-nat 217))) ,(fin lsys img))))))
					(wr `(iand ,rdK (iand ,same (orrd ,err))))
					(wsys `(iand ,ce (orld (orld (orrd (iand (mEqTrd ,(f 'rax) ,ceq) (iand (mpbird (Lsyl abp_scWwC ,regs-eq) ,wr) ,same)))))))
					(xw `(Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet (La1i ,ones-set)))))
					(write `(!! xPut m (! xSetS k) (Lmpd ,xw (!! eximd e (exp ,(fin wsys (f 'img)))))))
					(bank (λ (x) `(Lmpd (La1i (!! abp_scBankSet s xSetS ,ones-set)) (!! eximd s (exp ,x))))))
				`(exp (exp (exp (Lmpd ,(at 3 1) (eord (eord (exp ,(bank read)) (exp ,(bank write))) (exp ,(bank list)))))))))
		# the other calls: what the bottom may get, the process may get
		(define asked #"((abl_ask N V n p r k F B L C /\ x_reg r cpu_r10 = W) /\ (pNat B /\ pNat W)) /\ linux_amd64_askRel n C F B L W v h")
		(theorem F abl_askExists ((N V C W class) (F B L n p r k v h set) (bound s m e set))
			(string-append asked #" -> E. s E. m E. e (elf_syscall k r s m e /\ elf_image m N = V)")
			(let* ((says (λ path `(Lsyl ,(apply pth path) ,(ask (pth 'anl 'anl 'anl))))) (world (at-sys (fst (ask (pth 'anl 'anl 'anl)))))
					(rel `(Lmpd anr (Lsyl ask_relIn (iand (Lsyl abl_memIn ,(snd (snd world))) ,(pth 'anl 'anr)))))
					(old (λ (x) `(Lsyl ,x anl)))
					(sys `(iand (Lsyl anl anr) (orrd (orrd (iand (mpbird (Lsyl abl_askRelC (iand
						(iand ,(old (says 'anr 'anr 'anr)) (iand ,(old (says 'anr 'anl 'anl)) ,(old (says 'anr 'anl 'anr))))
						(iand (iand ,(old (says 'anr 'anr 'anl)) ,(old (pth 'anl 'anl 'anr))) (Lsyl anr anr)))) ,(old rel)) ,same))))))
				`(Lmpd (La1i (!! abp_scBankSet s xSetS xSetS)) (!! eximd s (exp (!! xPut m (! xSetS k) (!! xPut e (! xSetS h) (iand
					(mpbird (Lsyl abp_scSysC (iand (iand ,same ,same) (iand ,same (iand (Lsyl anr anl) anr)))) (Lsyl ,sys anll))
					(mEqTrd ,(cg 'congr_bytes_slice '(Lsyl anr anl) same same) (Lsyl ,(snd (fst (snd world))) ,(up 3)))))))))))
		(theorem F abl_askSys ((N V M C class) (F B L p r k set)) #"abl_ask N V M p r k F B L C -> (abp_cSys V p /\ pNat p) /\ (xSet V /\ elf_image k N = V)"
			(let ((s (at-sys `(Lsyl anl abl_askE)))) `(iand ,(fst s) ,(fst (snd s)))))
		(theorem F abl_ioHas ((N V M C class) (F B L p r k set) (bound w set))
			#"((C = mz \/ C = u1) \/ C = linux_amd64_listNr) -> abl_ask N V M p r k F B L C /\ (mem_raw_readable M B L /\ pNat B) -> E. w pr (elf_state p r k) w e. elf_step N"
			`(exp (Lmpd (Lmpd ,(pth 'anr 'anr 'anr) (Lmpd ,(pth 'anr 'anr 'anl) (Lmpd anl (Lsyl (!! abl_ioExists s m e) ,(pth 'anr 'anl)))))
				(Lsyl (Lsyl (!! abl_sysHas w s m e) abl_askSys) ,(pth 'anr 'anl)))))
		(define (has c) `(Lmpd Lid (La1i (ax_mp ,c (!! abl_ioHas w)))))
		(define newly `(!! eximi w (abl_moreAt ,set3)))
		(define read-has (has '(orl (orl mEqId))))
		(define write-has (has '(orl (orr mEqId))))
		(define list-has (has '(orr mEqId)))
		(theorem F abl_askOld ((N V C W class) (F B L n p r k v h set) (bound w set)) (string-append asked " -> E. w pr (elf_state p r k) w e. elf_step N")
			`(Lmpd (!! abl_askExists s m e) (Lsyl (Lsyl (!! abl_sysHas w s m e) abl_askSys) ,(pth 'anl 'anl 'anl))))
		(define ask-has '(!! abl_askOld w))
		(theorem F pub abl_listHas ((N V class) (F B L n p r k set) (bound w set))
			#"abl_ask N V n p r k F B L linux_amd64_listNr /\ (mem_raw_readable n B L /\ pNat B) -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lsyl ,newly ,list-has))
		(theorem F pub abl_askHas ((N V C W class) (F B L n p r k v h set) (bound w set)) (string-append asked " -> E. w pr (elf_state p r k) w e. elf_regStep N")
			`(Lsyl ,newly ,ask-has))
		(theorem F pub abl_readHas ((N V class) (F B L n p r k set) (bound w set))
			#"abl_ask N V n p r k F B L mz /\ (mem_raw_readable n B L /\ pNat B) -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lsyl ,newly ,read-has))
		(theorem F pub abl_writeHas ((N V class) (F B L n p r k set) (bound w set))
			#"abl_ask N V n p r k F B L u1 /\ (mem_raw_readable n B L /\ pNat B) -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lsyl ,newly ,write-has))
		# the outcomes, from the code, the number, which is not that of exit, and that there is a step
		(define (only a not-exit has)
			`(Lmpd anr (Lsyl (!! abl_sysOnly w q s m e3) (Lsyl (iand (iand (iand (Lsyl ,(pth 'anl 'anl) ,a) (Lsyl ,(pth 'anr 'anr) ,a)) ,not-exit) ,has) anl))))
		(define (not-exit k rax) `(mpbird (noteqd (Lsyl Teqeq1 ,rax)) (La1i ,(bkM-ne k 60))))
		# in the context of a step and its outcome
		(define ask2 (ask (pth 'anl 'anl 'anl)))
		(define mem2 (snd (snd (at-sys (fst ask2)))))
		(define rdi2 `(Lsyl ,(pth 'anr 'anl 'anl) ,ask2))
		(define rsi2 `(Lsyl ,(pth 'anr 'anl 'anr) ,ask2))
		(define rdx2 `(Lsyl ,(pth 'anr 'anr 'anl) ,ask2))
		(define rax2 `(Lsyl ,(pth 'anr 'anr 'anr) ,ask2))
		(define c2 (pth 'anr 'anl))
		(define sys2 (pth 'anr 'anr 'anl))
		(define img2 (pth 'anr 'anr 'anr))
		(define readable2 (pth 'anl 'anl 'anr 'anl))
		(define nat2 (pth 'anl 'anl 'anr 'anr))
		(define rax1 `(Lsyl ,(pth 'anr 'anr 'anr) ,(ask 'anl)))
		(define (args e) `(iand (iand ,rdi2 ,rsi2) (iand ,rdx2 ,e)))
		(define (io k has body) `(exp (Lmpd ,(only '(Lsyl abl_askSys anl) (not-exit k rax1) has) (!! eximd s (!! eximd m (exp ,body))))))
		(theorem F pub abl_readStep ((N V class) (F B L n p r k e c set) (bound s m n2 set))
			#"abl_ask N V n p r k F B L mz /\ (mem_raw_readable n B L /\ pNat B) -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m E. n2 (abl_back N V p r k c s m n2 /\ linux_amd64_readRel n F B L (x_reg s x_rax) n2 e)"
			(let* ((sr `(Lmpd ,sys2 (Lsyl abp_sysRead ,rax2))) (rel `(mpbid (Lsyl abp_scRrC ,(args same)) ,(snd sr)))
					(cells `(Lsyl abl_readCells (iand (iand ,readable2 ,mem2) ,rel))))
				(io 0 read-has `(Lmpd (Lmpd ,mem2 (Lmpd ,nat2 (Lmpd ,readable2 (Lsyl (!! abp_scRdT n2) ,rel))))
					(!! eximd n2 (exp (iand (iand (Lsyl (iand ,c2 ,img2) anl) (iand (Lsyl ,(fst sr) anl) (iand ,(pth 'anr 'anr) (Lsyl ,cells anl)))) ,(pth 'anr 'anl))))))))
		(theorem F pub abl_listStep ((N V class) (F B L n p r k e c set) (bound s m n2 set))
			#"abl_ask N V n p r k F B L linux_amd64_listNr /\ (mem_raw_readable n B L /\ pNat B) -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m E. n2 (abl_back N V p r k c s m n2 /\ linux_amd64_listRel n F B L (x_reg s x_rax) n2 e)"
			(let* ((sr `(Lmpd ,sys2 (Lsyl abp_sysList ,rax2))) (rel `(mpbid (Lsyl abl_listRelC ,(args same)) ,(snd sr)))
					(cells `(Lsyl abl_listCells (iand (iand ,readable2 ,mem2) ,rel))))
				(io 217 list-has `(Lmpd (Lsyl (!! abl_listTo n2) (iand (iand (iand ,readable2 ,nat2) ,mem2) ,rel))
					(!! eximd n2 (exp (iand (iand (Lsyl (iand ,c2 ,img2) anl) (iand (Lsyl ,(fst sr) anl) (iand ,(pth 'anr 'anr) (Lsyl ,cells anl)))) ,(pth 'anr 'anl))))))))
		(theorem F pub abl_writeStep ((N V class) (F B L n p r k e c set) (bound s m set))
			#"abl_ask N V n p r k F B L u1 /\ (mem_raw_readable n B L /\ pNat B) -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m (abl_back N V p r k c s m n /\ linux_amd64_writeRel n F B L (x_reg s x_rax) e)"
			(let* ((sw `(Lmpd ,sys2 (Lsyl abp_sysWrite ,rax2)))
					(rel `(mpbid (Lsyl abp_scWwC ,(args same)) ,(fst (snd sw))))
					(slice `(Lmpd ,readable2 (Lmpd ,mem2 (Lsyl abp_scSlEq ,nat2)))))
				(io 1 write-has `(iand (iand (iand ,c2 ,img2) (iand ,(fst sw)
					(iand (mpbird (Lsyl abp_scMemC (iand ,(snd (snd sw)) ,same)) ,mem2) (mpbird (Lsyl abp_scCeC ,(snd (snd sw))) (La1i abp_cellsId)))))
					(iand ,readable2 (mpbid (Lsyl abp_scEvC ,slice) ,(snd rel)))))))
		(theorem F pub abl_askStep ((N V C W class) (F B L n p r k v h e c set) (bound s m set))
			(string-append asked #" -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m (abl_back N V p r k c s m n /\ linux_amd64_askRel n C F B L W (x_reg s x_rax) e)")
			(let* ((of (λ path (apply pth (append '(anl anl) path)))) (its (ask (of 'anl 'anl 'anl))) (says (λ path `(Lsyl ,(apply pth path) ,its)))
					(memory (snd (snd (at-sys (fst its))))) (rel (of 'anr)) (rax (says 'anr 'anr 'anr))
					(now `(Lmpd ,sys2 (Lmpd ,rax (Lsyl abp_sysAsk ,rel)))) (kept (snd (snd now)))
					(new `(mpbid (Lsyl abl_askRelC (iand (iand ,rax (iand ,(says 'anr 'anl 'anl) ,(says 'anr 'anl 'anr))) (iand (iand ,(says 'anr 'anr 'anl) ,(of 'anl 'anl 'anr)) ,same)))
						,(fst (snd now))))
					(body `(iand (iand (iand ,c2 ,img2) (iand ,(fst now)
						(iand (mpbird (Lsyl abp_scMemC (iand ,kept ,same)) ,memory) (mpbird (Lsyl abp_scCeC ,kept) (La1i abp_cellsId)))))
						(Lmpd ,new (Lsyl ask_relBack (iand (iand (Lsyl abl_memIn ,memory) ,(of 'anl 'anr)) ,rel)))))
					(at-ask (λ (p) `(Lsyl ,p ,(pth 'anl 'anl 'anl)))))
				`(exp (Lmpd ,(only (at-ask 'abl_askSys)
						`(mpbird (noteqd (Lsyl Teqeq1 ,(at-ask `(Lsyl ,(pth 'anr 'anr 'anr) abl_askE)))) (Lsyl ask_noExit anr)) ask-has)
					(!! eximd s (!! eximd m (exp ,body)))))))

		(theorem F abl_mmapOld ((N V M class) (p r k set) (bound w set))
			#"abl_atSys N V M p k /\ (x_reg r x_rax = Tb1 u4 /\ elf_mmapAsk r) -> E. w pr (elf_state p r k) w e. elf_step N"
			(let ((a (at-sys 'anl)))
				(with-dummies (s z qq e j ee) `(Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lmpd (Lsyl ,(pth 'anl 'anl) ,a) (Lmpd (Lsyl ,(pth 'anr 'anl 'anr) ,a)
					(Lmpd (Lsyl ,(pth 'anr 'anl 'anl) ,a) (Lsyl (! abp_mmPSys N V p r k w) (Lsyl ,(pth 'anl 'anr) ,a))))))))))
		(theorem F pub abl_mmapHas ((N V M class) (p r k set) (bound w set))
			#"abl_atSys N V M p k /\ (x_reg r x_rax = Tb1 u4 /\ elf_mmapAsk r) -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lsyl ,newly (!! abl_mmapOld w)))
		(theorem F abl_atSysCode ((N V M class) (p k set)) #"abl_atSys N V M p k -> (abp_cSys V p /\ pNat p) /\ (xSet V /\ elf_image k N = V)"
			`(iand (Lsyl anl abl_atSysE) (Lsyl ,(pth 'anr 'anl) abl_atSysE)))
		(theorem F pub abl_mmapStep ((N V L class) (n p r k e c set) (bound s m n2 set))
			#"(abl_atSys N V n p k /\ pNat N) /\ ((x_reg r x_rax = Tb1 u4 /\ elf_mmapAsk r) /\ x_reg r x_rsi = L) -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> E. s E. m E. n2 (abl_back N V p r k c s m n2 /\ (linux_amd64_mmapRel n L (x_reg s x_rax) n2 /\ e = mz))"
			(let* ((g (λ (p) `(Lsyl ,p ,(pth 'anl 'anl)))) (a (at-sys (g (pth 'anl 'anl))))
					(sm `(Lmpd ,sys2 (Lsyl abp_sysMmap ,(g (pth 'anr 'anl 'anl)))))
					(img `(mEqTrd ,img2 (opsSym (Lsyl ,(pth 'anr 'anl 'anr) ,a))))
					(rel `(mpbid (Lsyl abp_mmRelC ,(g (pth 'anr 'anr))) ,(fst (snd (snd sm))))))
				`(exp (Lmpd ,(only `(Lsyl abl_atSysCode ,(pth 'anl 'anl)) (not-exit 9 (pth 'anr 'anl 'anl)) `(Lsyl (!! abl_mmapOld w) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl))))
					(!! eximd s (!! eximd m (exp (Lmpd
						(Lmpd ,rel (Lmpd ,img (Lmpd (Lsyl ,(pth 'anr 'anr) ,a) (Lsyl (!! abp_mmBot n2) ,(g (pth 'anl 'anr))))))
						(!! eximd n2 (exp (iand (iand (Lsyl (iand ,c2 ,img2) anl) (iand (Lsyl ,(fst sm) anl)
								(iand ,(pth 'anr 'anr) (Lsyl ,(snd `(sylc abp_mmKeep (Lsyl ,(pth 'anr 'anr) ,a) ,rel)) anl))))
							(iand ,(pth 'anr 'anl) (Lsyl ,(snd (snd (snd sm))) anl)))))))))))))

		(theorem F abl_exitOld ((N V M class) (p r k set) (bound w set))
			#"abl_atSys N V M p k /\ (x_reg r x_rax = x_exitNr /\ xSet (x_reg r x_rdi)) -> E. w pr (elf_state p r k) w e. elf_step N"
			(let ((a (at-sys 'anl)))
				`(!! abpD_putD w (Lsyl abpD_prSet (La1i ,set0)) (mpbird (Lsyl ylElL (Lsyl congr_pr (iand ,same anr))) (Lsyl
					(Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lmpd (Lsyl ,(pth 'anl 'anl) ,a) (Lmpd (Lsyl ,(pth 'anr 'anl 'anr) ,a)
						(Lmpd (Lsyl ,(pth 'anr 'anl 'anl) ,a) (Lsyl abp_pExit (Lsyl ,(pth 'anl 'anr) ,a))))))) anl)))))
		(theorem F pub abl_exitHas ((N V M class) (p r k set) (bound w set))
			#"abl_atSys N V M p k /\ (x_reg r x_rax = x_exitNr /\ xSet (x_reg r x_rdi)) -> E. w pr (elf_state p r k) w e. elf_regStep N"
			`(Lsyl ,newly (!! abl_exitOld w)))
		(theorem F pub abl_exitStep ((N V M class) (p r k e c set))
			#"abl_atSys N V M p k /\ (x_reg r x_rax = x_exitNr /\ xSet (x_reg r x_rdi)) -> pr (elf_state p r k) (pr e c) e. elf_regStep N -> e = linux_amd64_exitEvent (x_reg r x_rdi) /\ c = mz"
			(let ((a (at-sys '(Lsyl anl anl))))
				`(exp (Lmpd (Lsyl (!! abl_onlyAt w ,set3 (xSetP xSetS xSetS)) (iand (Lsyl (!! abl_exitOld w) anl) anr))
					(Lmpd ,(pth 'anl 'anr 'anl) (Lmpd (Lsyl ,(pth 'anl 'anl) ,a) (Lsyl abx_exitStep (Lsyl ,(pth 'anr 'anl 'anr) ,a))))))))))
