# Stores into the code have no step, those of what is there already either
(define-library (backend amd64-baseline proof readonly)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne bkM-add bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx lib context) tr sym)
		(only (backend amd64-bootstrap proof sx lits) nat suc lt)
		(prefix (only (backend amd64-bootstrap proof progsub) F) backend/amd64-bootstrap/proof/progsub:)
		(prefix (only (backend amd64-baseline proof baseop) F) backend/amd64-baseline/proof/baseop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/readonly"))
		(import-unit F backend/amd64-baseline/proof/baseop:F)
		(import-unit F backend/amd64-bootstrap/proof/progsub:F)
		(define F (congr-lemmas F '((abl_call 2 #t))))
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (elim vs e) `(Lcom12 ,(binds 'eex vs `(Lcom12 (exp ,e)))))
		(define (g d p) `(Lsyl ,p ,(up d)))
		(define (put x p e) `(!! abl_put ,x ,p ,e))
		(define set3 '(xSetP xSetS (xSetP xSetS xSetS)))
		(define set0 '(xSetN pZeroNat))

		(theorem F pub abl_sameStore ((N A W X class) (k set) (bound m set))
			#"pNat A /\ mem_raw_loadRel k A W X -> E. m (mem_raw_storeRel k A W X m /\ elf_image m N = elf_image k N)"
			(let ((is (tr (pth 'anl 'anr 'anr 'anr) (cg 'congr_seq_write same same (sym (pth 'anl 'anl 'anr 'anr 'anr)) same))))
				`(Lmpd (sylc (!! abp_storeSet m xSetS) anl (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl))) (!! eximd m (exp (iand anr
					(!! abp_sliceSame t i b j (bitrd (Lsyl xEdgeC ,is) (seq_writeSelfAt ,(pth 'anl 'anl 'anl))))))))))
		(theorem F abl_codeOut ((K N A W class) (a set)) #"paLT mz W /\ (A = a /\ seq_win u400000 N a) -> ~ mem_raw_readable (elf_data K N) A W"
			`(mt2d ,(pth 'anr 'anr) (exp (Lsyl abp_dataWin (iand anr ,(put 'j `(La1i ,set0) `(iand
				(iand (sylc (!! natSet y) ,(n 0) ,(at 1 1)) (mpbird (Lsyl word_ltCongL ,(at 1 1)) ,(g 2 'anl)))
				,(tr `(sylc pAddEq ,(g 2 (pth 'anr 'anl)) ,(at 1 1)) '(La1i abl_add0)))))))))
		(theorem F abl_winNat ((N class) (a set)) #"seq_win u400000 N a -> pNat a"
			`(!! eex j (mpbid (Lsyl bNatCong anr) (sylc pAddNat ,(n #x400000) (Lsyl indNatCv ,(pth 'anl 'anl))))))

		# -- A step runs without the code

		(theorem F abl_notCall ((V P B class) (ne #"~ x_escape = B")) #"a64_at V P mz B -> ~ abl_call V P"
			`(mtd (La1i ne) (exp ,(tr (sym (pth 'anr 'anl)) (pth 'anl 'anr)))))
		(define only-ins #"~ abl_call (elf_image k N) p /\ cpu_ins (elf_image k N) p r k Q T M")
		(define on-data #"E. q E. s E. d cpu_ins (elf_image k N) p r (elf_data k N) q s d")
		(theorem F abl_runsBody ((N Q T M class) (p r k s0 t0 pa ra ka ea ua va set) (bound q s m d set))
			(string-append "((" only-ins #") /\ s0 = elf_state p r k) /\ ((s0 = elf_state pa ra ka /\ t0 = pr ea ua) /\ va = elf_image ka N) -> E. q E. s E. m (ua = elf_state q s m /\ ((ea = mz /\ ((cpu_ins va pa ra ka q s m \/ cpu_reg va pa ra ka q s m) /\ E. d (cpu_ins va pa ra (elf_data ka N) q s d \/ cpu_reg va pa ra (elf_data ka N) q s d)) \/ x_trap va pa q /\ elf_syscall ka ra s m ea) /\ elf_image m N = va)) \/ x_sysPrefix va pa /\ (x_reg ra x_rax = x_exitNr /\ (ea = linux_amd64_exitEvent (x_reg ra x_rdi) /\ ua = mz)) -> " on-data)
			(let* ((e1 (tr (sym (pth 'anl 'anr)) (pth 'anr 'anl 'anl)))
					(i1 `(xInjD xSetS (xSetP xSetS xSetS) xSetS (xSetP xSetS xSetS) ,e1))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(code (tr (pth 'anr 'anr) (cg 'congr_bytes_slice (sym (snd i2)) same same)))
					# G /\ (va = the code /\ (p = pa /\ (r = ra /\ k = ka))) from here on
					(va (λ (d) (g d (pth 'anr 'anl)))) (pa (λ (d) (sym (g d (pth 'anr 'anr 'anl)))))
					(ra (λ (d) (sym (g d (pth 'anr 'anr 'anr 'anl))))) (data (λ (d) `(Lsyl abp_elfDataC ,(sym (g d (pth 'anr 'anr 'anr 'anr))))))
					(ins `(mpbid (Lsyl abp_insC (iand (iand ,(va 2) ,(pa 2)) (iand ,(ra 2) ,(data 2)))) anr))
					(reg `(mpbid ,(cg 'congr_cpu_reg (va 2) (pa 2) (ra 2) (data 2) same same same) anr))
					# without the hypotheses that bind d
					(hit `(sylc (!! eximd d (exp (Lmpd anr (eord (exp ,ins)
						(exp (sylc absurd (Lsyl anl (Lsyl abl_apart ,reg)) ,(g 2 (pth 'anl 'anl 'anl 'anr)))))))) ,(up 2) ,(pth 'anr 'anr 'anr)))
					(call (λ (d p) `(sylc absurd ,(g d (pth 'anl 'anl 'anl 'anl)) (mpbid ,(cg 'congr_abl_call (va d) (pa d)) ,p))))
					(goes (binds 'eximd '(q s) (elim '(m) `(Lmpd ,(pth 'anr 'anr 'anl) (eord (exp ,hit) (exp ,(call 2 `(Lsyl abl_trapCall ,(pth 'anr 'anl)))))))))
					(exit `(exp ,(call 1 `(Lsyl abl_sysCall ,(pth 'anr 'anl))))))
				`(Lmpd (iand ,code (iand ,(fst i1) ,i2)) (exp (eord ,goes ,exit)))))
		(theorem F abl_runsData ((N Q T M class) (p r k set) (bound w q s d set))
			(string-append only-ins #" -> E. w pr (elf_state p r k) w e. elf_regStep N -> " on-data)
			(let ((body (elim '(pa ra ka ea ua va) `(sylc (!! abl_runsBody q s m d) (iand anl ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))
				(elim '(w) `(Lmpd (Lsyl (!! xRelE sa ta ,set3 xSetS) anr)
					(Lsyl ,(elim '(sa ta) `(sylc ,body (iand anl ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anr))) anl)))))
		(theorem F abl_oldHas ((N class) (p r k set) (bound w set))
			#"E. w pr (elf_state p r k) w e. elf_step N -> E. w pr (elf_state p r k) w e. elf_regStep N"
			(let ((at-a `(!! exeqd w (Lsyl ylElL ,(cg 'congr_pr 'anr same)))))
				`(ax_mp tru (!! opsUse a (La1i ,set3) (mpbid (imeqd ,at-a ,at-a) (La1i (!! eximi w abl_more)))))))
		(def F pub abl_refused ((N class) (p r k set) (dummy q s m w set)) wff
			#"E. q E. s E. m (cpu_ins (elf_image k N) p r k q s m /\ elf_image m N = elf_image k N) /\ (~ E. w pr (elf_state p r k) w e. elf_step N /\ ~ E. w pr (elf_state p r k) w e. elf_regStep N)")
		(theorem F abl_refuse ((N class) (p r k set) (bound q2 s2 m2 q s d w set))
			(string-append #"(~ abl_call (elf_image k N) p /\ E. q2 E. s2 E. m2 (cpu_ins (elf_image k N) p r k q2 s2 m2 /\ elf_image m2 N = elf_image k N)) /\ ~ " on-data " -> abl_refused N p r k")
			(let ((no `(mtd anr (sylc ,(elim '(q2 s2 m2) `(Lsyl (!! abl_runsData w q s d) (iand anl ,(pth 'anr 'anl)))) ,(pth 'anl 'anl) ,(pth 'anl 'anr)))))
				`(iand ,(pth 'anl 'anr) (iand (mtd ,no (La1i (!! abl_oldHas w))) ,no))))

		# -- The 2 stores

		(define q-set `(Lsyl abl_natSet (sylc pAddNat ,(pth 'anl 'anl) ,(n 2))))
		(define (ex-ins qs e) (put 'q qs (put 's '(La1i xSetS) (put 'm '(La1i xSetS) e))))
		(define win (pth 'anr 'anl))
		(define load (pth 'anr 'anr 'anr))
		(define (stored e) `(Lmpd (Lsyl (!! abl_sameStore m2) (iand (Lsyl abl_winNat ,(snd win)) ,load)) ,(elim '(m2) e)))
		# no run without the code: X at C /\ `cpu_ins` there proves that the W octets stored to are mapped
		(define (no-data w x) `(mtd (Lsyl abl_codeOut (iand (La1i ,(lt 0 w)) ,win)) ,(elim '(q1 s1 d) x)))
		(theorem F pub abl_refusedOctet ((N class) (p r k a o set))
			#"(pNat p /\ (a64_at (elf_image k N) p mz cpu_x88 /\ a64_at (elf_image k N) p u1 cpu_x08)) /\ ((x_reg r x_rax = a /\ seq_win u400000 N a) /\ (paRem (x_reg r x_rcx) word_mod8 o /\ mem_raw_loadRel k a u1 o)) -> abl_refused N p r k"
			(let ((store `(orrd (orld (orrd (orrd (iand ,(g 4 (pth 'anl 'anr)) (iand (iand ,(at 4 2) ,(at 4 3)) ,(put 'o2 '(La1i xSetS) `(iand
						(mpbird ,(cg 'congr_paRem same same (at 5 5)) ,(g 5 (pth 'anr 'anr 'anl)))
						(mpbird ,(cg 'congr_mem_raw_storeRel same (g 5 (fst win)) same (at 5 5) (at 5 4)) ,(fst (at 5 1)))))))))))))
				`(Lsyl (!! abl_refuse q s m q1 s1 d w) (iand (iand (Lsyl (abl_notCall ,(bkM-ne 15 136)) ,(pth 'anl 'anr 'anl))
						,(stored (ex-ins (g 1 q-set) `(iand ,store ,(tr (cg 'congr_bytes_slice (at 4 4) same same) (snd (at 4 1)))))))
					,(no-data 1 `(Lsyl (!! eex o2 ,(pth 'anr 'anl 'anr)) ,(snd (snd `(sylc abp_storeClOf ,(pth 'anl 'anl 'anr 'anl) anr)))))))))

		(define word-at #"(pNat p /\ ((a64_at (elf_image k N) p mz x_rexW /\ a64_at (elf_image k N) p u1 cpu_x83) /\ (a64_at (elf_image k N) p u2 cpu_x43 /\ (a64_at (elf_image k N) p (Tb1 u1) mz /\ a64_at (elf_image k N) p u4 mz)))) /\ ((x_reg r cpu_rbx = a /\ seq_win u400000 N a) /\ (paLT a word_mod64 /\ mem_raw_loadRel k a u8 x))")
		(theorem F abl_wordRm ((N class) (p r k a x set)) (string-append word-at " -> abl_rm0 (elf_image k N) p r cpu_x83")
			`(iand (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr 'anl) (mpbird ,(cg 'congr_a64_at same same `(La1i ,(suc 2)) same) ,(pth 'anl 'anr 'anr 'anr 'anl))))
				(mpbird (Lsyl congr_x_word ,(fst win)) (iand (Lsyl abl_winNat ,(snd win)) ,(pth 'anr 'anr 'anl)))))
		# the address in `ADD qword [rbx], imm`; the octets are not those of CMP
		(theorem F abl_addAt ((V P R A X N class)) #"abl_rm0 V P R cpu_x83 /\ cpu_immOp V P R mz A X N -> x_reg R cpu_rbx = A"
			(let ((ea (pth 'anr 'anr 'anl 'anl)))
				`(Lmpd anr ,(elim '(w j) (sym (fst `(Lsyl abl_rm0Of (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anl 'anl 'anl) ,(put 'i '(La1i xSetS) `(iand
					(mpbird ,(cg 'congr_cpu_ea same same same same same same same (at 1 1)) ,(g 1 ea)) (sylc pAddEq ,same ,(sym (at 1 1))))))))))))))
		(define (ne-oct base) `(mtd (La1i ,(bkM-ne (+ base 59) 67)) (exp (sylc Teqtr3
			,(tr `(Taddeq2d ,(tr `(Lsyl Taddeq1 (La1i ,(bkM-mul 8 7))) `(La1i ,(bkM-add 56 3)))) `(La1i ,(bkM-add base 59))) anr))))
		(theorem F abl_cmpNot ((V P R A X N class)) #"a64_at V P u2 cpu_x43 -> ~ cpu_immOp V P R (Tb1 (Tb1 u1)) A X N"
			`(Lsyl inot (exp (Lmpd anr ,(elim '(w j) `(sylc absurd (Lsyl abp_eaNot (iand (iand ,(ne-oct 64) ,(ne-oct 128)) ,(pth 'anl 'anl))) ,(pth 'anr 'anr 'anl 'anl)))))))

		(theorem F pub abl_refusedWord ((N class) (p r k a x set)) (string-append word-at " -> abl_refused N p r k")
			(let* ((rm0 'abl_wordRm) (i0 (pth 'anl 'anr 'anr 'anr 'anr))
					(word `(Lsyl abp_bitsWord ,(pth 'anr 'anr 'anr 'anr 'anl)))
					(rm `(Lsyl abl_rm0I (iand ,(g 8 rm0) ,(tr (at 8 6) (sym (g 8 (fst win)))))))
					(to (snd (at 10 10)))
					(zero (tr (cg 'congr_x_byte same (sym to)) (snd (g 10 i0))))
					(imm `(orld (iand ,(at 10 9) (iand (mpbid ,(cg 'congr_x_fetch same to) ,(fst (g 10 i0)))
						(orld (iand (mpbird (Lsyl word_ltCongL ,zero) (La1i ,(lt 0 128))) ,(tr (at 10 8) (sym zero))))))))
					(immop (put 'w `(Lsyl abl_natSet ,(n 1)) `(Lmpd ,(snd (g 1 rm)) (!! eximd j (exp (iand
						(iand ,(g 10 (pth 'anl 'anr 'anl 'anl)) (orld (iand ,(at 10 9) ,(g 10 (pth 'anl 'anr 'anl 'anr)))))
						(iand (iand ,(fst (at 10 10)) ,imm) ,(tr (at 10 3) `(sylc pAddEq ,to ,(sym (at 10 9)))))))))))
					(sum (tr `(Lsyl bkM_wrapCong (sylc pAddEq ,(at 8 7) ,(at 8 8))) (g 8 `(sylc abp_wrapId ,(fst word) ,(snd word)))))
					(flags (put 'f `(La1i ,set0) `(iand (mpbird (Lsyl congr_x_word ,(at 9 9)) (La1i (iani ,(nat 0) ,(lt 0 #x10000000000000000))))
						(mpbird ,(cg 'congr_x_movEffect same (at 9 4) same (at 9 9)) ,(at 9 2)))))
					(add (put 'a2 '(La1i xSetS) (put 'x2 '(La1i xSetS) (put 'y2 `(La1i ,set0) `(orld (iand
						(iand ,immop (mpbird ,(cg 'congr_mem_raw_loadRel same (at 8 6) same (at 8 7)) ,(g 8 load)))
						(iand (mpbird ,(cg 'congr_mem_raw_storeRel same (at 8 6) same sum (at 8 5)) ,(fst (at 8 1))) ,flags)))))))
					(mapped `(mpbird ,(cg 'congr_mem_raw_readable same `(Lsyl abl_addAt (iand ,(g 3 rm0) ,(pth 'anr 'anl 'anl))) same) ,(pth 'anr 'anl 'anr 'anl 'anr)))
					(imm-of `(sylc abp_imm8Of ,(pth 'anl 'anl 'anr 'anl) anr)))
				(with-dummies (f1 f2)`(Lsyl (!! abl_refuse q s m q1 s1 d w) (iand (iand (Lsyl (abl_notCall ,(bkM-ne 15 72)) ,(pth 'anl 'anr 'anl 'anl))
						,(stored `(Lmpd (La1i (!! abp_movSet s2 xSetS (xSetN ,(nat 16)) ,set0)) ,(elim '(s2)
							(ex-ins (g 2 `(Lsyl abl_natSet (sylc pAddNat (sylc pAddNat ,(pth 'anl 'anl) ,(n 4)) ,(n 1))))
								`(iand (orld (orrd (orld (orld ,add)))) ,(tr (cg 'congr_bytes_slice (at 5 5) same same) (snd (at 5 1)))))))))
					,(no-data 8 `(Lmpd ,imm-of ,(elim '(a2 x2 y2) `(Lmpd anr (eord (exp ,mapped)
						(exp (sylc absurd (Lsyl abl_cmpNot ,(g 3 (pth 'anl 'anr 'anr 'anl))) ,(pth 'anr 'anl 'anl)))))))))))))))
