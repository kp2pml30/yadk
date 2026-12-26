# A step of the ELF machine at an instruction whose first octet is not the escape, or whose second is not that of
# `syscall` or is not there: a step of
# `cpu_ins`, silent, that leaves the code as it is. At `syscall`: the call, or the exit
(define-library (backend amd64-bootstrap proof elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (model linux elf) F) model/linux/elf:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:)
		(prefix (only (backend amd64-bootstrap proof cpu) F) backend/amd64-bootstrap/proof/cpu:)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/elf"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F model/linux/elf:F)
		(import-unit F model/yair/bottom/example:F)
		(import-unit F backend/amd64-bootstrap/proof/cpu:F)
		(define F
			# the definitions below `cpu_ins` of class arguments, each after those of its value
			(congr-lemmas F
				'((pr 2 #f) (x_word 1 #t) (x_reg 2 #f) (word_scaleGraph 1 #f) (pow2 1 #f) (yb_bits 2 #t) (seq_write 4 #f) (bytes_seq 2 #t)
					(bytes_slice 3 #f) (mem_raw_readable 3 #t) (mem_raw_writable 3 #t) (word_div 3 #t) (paRem 3 #t) (mem_raw_le 2 #f)
					(mem_raw_size 1 #t) (mem_raw_storeRel 5 #t) (cpu_push 5 #t) (x_offset 1 #f) (x_byte 2 #f) (x_addr 1 #f) (x_rx 2 #t)
					(x_fetch 2 #t) (a64_at 4 #t) (x_codeAt 3 #f) (x_fetchAt 3 #t) (cpu_four 3 #t) (x_digit 2 #f) (cpu_d4 3 #f)
					(cpu_sx 3 #t) (cpu_imm 5 #t) (cpu_pushI 7 #t) (mem_raw_loadRel 4 #t) (cpu_pop 4 #t) (cpu_ret 7 #t) (cpu_bit 3 #t)
					(cpu_cmpFlags 3 #t) (cpu_ea 8 #t) (cpu_rm 6 #t) (cpu_quad 7 #t) (cpu_movI 7 #t) (a64_pow2 1 #f) (cpu_shift 7 #t)
					(cpu_taken 2 #t) (cpu_kept 2 #t) (cpu_jcc 7 #t) (cpu_low8 4 #t) (cpu_setcc 7 #t) (cpu_movCl 7 #t) (cpu_xor 7 #t)
					(cpu_mov32 7 #t) (cpu_flagsAny 2 #t) (cpu_immOp 7 #t) (cpu_quadImm 7 #t) (cpu_storeCl 7 #t) (cpu_pushM 7 #t)
					(cpu_set2 6 #t) (cpu_popR 7 #t) (cpu_popM 7 #t) (cpu_movzx 7 #t) (x_callEffect 3 #t) (linux_amd64_readRel 7 #t)
					(linux_amd64_writeRel 6 #t) (linux_amd64_mmapRel 4 #t) (elf_mmapAsk 1 #t) (elf_syscall 5 #t)
					(linux_amd64_listRel 7 #t) (linux_amd64_askRel 8 #t)
					(linux_amd64_exitEvent 1 #f))))
		(theorem F abp_insC ((V W P Q R T K M N S K2 class))
			#"(V = W /\ P = Q) /\ (R = T /\ K = M) -> (cpu_ins V P R K N S K2 <-> cpu_ins W Q T M N S K2)" (proof (by congr)))
		# A context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# CTX -> E. VS (A /\ B) -> Q from K: CTX /\ A -> B -> Q, so that no context has the bound names
		(define (uses-ante vs k)
			`(Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp (sylc ,k (iand anl (Lsyl anl anr)) (Lsyl anr anr)))) vs)))
		(define (uses path vs k) `(Lmpd ,path ,(uses-ante vs k)))
		(define (note p k) `(Lmpd ,p (exp ,k)))
		(define (split p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r))))
		(define set2 '(xSetP xSetS xSetS))
		(define set3 `(xSetP xSetS ,set2))
		# x_fetchAt va pa u1 by FETCH and x_syscall = x_codeAt va pa u1 by SYS contradict G, in a context of depth D
		(define (bad d fetch sys)
			(let ((eqs `(iand ,(at d 5) (iand (Lsyl Teqcom ,(fst (at d 4))) (La1i (! mEqId u1))))))
				`(sylc absurd ,(up d) (iand (mpbid (Lsyl congr_x_fetchAt ,eqs) ,fetch)
					(Lsyl Teqcom (mEqTrd ,sys (Lsyl congr_x_codeAt ,eqs)))))))
		# The step from `elf_state p r k`, by D1 where it goes on to `elf_state q r2 k2` (depth 6: the parts of the step at 3,
		# p r k are pa ra ka at 4, the code at 5, the step on at 6) and D2 where it exits
		(define (frame d1 d2)
			(let* ((e1 `(sylc Teqtr3 ,(fst (at 3 2)) ,(fst (fst (at 3 3)))))
					(i1 `(xInjD xSetS ,set2 xSetS ,set2 ,e1))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(img `(mEqTrd ,(snd (at 4 3)) (Lsyl congr_bytes_slice (iand (Lsyl Teqcom ,(snd (snd (at 4 4)))) (iand (La1i (! mEqId u400000)) (La1i (! mEqId N))))))))
				(with-dummies (d) `(exp
					,(uses `(Lsyl (!! xRelE s t (xSetP xSetS ,set2) xSetS) ,(at 1 1)) '(s t)
						(uses-ante '(pa ra ka ea ua va)
							(note `(iand ,(fst i1) ,i2) (note img `(eord ,d1 ,d2)))))))))
		# at depth D on from 6: u is <E, elf_state q r2 k2>, EV proving ea = E; the code after is the one before
		(define (u-is d ev)
			`(mEqTrd (Lsyl Teqcom ,(snd (at d 2))) (mEqTrd ,(snd (fst (at d 3))) (Lsyl congr_pr (iand ,ev ,(fst (at d 6)))))))
		(define (code-is d) `(mEqTrd ,(snd (snd (at d 6))) ,(at d 5)))
		# cpu_ins at 7 in p r k
		(define ins-of
			`(mpbid
				(Lsyl abp_insC
					(iand (iand ,(at 7 5) (Lsyl Teqcom ,(fst (at 7 4))))
						(iand (Lsyl Teqcom ,(fst (snd (at 7 4)))) (Lsyl Teqcom ,(snd (snd (at 7 4)))))))
				,(fst (snd (at 7 7)))))
		(theorem F pub abp_elfIns ((N class) (p r k u set) (bound q r2 k2 set))
			#"~ a64_at (elf_image k N) p u1 x_syscall -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins (elf_image k N) p r k q r2 k2 /\ elf_image k2 N = elf_image k N))"
			(let* ((hit `(iand ,(u-is 7 (fst (at 7 7))) (iand ,ins-of ,(code-is 7))))
					(trap
						(split (fst (at 7 7))
							(bad 8 (snd (fst (fst (fst (fst (at 8 8)))))) (fst (fst (snd (at 8 8)))))
							(bad 8 (snd (fst (fst (at 8 8)))) (snd (snd (fst (at 8 8)))))))
					(d1 `(!! eximd q (!! eximd r2 (!! eximd k2 (exp ,(split (fst (snd (at 6 6))) hit trap)))))))
				(frame d1 `(exp ,(bad 6 (snd (fst (fst (at 6 6)))) (snd (snd (fst (at 6 6)))))))))
		# the decoded mov at 8 has the opcode of syscall
		(define no-mov
			(let ((no (λ (v) `(Lsyl (absurd ,(bkM-ne 5 v)) ,(at 10 10)))))
				(split (snd (fst (fst (at 8 8)))) (split (at 9 9) (no 184) (no 186)) (split (at 9 9) (no 190) (no 191)))))
		# x_byte va pa = x_escape by BYTE contradicts G
		(define (esc d byte)
			`(sylc absurd ,(up d) (mEqTrd (opsSym (Lsyl congr_x_byte (iand ,(at d 5) (Lsyl Teqcom ,(fst (at d 4)))))) ,byte)))
		(theorem F pub abp_elfOne ((N class) (p r k u set) (bound q r2 k2 set))
			#"~ x_byte (elf_image k N) p = x_escape -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins (elf_image k N) p r k q r2 k2 /\ elf_image k2 N = elf_image k N))"
			(let* ((hit `(iand ,(u-is 7 (fst (at 7 7))) (iand ,ins-of ,(code-is 7))))
					(trap (split (fst (at 7 7)) no-mov (esc 8 (fst (snd (fst (at 8 8)))))))
					(d1 `(!! eximd q (!! eximd r2 (!! eximd k2 (exp ,(split (fst (snd (at 6 6))) hit trap)))))))
				(frame d1 `(exp ,(esc 6 (fst (snd (fst (at 6 6)))))))))
		(theorem F pub abp_elfSys ((N class) (p r k u set) (bound q r2 k2 e set))
			#"a64_at (elf_image k N) p mz x_escape /\ a64_at (elf_image k N) p u1 x_syscall -> pr (elf_state p r k) u e. elf_step N -> (E. q E. r2 E. k2 E. e (u = pr e (elf_state q r2 k2) /\ ((q = pAdd p u2 /\ elf_syscall k r r2 k2 e) /\ elf_image k2 N = elf_image k N))) \/ (x_reg r x_rax = x_exitNr /\ E. e (e = linux_amd64_exitEvent (x_reg r x_rdi) /\ u = pr e mz))"
			(let* (# the event ea is e, at 9
					(ev `(Lsyl Teqcom (Lsyl (bi2i mSetEq) ,(at 9 9))))
					(sys-eq `(Lsyl congr_elf_syscall
						(iand (Lsyl Teqcom ,(snd (snd (at 9 4))))
							(iand (Lsyl Teqcom ,(fst (snd (at 9 4)))) (iand (La1i (! mEqId r2)) (iand (La1i (! mEqId k2)) ,ev))))))
					(sys `(!! put e (Lcom12 (exp
						(iand ,(u-is 9 ev)
							(iand
								(iand (mEqTrd ,(snd (snd (snd (at 9 8)))) (Lsyl Taddeq1 (Lsyl Teqcom ,(fst (at 9 4)))))
									(mpbid ,sys-eq ,(snd (at 9 7))))
								,(code-is 9)))))))
					(d1 `(!! eximd q (!! eximd r2 (!! eximd k2 (exp
						,(split (fst (snd (at 6 6))) `(sylc absurd (Lsyl abp_sysNot ,(up 7)) ,ins-of) (split (fst (at 7 7)) no-mov sys)))))))
					(rx (λ (d j) `(Lsyl congr_x_reg (iand (Lsyl Teqcom ,(fst (snd (at d 4)))) (La1i (! mEqId ,j))))))
					# the exit event e at 7 is ea
					(ev7 `(Lsyl Teqcom (Lsyl (bi2i mSetEq) ,(at 7 7))))
					(exit-ev `(mEqTrd (opsSym ,ev7) (mEqTrd ,(fst (snd (snd (at 7 6)))) (Lsyl congr_linux_amd64_exitEvent ,(rx 7 'x_rdi)))))
					(u-ev `(mEqTrd (Lsyl Teqcom ,(snd (at 7 2)))
						(mEqTrd ,(snd (fst (at 7 3))) (Lsyl congr_pr (iand ,ev7 ,(snd (snd (snd (at 7 6)))))))))
					(d2 `(exp (Lsyl orr
						(iand (mEqTrd (Lsyl Teqcom ,(rx 6 'x_rax)) ,(fst (snd (at 6 6))))
							(!! put e (Lcom12 (exp (iand ,exit-ev ,u-ev)))))))))
				(frame `(syld ,d1 (La1i orl)) d2)))
		(theorem F pub abp_notSys ((V P B class) (ne #"~ x_syscall = B")) #"a64_at V P u1 B -> ~ a64_at V P u1 x_syscall"
			'(mtd (La1i ne) (exp (sylc Teqtr3 (Lsyl anr anr) (Lsyl anr anl)))))
		(theorem F pub abp_noFetch ((V P class)) #"~ x_fetchAt V P u1 -> ~ a64_at V P u1 x_syscall" '(ax_mp anl con3))))
