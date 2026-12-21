# A step of the ELF machine at an instruction whose second octet is not that of `syscall`: a step of `cpu_ins`, silent,
# that leaves the code as it is
(define-library (backend amd64-bootstrap proof elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model linux elf) F) model/linux/elf:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:)
		(only (backend amd64-bootstrap proof cong) congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof cong) F) backend/amd64-bootstrap/proof/cong:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/elf"))
		(import-unit F backend/amd64-bootstrap/proof/cong:F)
		(import-unit F model/linux/elf:F)
		(import-unit F model/yair/bottom/example:F)
		(theorem F abp_imgC ((K M N class)) #"K = M -> elf_image K N = elf_image M N" (proof (by congr)))
		(theorem F abp_codeC ((V W P Q K class)) #"V = W /\ P = Q -> x_codeAt V P K = x_codeAt W Q K" (proof (by congr)))
		(theorem F abp_prC ((A B C D class)) #"A = C /\ B = D -> pr A B = pr C D" (proof (by congr)))
		(define F
			# the definitions below `cpu_ins` of class arguments, each after those of its value
			(congr-lemmas F
				'((x_word 1 #t) (x_reg 2 #f) (word_scaleGraph 1 #f) (pow2 1 #f) (yb_bits 2 #t) (seq_write 4 #f) (bytes_seq 2 #t)
					(bytes_slice 3 #f) (mem_raw_readable 3 #t) (mem_raw_writable 3 #t) (word_div 3 #t) (paRem 3 #t) (mem_raw_le 2 #f)
					(mem_raw_size 1 #t) (mem_raw_storeRel 5 #t) (cpu_push 5 #t) (x_offset 1 #f) (x_byte 2 #f) (x_addr 1 #f) (x_rx 2 #t)
					(x_fetch 2 #t) (a64_at 4 #t) (x_codeAt 3 #f) (x_fetchAt 3 #t) (cpu_four 3 #t) (x_digit 2 #f) (cpu_d4 3 #f)
					(cpu_sx 3 #t) (cpu_imm 5 #t) (cpu_pushI 7 #t) (mem_raw_loadRel 4 #t) (cpu_pop 4 #t) (cpu_ret 7 #t) (cpu_bit 3 #t)
					(cpu_cmpFlags 3 #t) (cpu_ea 8 #t) (cpu_rm 6 #t) (cpu_quad 7 #t) (cpu_movI 7 #t) (a64_pow2 1 #f) (cpu_shift 7 #t)
					(cpu_taken 2 #t) (cpu_kept 2 #t) (cpu_jcc 7 #t) (cpu_low8 4 #t) (cpu_setcc 7 #t) (cpu_movCl 7 #t) (cpu_xor 7 #t)
					(cpu_mov32 7 #t) (cpu_flagsAny 2 #t) (cpu_immOp 7 #t) (cpu_quadImm 7 #t) (cpu_storeCl 7 #t) (cpu_pushM 7 #t)
					(cpu_set2 6 #t) (cpu_popR 7 #t) (cpu_popM 7 #t) (cpu_movzx 7 #t))))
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
		# x_syscall = x_codeAt va pa u1 by SYS contradicts the octet of G, in a context of depth D
		(define (bad d sys)
			`(Lsyl (absurd ne) (mEqTrd ,sys (mEqTrd (Lsyl abp_codeC (iand ,(at d 5) (Lsyl Teqcom ,(fst (at d 4))))) ,(snd (up d))))))
		(theorem F pub abp_elfIns ((N B class) (p r k u set) (bound q r2 k2 set) (ne #"~ x_syscall = B"))
			#"a64_at (elf_image k N) p u1 B -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins (elf_image k N) p r k q r2 k2 /\ elf_image k2 N = elf_image k N))"
			(let* ((e1 `(sylc Teqtr3 ,(fst (at 3 2)) ,(fst (fst (at 3 3)))))
					(i1 `(xInjD xSetS ,set2 xSetS ,set2 ,e1))
					(i2 `(xInjD xSetS xSetS xSetS xSetS ,(snd i1)))
					(img `(mEqTrd ,(snd (at 4 3)) (Lsyl abp_imgC (Lsyl Teqcom ,(snd (snd (at 4 4)))))))
					(hit
						`(iand
							(mEqTrd (Lsyl Teqcom ,(snd (at 7 2)))
								(mEqTrd ,(snd (fst (at 7 3))) (Lsyl abp_prC (iand ,(fst (at 7 7)) ,(fst (at 7 6))))))
							(iand
								(mpbid
									(Lsyl abp_insC
										(iand (iand ,(at 7 5) (Lsyl Teqcom ,(fst (at 7 4))))
											(iand (Lsyl Teqcom ,(fst (snd (at 7 4)))) (Lsyl Teqcom ,(snd (snd (at 7 4)))))))
									,(snd (at 7 7)))
								(mEqTrd ,(snd (snd (at 7 6))) ,(at 7 5)))))
					(trap
						(split (fst (at 7 7))
							(bad 8 (fst (fst (snd (at 8 8)))))
							(bad 8 (snd (snd (fst (at 8 8)))))))
					(d1 `(!! eximd q (!! eximd r2 (!! eximd k2 (exp ,(split (fst (snd (at 6 6))) hit trap))))))
					(d2 `(exp ,(bad 6 (snd (snd (fst (at 6 6))))))))
				`(exp
					,(uses `(Lsyl (!! xRelE s t (xSetP xSetS ,set2) xSetS) ,(at 1 1)) '(s t)
						(uses-ante '(pa ra ka ea ua va)
							(note `(iand ,(fst i1) ,i2) (note img `(eord ,d1 ,d2))))))))))
