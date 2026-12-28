# A call of `elf_syscall` by its number in rax
(define-library (backend amd64-bootstrap proof sys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (model linux elf) F) model/linux/elf:)
		(prefix (only (backend amd64-bootstrap proof asks) F) backend/amd64-bootstrap/proof/asks:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sys"))
		(import-unit F model/linux/elf:F)
		(import-unit F backend/amd64-bootstrap/proof/asks:F)
		# the call numbered N, of read, write, mmap and getdents64 numbered 0, 1, 9 and 217, and none of `linux_amd64_askRel` by NO-ASK
		(define (call n no-ask)
			(let* ((no (λ (m) `(exp @ sylc absurd (La1i ,(bkM-ne n m)) (sylc Teqtr3 (Lsyl anl anl) (Lsyl anl anr)))))
					(arm (λ (m) (if (= m n) '(exp (Lsyl anr anr)) (no m)))))
				`(exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ eord (eord (eord ,(arm 0) ,(arm 1)) ,(arm 9))
					(eord ,(arm 217) (exp @ sylc absurd (Lsyl ,no-ask (Lsyl anl anr)) (Lsyl anl anl))))))
		(theorem F pub abp_sysRead ((K R S K2 E class))
			#"x_reg R x_rax = mz -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ linux_amd64_readRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E"
			(call 0 'ask_noRead))
		(theorem F pub abp_sysWrite ((K R S K2 E class))
			#"x_reg R x_rax = u1 -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ (linux_amd64_writeRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) E /\ K2 = K)"
			(call 1 'ask_noWrite))
		(theorem F pub abp_sysMmap ((K R S K2 E class))
			#"x_reg R x_rax = Tb1 u4 -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ (elf_mmapAsk R /\ (linux_amd64_mmapRel K (x_reg R x_rsi) (x_reg S x_rax) K2 /\ E = mz))"
			(call 9 'ask_noMmap))
		(theorem F pub abp_sysList ((K R S K2 E class))
			#"x_reg R x_rax = linux_amd64_listNr -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ linux_amd64_listRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E"
			(call 217 'ask_noList))
		# C is the number of such a call, as some memory M has one
		(theorem F pub abp_sysAsk ((K R S K2 E M C X Y Z W V D class))
			#"linux_amd64_askRel M C X Y Z W V D -> x_reg R x_rax = C -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ (linux_amd64_askRel K (x_reg R x_rax) (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg R cpu_r10) (x_reg S x_rax) E /\ K2 = K)"
			(let ((no (λ (lemma) `(exp @ sylc absurd (Lsyl ,lemma (Lsyl anl (Lsyl anl anl))) (mEqTrd (opsSym (Lsyl anr (Lsyl anl anl))) (Lsyl anl anr))))))
				`(exp @ exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ eord (eord (eord ,(no 'ask_noRead) ,(no 'ask_noWrite)) ,(no 'ask_noMmap))
					(eord ,(no 'ask_noList) (exp anr)))))))
