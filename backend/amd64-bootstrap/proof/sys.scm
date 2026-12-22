# A call of `elf_syscall` by its number in rax: read, write or mmap
(define-library (backend amd64-bootstrap proof sys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (model linux elf) F) model/linux/elf:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sys"))
		(import-unit F model/linux/elf:F)
		# the call numbered N, of the calls read, write and mmap numbered 0, 1 and 9
		(define (call n)
			(let* ((no (λ (m) `(exp @ sylc absurd (La1i ,(bkM-ne n m)) (sylc Teqtr3 (Lsyl anl anl) (Lsyl anl anr)))))
					(arm (λ (m) (if (= m n) '(exp (Lsyl anr anr)) (no m)))))
				`(exp @ iand (Lsyl anl anr) @ Lmpd (Lsyl anr anr) @ eord (eord ,(arm 0) ,(arm 1)) ,(arm 9))))
		(theorem F pub abp_sysRead ((K R S K2 E class))
			#"x_reg R x_rax = mz -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ linux_amd64_readRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E"
			(call 0))
		(theorem F pub abp_sysWrite ((K R S K2 E class))
			#"x_reg R x_rax = u1 -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ (linux_amd64_writeRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) E /\ K2 = K)"
			(call 1))
		(theorem F pub abp_sysMmap ((K R S K2 E class))
			#"x_reg R x_rax = Tb1 u4 -> elf_syscall K R S K2 E -> x_callEffect R S (x_reg S x_rax) /\ (elf_mmapAsk R /\ (linux_amd64_mmapRel K (x_reg R x_rsi) (x_reg S x_rax) K2 /\ E = mz))"
			(call 9))))
