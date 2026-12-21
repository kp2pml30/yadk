# The ELF steps at the instructions of the backend's ops on cells
(define-library (backend amd64-bootstrap proof step)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-ne)
		(prefix (only (backend amd64-bootstrap proof cpu) F) backend/amd64-bootstrap/proof/cpu:)
		(prefix (only (backend amd64-bootstrap proof elf) F) backend/amd64-bootstrap/proof/elf:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/step"))
		(import-unit F backend/amd64-bootstrap/proof/cpu:F)
		(import-unit F backend/amd64-bootstrap/proof/elf:F)
		# the step of `abp_elfIns` at the second octet O is the one of the lemma STEP
		(define (lift step o)
			`(exp
				(Lmpd (sylc abp_elfIns (Lsyl (abp_notSys ,(bkM-ne 5 o)) (Lsyl anr (Lsyl anl anl))) anr)
					(!! eximd q (!! eximd r2 (!! eximd k2
						(exp
							(iand (Lsyl anl anr)
								(iand (sylc ,step (Lsyl anl anl) (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anr anr)))))))))))
		(theorem F pub abp_elfLd ((N class) (p r k u set) (bound q r2 k2 a x d set))
			#"(a64_at (elf_image k N) p mz x_rexW /\ a64_at (elf_image k N) p u1 cpu_x8B) /\ a64_at (elf_image k N) p u2 (Tb1 (Tb1 u10)) -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (E. a E. x E. d ((cpu_sx (x_codeAt (elf_image k N) p (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg r cpu_rbx) d) /\ q = pAdd p (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_loadRel k a u8 x /\ (x_movEffect r r2 x_rax x /\ k2 = k))) /\ elf_image k2 N = elf_image k N))"
			(lift 'abp_ldStep 139))
		(theorem F pub abp_elfAdd ((N class) (p r k u set) (bound q r2 k2 a x d set))
			#"(a64_at (elf_image k N) p mz x_rexW /\ a64_at (elf_image k N) p u1 cpu_x03) /\ a64_at (elf_image k N) p u2 (Tb1 (Tb1 u10)) -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (E. a E. x E. d ((cpu_sx (x_codeAt (elf_image k N) p (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg r cpu_rbx) d) /\ q = pAdd p (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_loadRel k a u8 x /\ (a64_arith r r2 x_rax (a64_wrap (pAdd (x_reg r x_rax) x)) /\ k2 = k))) /\ elf_image k2 N = elf_image k N))"
			(lift 'abp_addStep 3))
		(theorem F pub abp_elfSt ((N class) (p r k u set) (bound q r2 k2 a x d set))
			#"(a64_at (elf_image k N) p mz x_rexW /\ a64_at (elf_image k N) p u1 cpu_x89) /\ a64_at (elf_image k N) p u2 (Tb1 (Tb1 u10)) -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (E. a E. x E. d ((cpu_sx (x_codeAt (elf_image k N) p (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg r cpu_rbx) d) /\ q = pAdd p (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_storeRel k a u8 (x_reg r x_rax) k2 /\ r2 = r)) /\ elf_image k2 N = elf_image k N))"
			(lift 'abp_stStep 137))))
