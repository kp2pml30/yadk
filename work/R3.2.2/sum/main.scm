# Transpiled once from R3.2.2/sum/main.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum main)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 sum image) F) R3.2.2/sum/image:)
		(prefix (only (R3.2.2 sum src) F) R3.2.2/sum/src:)
		(prefix (only (R3.2.2 bk main) F) R3.2.2/bk/main:))
	(export F)
	(begin
		(define F (unit "R3.2.2/sum/main"))
		(import-unit F R3.2.2/sum/image:F)
		(import-unit F R3.2.2/sum/src:F)
		(import-unit F R3.2.2/bk/main:F)
		(theorem F sx_ok () #"bk_ok sx_L"
			'(iani sx_src sx_wrOk))
		(theorem F pub sx_compile () #"bk_compile sx_L = bk_okv sx_elf"
			'(bi2i bk_okIff (iani sx_ok (Teqcom sx_image))))
		(theorem F pub sx_elfOk () #"x_elf sx_elf /\ (x_start sx_elf x_entry /\ x_state sx_elf x_entry mz)"
			'(bk_elf sx_compile))
		# Every run of the literal ELF from a loaded start that makes the Linux `exit` emits nothing and exits with status 1
		(theorem F pub sx_runs ((p r tr bit set))
			#"x_start sx_elf p -> x_state sx_elf p r -> a64_run sx_elf p r tr bit -> zEmpty tr /\ bit = u1"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((ref
							'(Lmpd (Lsyl anr anl)
								(Lmpd (Lsyl anlr anl) (Lmpd (Lsyl anll anl) (Lmpd anr (La1i (bk_refines sx_compile))))))))
					`(exp
						(exp
							(!! opsUse c0 (La1i (!! bk_initExists c0))
								(iand (Lsyl anl ,ref) (mEqTrd (Lmpd (Lsyl anr ,ref) (Lsyl sx_srcExit anr)) (La1i (Teqcom bk_u1c1))))))))))
		# Every reachable configuration of the literal ELF steps or is the Linux `exit`
		(theorem F pub sx_live ((p r tr n t set) (bound t2 q s bit set))
			#"x_start sx_elf p -> x_state sx_elf p r -> a64_reach sx_elf p r tr n t -> E. t2 iterEdge t t2 (a64_step sx_elf) \/ E. q E. s E. bit (a64_cfg q s tr t /\ x_exitStep sx_elf q s bit)"
			'(bk_live sx_compile))))
