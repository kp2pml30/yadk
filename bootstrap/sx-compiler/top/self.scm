# The certified ELF of the SX compiler does what its function `sxv_main` says
(define-library (bootstrap sx-compiler top self)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(prefix (only (bootstrap sx-compiler top link) F) bootstrap/sx-compiler/top/link:)
		(prefix (only (bootstrap sx-compiler link main) F) bootstrap/sx-compiler/link/main:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/self"))
		(import-unit F bootstrap/sx-compiler/top/link:F)
		(import-unit F bootstrap/sx-compiler/link/main:F)

		(define (at c n) `(mEqTr ,c (ax_mp ,n anr)))
		(theorem F pub self_io () #"slk_io sxv_prog_table"
			`(iani sxv_prog_names
				(iani (iani (iani ,(at 'sxv_prog_c_Z 'sxv_prog_n0) ,(at 'sxv_prog_c_B0 'sxv_prog_n1))
						(iani ,(at 'sxv_prog_c_B1 'sxv_prog_n2) ,(at 'sxv_prog_c_Nil 'sxv_prog_n3)))
					(iani ,(at 'sxv_prog_c_Cons 'sxv_prog_n4) ,(at 'sxv_prog_c_ok 'sxv_prog_n5)))))
		(theorem F local selfRes ((X class)) #"sx_isList sxt_Nat X -> slk_res (sxv_main X)" '(Lsyl slk_resResult sxv_mainTy))
		(theorem F local selfGives ((x set)) #"sx_isList sxt_Nat x -> sxm_gives (srd_prog sxv_prog) (slk_val sxv_prog_table x) (slk_val sxv_prog_table (sxv_main x))"
			`(!! opsUse v (La1i slk_valSet)
				(mpbid (Lsyl srdGivesC (iand ,refl anr)) (mpbird (Lsyl sxv_prog_gives anl) anr))))
		(theorem F pub self_correct ((T E class) (bound x d i set))
			#"(sx_isList abs_byte T /\ sxv_main T = sx_ok E) /\ (sxt_text (sxd_bytes T) d /\ ex_program d = sx_Some sxv_prog) -> refines (elf_regTraces (sxd_bytes E)) (io_traces i (slk_out x (sxv_main x) i))"
			'(slk_correct self_io selfGives selfRes))))
