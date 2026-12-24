# The certified ELF of cat does what its exported main says
(define-library (bootstrap sx-compiler top cat)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(prefix (only (bootstrap sx-compiler top link) F) bootstrap/sx-compiler/top/link:)
		(prefix (only (frontend sx link pilot cat) F) frontend/sx/link/pilot/cat:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/cat"))
		(import-unit F bootstrap/sx-compiler/top/link:F)
		(import-unit F frontend/sx/link/pilot/cat:F)

		(define (at c n) `(mEqTr ,c (ax_mp ,n anr)))
		(theorem F pub cat_io () #"slk_io cat_prog_table"
			`(iani cat_prog_names
				(iani (iani (iani ,(at 'cat_prog_c_Z 'cat_prog_n0) ,(at 'cat_prog_c_B0 'cat_prog_n1))
						(iani ,(at 'cat_prog_c_B1 'cat_prog_n2) ,(at 'cat_prog_c_Nil 'cat_prog_n3)))
					(iani ,(at 'cat_prog_c_Cons 'cat_prog_n4) ,(at 'cat_prog_c_ok 'cat_prog_n5)))))
		(theorem F pub cat_res ((X class)) #"sx_isList sxt_Nat X -> slk_res (cat_main X)" 'slk_resOk)
		(theorem F local catGives ((x set)) #"sx_isList sxt_Nat x -> sxm_gives (srd_prog cat_prog) (slk_val cat_prog_table x) (slk_val cat_prog_table (cat_main x))"
			`(!! opsUse v (La1i slk_valSet)
				(mpbid (Lsyl srdGivesC (iand ,refl anr)) (mpbird (Lsyl cat_prog_gives anl) anr))))
		(theorem F pub cat_correct ((T E class) (bound x d i set))
			#"(sx_isList abs_byte T /\ sxv_main T = sx_ok E) /\ (sxt_text (sxd_bytes T) d /\ ex_program d = sx_Some cat_prog) -> refines (elf_regTraces (sxd_bytes E)) (io_traces i (slk_out x (cat_main x) i))"
			'(slk_correct cat_io catGives cat_res))))
