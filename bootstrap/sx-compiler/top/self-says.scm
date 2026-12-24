# What the ELF of the SX compiler's own text does, from the facts of 1 run of the SX compiler
(define-library (bootstrap sx-compiler top self-says)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx-compiler top says) F) bootstrap/sx-compiler/top/says:)
		(prefix (only (bootstrap sx-compiler top self) F) bootstrap/sx-compiler/top/self:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/self-says"))
		(import-unit F bootstrap/sx-compiler/top/says:F)
		(import-unit F bootstrap/sx-compiler/top/self:F)
		(theorem F local selfGivesAt ((X class)) #"sx_isList sxt_Nat X -> sxm_gives (srd_prog sxv_prog) (slk_val sxv_prog_table X) (slk_val sxv_prog_table (sxv_main X))"
			'(!! scs_givesAt x selfGives sxv_mainEq))
		(theorem F pub self_runs
			((Text Elf X O class) (bound i set) (h b set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some sxv_prog"))
			#"sx_isList abs_byte X -> (h ec. elf_regTraces (sxd_bytes Elf) /\ i = sxd_bytes X) /\ (io_in h i /\ io_out h b) -> (sxv_main X = sx_ok O -> (~ b = mz -> io_allRead h /\ io_starts (sxd_bytes O) b) /\ ((io_exits h mz -> io_allRead h /\ b = sxd_bytes O) /\ ~ io_exits h u1)) /\ (sxv_main X = sx_err -> b = mz /\ (~ io_exits h mz /\ (io_exits h u1 -> io_allRead h)))"
			'(!! scs_compiler i self_io (scs_run t r p) selfGivesAt))
		(theorem F pub self_compiles
			((Text Elf X class) (bound d q i set) (h b set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some sxv_prog"))
			#"sx_isList abs_byte X -> (h ec. elf_regTraces (sxd_bytes Elf) /\ i = sxd_bytes X) /\ (io_in h i /\ io_out h b) -> io_exits h mz -> io_allRead h /\ E. q ((E. d (sxt_text i d /\ ex_program d = sx_Some q) /\ A. d (sxt_text i d -> ex_program d = sx_Some q)) /\ refines (elf_regTraces b) (sxm_traces (srd_prog q)))"
			'(!! scs_compiles d q i self_io (scs_run t r p) selfGivesAt))))
