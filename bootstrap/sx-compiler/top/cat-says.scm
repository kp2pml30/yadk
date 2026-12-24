# What the ELF of cat does, from the facts of 1 run of the SX compiler
(define-library (bootstrap sx-compiler top cat-says)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(prefix (only (bootstrap sx-compiler top says) F) bootstrap/sx-compiler/top/says:)
		(prefix (only (bootstrap sx-compiler top cat) F) bootstrap/sx-compiler/top/cat:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/cat-says"))
		(import-unit F bootstrap/sx-compiler/top/says:F)
		(import-unit F bootstrap/sx-compiler/top/cat:F)
		(theorem F local catGivesAt ((X class)) #"sx_isList sxt_Nat X -> sxm_gives (srd_prog cat_prog) (slk_val cat_prog_table X) (slk_val cat_prog_table (sx_ok X))"
			'(!! scs_givesAt x catGives cat_mainEq))
		(theorem F pub cat_says
			((Text Elf X class) (bound i set) (h b set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some cat_prog"))
			#"sx_isList abs_byte X -> (h ec. elf_regTraces (sxd_bytes Elf) /\ i = sxd_bytes X) /\ (io_in h i /\ io_out h b) -> (~ b = mz -> io_allRead h /\ io_starts i b) /\ ((io_exits h mz -> io_allRead h /\ b = i) /\ ~ io_exits h u1)"
			(let ((octets '(Lsyl abs_octSeq anl)))
				`(exp (mpbird (Lsyl scsWroteCg ,(snd (fst 'anr)))
					(sylc (!! scs_ok i cat_io (scs_run t r p))
						(iand (iand ,(fst octets) (iand ,(fst octets) (Lsyl x_seqView ,(snd octets)))) (Lsyl catGivesAt ,(fst octets))) anr)))))))
