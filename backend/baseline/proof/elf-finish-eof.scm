(define-library (backend baseline proof elf-finish-eof)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-reads) F) backend/baseline/proof/elf-finish-reads:)
		(prefix (only (backend baseline proof start-front) F) backend/baseline/proof/start-front:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-eof"))
		(import-unit F backend/baseline/proof/elf-finish-reads:F)
		(import-unit F backend/baseline/proof/start-front:F)

		(theorem F ef_eof_count ((N class)) #"pNat N ∧ ¬ paLT u100000000 N → is_set (yw_sub u40 u100000000 N)"
			(proof
				(l #"pNat N ∧ ¬ paLT u100000000 N → paLT N u10000000000000000" (by lia :cert ((0 1))))
				(w #"pNat N ∧ ¬ paLT u100000000 N → yb_bits u40 N" (Lsyl rl_word (iand anl l)))
				(Lsyl yn_number (yl_word_nat (anld (Lsyl (!! ys_left k) (iand w anr)))))))
		(theorem F ef_input_last ((M In N H class) (h e set))
			#"H = pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h ∧ ys_holds mz M In N h → ef_out H mz"
			(proof
				(r #"ys_reads mz N (bytes_slice M In N) h → pNat N ∧ ef_out h mz" ef_reads)
				(n #"pNat N ∧ ¬ paLT u100000000 N → is_set (yw_sub u40 u100000000 N)" ef_eof_count)
				(z #"is_set mz" (xSetN pZeroNat))
				(q #"ys_holds mz M In N h → ef_out h mz ∧ is_set (yw_sub u40 u100000000 N)" (by taut r n (ys_holds mz M In N h)))
				(t #"ys_holds mz M In N h → ef_out (pr (linux_amd64_readEvent mz (yw_sub u40 u100000000 N) mz e) h) mz"
					(Lsyl ef_out_read (iand (iand (anld q) (La1i ioSeqNil)) (iand (iand (anrd q) (La1i z)) (La1i set_is_set)))))
				(mpbird (Lsyl ef_out_eq (iand anl (La1i mEqId))) (Lsyl t anr))))
		(theorem F pub ef_input_out ((M In N H class)) #"ys_input mz M In N H → ef_out H mz"
			'(!! eex h (!! eex e ef_input_last)))
	))
