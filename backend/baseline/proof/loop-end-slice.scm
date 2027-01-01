(define-library (backend baseline proof loop-end-slice)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-entries) F) backend/baseline/proof/loop-end-entries:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-slice"))
		(import-unit F backend/baseline/proof/loop-end-entries:F)

		(theorem F pub lce_slice ((N H K class))
			#"yi_memory N ∧ ya_area N H K → (is_set (bytes_slice N H K) ∧ bytes_seq (bytes_slice N H K) K) ∧ (x_seq (bytes_slice N H K) ∧ x_len (bytes_slice N H K) = K)"
			(proof
				(s #"yi_memory N ∧ ya_area N H K → bytes_seq (bytes_slice N H K) K" (sylc ya_area_octets anl anr))
				(iand (iand (Lsyl (!! bytes_materialize x) s) s) (iand (Lsyl x_seqView s) (Lsyl x_seqLength s)))))
		(theorem F pub lce_slice_bounds ((N H P K class))
			#"(yi_memory N ∧ ya_area N H K) ∧ (P = pAdd H K ∧ paLT K blc_most) → x_seq (bytes_slice N H K) ∧ (¬ paLT (pAdd H (x_len (bytes_slice N H K))) P ∧ paLT (x_addr (x_len (bytes_slice N H K))) elf_codeEnd)"
			(proof
				(n #"yi_memory N ∧ ya_area N H K → pNat H ∧ pNat K" (anld (Lsyl ya_area_size anr)))
				(r #"pNat H ∧ pNat K → ¬ paLT (pAdd H K) (pAdd H K)" (Lsyl ordIrrefl (sylc pAddNat anl anr)))
				(e #"yi_memory N ∧ ya_area N H K → x_seq (bytes_slice N H K) ∧ x_len (bytes_slice N H K) = K" (anrd lce_slice))
				(c #"x_len (bytes_slice N H K) = K ∧ P = pAdd H K → (¬ paLT (pAdd H (x_len (bytes_slice N H K))) P ↔ ¬ paLT (pAdd H K) (pAdd H K))" (by congr anl anr))
				(d #"x_len (bytes_slice N H K) = K → (paLT (x_addr (x_len (bytes_slice N H K))) elf_codeEnd ↔ paLT (x_addr K) elf_codeEnd)" (by congr))
				(s #"pNat K ∧ paLT K blc_most → paLT (x_addr K) elf_codeEnd" lce_short)
				(by taut n r e c d s)))
	))
