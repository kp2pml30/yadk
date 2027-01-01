(define-library (backend baseline proof elf-finish-file)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-prologue) F) backend/baseline/proof/elf-finish-prologue:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-file"))
		(import-unit F backend/baseline/proof/elf-finish-prologue:F)

		(theorem F ef_bounds ((Q wff) (X N class) (n #"Q → pNat N") (e #"Q → x_len X = N")
				(l #"Q → ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2))))))") (u #"Q → ¬ paLT blc_most N"))
			#"Q → paLT elf_entry (x_addr (x_len X)) ∧ ¬ paLT elf_codeEnd (x_addr (x_len X))"
			(proof
				(a #"pNat N ∧ ¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) → paLT elf_entry (x_addr N)" (by lia :cert ((0 1))))
				(b #"pNat N ∧ ¬ paLT blc_most N → ¬ paLT elf_codeEnd (x_addr N)" (by lia :cert ((0 1))))
				(c #"x_len X = N → (paLT elf_entry (x_addr (x_len X)) ∧ ¬ paLT elf_codeEnd (x_addr (x_len X)) ↔ paLT elf_entry (x_addr N) ∧ ¬ paLT elf_codeEnd (x_addr N))" (by congr))
				(mpbird (Lsyl c e) (iand (Lsyl a (iand n l)) (Lsyl b (iand n u))))))

		(theorem F pub ef_file ((M Out N class))
			#"((yi_memory M ∧ ya_area M Out N) ∧ (¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) ∧ ¬ paLT blc_most N)) ∧ (ef_header M Out ∧ (yw_get M (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) = N ∧ yw_get M (pAdd Out (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = N)) → elf_file (bytes_slice M Out N) ∧ abp_kPro (bytes_slice M Out N) elf_entry"
			(let* ((m '(Lsyl anll anl)) (a '(Lsyl anlr anl)) (l '(Lsyl anrl anl)) (u '(Lsyl anrr anl))
					(seq `(sylc ya_area_octets ,m ,a))
					(bounds `(ef_bounds (anrd (anld (Lsyl ya_area_size ,a))) (Lsyl x_seqLength ,seq) ,l ,u))
					(fields `(ef_file_fields ,m ,a ,l anrl (Lsyl anl anrr) (Lsyl anr anrr))))
				`(iand (iand (iand (Lsyl x_seqView ,seq) (anld ,fields)) (iand (anrd ,fields) ,bounds))
					(ef_prologue ,m ,a ,l anrl))))
		(theorem F pub ef_file_of_start ((M Out N class))
			#"((yi_memory M ∧ ya_area M Out N) ∧ (¬ paLT N (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))) ∧ ¬ paLT blc_most N)) ∧ (ys_header M Out ∧ (yw_get M (pAdd Out (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u4)))))) = N ∧ yw_get M (pAdd Out (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = N)) → elf_file (bytes_slice M Out N) ∧ abp_kPro (bytes_slice M Out N) elf_entry"
			'(Lsyl ef_file (iand anl (iand (Lsyl ef_header_of_start anrl) anrr))))
	))
