(define-library (backend baseline proof loop-end-ready)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-sizes) F) backend/baseline/proof/loop-end-sizes:)
		(prefix (only (backend baseline proof loop-end-head) F) backend/baseline/proof/loop-end-head:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-ready"))
		(import-unit F backend/baseline/proof/loop-end-sizes:F)
		(import-unit F backend/baseline/proof/loop-end-head:F)

		(theorem F lce_code_segment ((Q wff) (E K class) (h #"Q → lc_head E") (length #"Q → x_len E = K")
				(sizes #"Q → x_elfQuad E (pAdd x_elf78 u20) = K ∧ x_elfQuad E (pAdd x_elf78 (pAdd u20 u8)) = K"))
			#"Q → elf_segment E x_elf78 (Tb1 u2) u400000 (x_len E) (x_len E)"
			(proof
				(c #"Q → ((x_elfWord E x_elf78 = u1 ∧ x_elfWord E (pAdd x_elf78 u4) = Tb1 u2) ∧ (x_elfQuad E (pAdd x_elf78 u8) = mz ∧ x_elfQuad E (pAdd x_elf78 u10) = u400000)) ∧ (x_elfQuad E (pAdd x_elf78 (pAdd u10 u8)) = u400000 ∧ x_elfQuad E (pAdd x_elf78 (pAdd u20 u10)) = u1000)" (Lsyl anrr h))
				(iand (anld c) (iand (iand (Lsyl anrl c) (mEqTrd (anld sizes) (opsSym length)))
					(iand (mEqTrd (anrd sizes) (opsSym length)) (Lsyl anrr c))))))
		(theorem F pub lce_elf ((E K class))
			#"((bytes_seq E K ∧ lc_head E) ∧ (¬ paLT K blc_head_size ∧ paLT K blc_most)) ∧ (x_elfQuad E (pAdd x_elf78 u20) = K ∧ x_elfQuad E (pAdd x_elf78 (pAdd u20 u8)) = K) → elf_file E ∧ abp_kPro E elf_entry"
			(let* ((seq '(Lsyl anl anll)) (head '(Lsyl anr anll)) (n `(Lsyl bytes_nat ,seq)) (len `(Lsyl x_seqLength ,seq))
					(bounds `(ef_bounds ,n ,len (Lsyl anl anlr) (Lsyl ef_patch_limit (iand ,n (Lsyl anr anlr))))))
				`(iand (iand (iand (Lsyl x_seqView ,seq) (Lsyl anll ,head))
					(iand (iand (lce_code_segment ,head ,len anr) (Lsyl anrl ,head)) ,bounds)) (Lsyl anlr ,head))))
		(theorem F pub lce_ready ((M R H K class))
			#"(ef_patch M R H K ∧ (¬ paLT K blc_head_size ∧ paLT K blc_most)) ∧ (ya_area R H K ∧ lc_head (bytes_slice R H K)) → ef_ready M R H K"
			(proof
				(s #"(ef_patch M R H K ∧ (¬ paLT K blc_head_size ∧ paLT K blc_most)) ∧ (ya_area R H K ∧ lc_head (bytes_slice R H K)) → bytes_seq (bytes_slice R H K) K" (sylc ya_area_octets (Lsyl anl anll) anrl))
				(iand anll (iand anlr (iand s (Lsyl lce_elf (iand (iand (iand s anrr) anlr)
					(Lsyl lce_sizes (iand (iand anrl (Lsyl anl anlr)) anll)))))))))
	))
