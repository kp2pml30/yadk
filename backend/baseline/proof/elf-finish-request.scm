(define-library (backend baseline proof elf-finish-request)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-advance) F) backend/baseline/proof/elf-finish-advance:)
		(prefix (only (backend baseline proof elf-finish-slices) F) backend/baseline/proof/elf-finish-slices:)
		(prefix (only (backend baseline proof elf-finish-octets) F) backend/baseline/proof/elf-finish-octets:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-request"))
		(import-unit F backend/baseline/proof/elf-finish-advance:F)
		(import-unit F backend/baseline/proof/elf-finish-slices:F)
		(import-unit F backend/baseline/proof/elf-finish-octets:F)

		(theorem F ef_request_address ((Out N I class))
			#"((pNat Out ∧ pNat N) ∧ paLT (pAdd Out N) word_mod64) ∧ (pNat I ∧ ¬ paLT N I) → yw_add u40 Out I = pAdd Out I"
			(proof
				(l #"((pNat Out ∧ pNat N) ∧ paLT (pAdd Out N) word_mod64) ∧ (pNat I ∧ ¬ paLT N I) → paLT (pAdd Out I) word_mod64" (by lia :cert ((0 1) (1 1))))
				(w #"(pNat Out ∧ pNat I) ∧ paLT (pAdd Out I) word_mod64 → paLT Out word_mod64 ∧ paLT I word_mod64" (by lia :cert (((0 1)) ((0 1)))))
				(a #"pNat Out ∧ paLT Out word_mod64 → yb_bits u40 Out" rl_word)
				(i #"pNat I ∧ paLT I word_mod64 → yb_bits u40 I" rl_word)
				(r #"(yb_bits u40 Out ∧ yb_bits u40 I) ∧ paLT (pAdd Out I) word_mod64 → yw_add u40 Out I = pAdd Out I" rl_add_exact)
				(by taut l w a i r)))
		(theorem F ef_request_at ((B Out N I D class))
			#"(ya_area B Out N ∧ (pNat I ∧ pNat D)) ∧ (pAdd I D = N ∧ yw_add u40 Out I = pAdd Out I) → ya_area B (yw_add u40 Out I) D ∧ bytes_slice B (yw_add u40 Out I) D = bytes_slice (bytes_slice B Out N) I D"
			(proof
				(n #"ya_area B Out N → pNat Out ∧ pNat N" (anld ya_area_size))
				(u #"pNat N ∧ pAdd I D = N → ¬ paLT N (pAdd I D)" (mpbird (noteqd (Lsyl ordLtCongR anr)) (Lsyl ordIrrefl anl)))
				(a #"(ya_area B Out N ∧ (pNat I ∧ pNat D)) ∧ (pAdd I D = N ∧ yw_add u40 Out I = pAdd Out I) → ya_area B (pAdd Out I) D"
					(ef_subarea anll (Lsyl anl anlr) (Lsyl anr anlr) (Lsyl u (iand (Lsyl (anrd n) anll) anrl))))
				(c #"yw_add u40 Out I = pAdd Out I → (ya_area B (yw_add u40 Out I) D ↔ ya_area B (pAdd Out I) D)" (by congr))
				(e #"yw_add u40 Out I = pAdd Out I → bytes_slice B (yw_add u40 Out I) D = bytes_slice B (pAdd Out I) D" (by congr))
				(f #"pNat Out ∧ ((pNat I ∧ pNat D) ∧ (pNat N ∧ ¬ paLT N (pAdd I D))) → bytes_slice (bytes_slice B Out N) I D = bytes_slice B (pAdd Out I) D" ef_slice_slice)
				(s #"(ya_area B Out N ∧ (pNat I ∧ pNat D)) ∧ (pAdd I D = N ∧ yw_add u40 Out I = pAdd Out I) → bytes_slice (bytes_slice B Out N) I D = bytes_slice B (pAdd Out I) D" (by taut n u f))
				(iand (mpbird (Lsyl c anrr) a) (mEqTrd (Lsyl e anrr) (opsSym s)))))
		(theorem F pub ef_request ((B Out N I class))
			#"(ya_area B Out N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yw_add u40 Out I = pAdd Out I ∧ (ya_area B (yw_add u40 Out I) (yw_sub u40 N I) ∧ bytes_slice B (yw_add u40 Out I) (yw_sub u40 N I) = ef_suffix (bytes_slice B Out N) N I)"
			(proof
				(a #"(ya_area B Out N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yw_add u40 Out I = pAdd Out I" (Lsyl ef_request_address (iand (Lsyl ya_area_size anll) anr)))
				(d #"(ya_area B Out N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yb_bits u40 (yw_sub u40 N I) ∧ pAdd I (yw_sub u40 N I) = N"
					(Lsyl ef_remainder (iand (iand (Lsyl anlr (Lsyl ya_area_size anll)) anlr) anr)))
				(iand a (Lsyl ef_request_at (iand (iand anll (iand anrl (yl_word_nat (anld d)))) (iand (anrd d) a))))))

		(theorem F pub ef_reply ((N I R class))
			#"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ paLT I N)) ∧ yi_result (yw_sub u40 N I) R → (¬ paLT R u8000000000000000 → linux_amd64_error R) ∧ (paLT R u8000000000000000 ∧ ¬ R = mz → ef_advance N I R)"
			(proof
				(l #"(pNat I ∧ pNat N) ∧ paLT I N → ¬ paLT N I" yz_not_after)
				(c #"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I)) ∧ linux_amd64_count (yw_sub u40 N I) R → paLT R u8000000000000000" (Lsyl anrr ef_count_fit))
				(p #"pNat R → ¬ R = mz → paLT mz R" ordNonzero)
				(e #"paLT R u8000000000000000 → ¬ linux_amd64_error R" (!! ys_no_error z))
				(by taut l c p e (yi_result (yw_sub u40 N I) R) (linux_amd64_count (yw_sub u40 N I) R) (ef_advance N I R))))
	))
