(define-library (backend baseline proof elf-finish-prefix)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-advance) F) backend/baseline/proof/elf-finish-advance:)
		(prefix (only (backend baseline proof elf-finish-slices) F) backend/baseline/proof/elf-finish-slices:)
		(prefix (only (backend amd64-bootstrap proof sx bcat) F) backend/amd64-bootstrap/proof/sx/bcat:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-prefix"))
		(import-unit F backend/baseline/proof/elf-finish-advance:F)
		(import-unit F backend/baseline/proof/elf-finish-slices:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/bcat:F)

		(theorem F pub ef_prefix_seq ((X N I class))
			#"bytes_seq X N ∧ (pNat I ∧ ¬ paLT N I) → bytes_seq (seq_take X I) I"
			'(Lmpd (Lsyl ys_at_most (iand (iand anrl (Lsyl bytes_nat anl)) anrr))
				(Lmpd anrl (sylc bytes_sliceSeq anl (La1i pZeroNat)))))
		(theorem F ef_prefix_parts ((X N I R class))
			#"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → bytes_seq (seq_take X I) I ∧ (bytes_seq (ef_suffix X N I) (yw_sub u40 N I) ∧ io_moved (yw_sub u40 N I) R)"
			(proof
				(n #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → pNat N" (Lsyl bytes_nat anll))
				(i #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → pNat I ∧ ¬ paLT N I"
					(iand (Lsyl anll anr) (Lsyl yz_not_after (iand (iand (Lsyl anll anr) n) (Lsyl anlr anr)))))
				(m #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → io_moved (yw_sub u40 N I) R"
					(Lsyl anrr (Lsyl ef_advance_ok (iand (iand n anlr) anr))))
				(iand (Lsyl ef_prefix_seq (iand anll i)) (iand (Lsyl ef_suffix_seq (iand anl i)) m))))

		(theorem F ef_prefix_cut ((X I D R class))
			#"(pNat I ∧ pNat D) ∧ (pNat R ∧ ¬ paLT D R) → bytes_cat (seq_take X I) I (seq_take (bytes_slice X I D) R) = seq_take X (pAdd I R)"
			(proof
				(s #"(pNat mz ∧ pNat I) ∧ pNat R → seq_take X (pAdd I R) = bytes_cat (seq_take X I) I (bytes_slice X (pAdd mz I) R)" (!! ys_slice_split i b j k t u))
				(z #"pAdd mz I = I → bytes_slice X (pAdd mz I) R = bytes_slice X I R" (by congr))
				(c #"bytes_slice X (pAdd mz I) R = seq_take (bytes_slice X I D) R → bytes_cat (seq_take X I) I (bytes_slice X (pAdd mz I) R) = bytes_cat (seq_take X I) I (seq_take (bytes_slice X I D) R)" (by congr))
				(opsSym (mEqTrd (Lsyl s (iand (iand (La1i pZeroNat) anll) anrl)) (Lsyl c (mEqTrd (Lsyl z (Dadd01 anll)) (opsSym ef_take_slice)))))))
		(theorem F ef_prefix_cat ((A B I C R class))
			#"(x_seq A ∧ bytes_seq B I) ∧ bytes_seq C R → io_cat (io_cat A B) C = io_cat A (bytes_cat B I C)"
			(proof
				(c #"x_len (io_cat A B) = pAdd (x_len A) I → bytes_cat (io_cat A B) (x_len (io_cat A B)) C = bytes_cat (io_cat A B) (pAdd (x_len A) I) C" (by congr))
				(a #"(x_seq A ∧ bytes_seq B I) ∧ bytes_seq C R → io_cat A (bytes_cat B I C) = bytes_cat (io_cat A B) (pAdd (x_len A) I) C" (Lmpd anr (sylc abs_catAss anll anlr)))
				(mEqTrd (Lsyl c (Lsyl x_seqLength (sylc bytes_catSeq anll anlr))) (opsSym a))))
		(theorem F pub ef_prefix_append ((A X N I R class))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R) ∧ x_seq A → io_cat (io_cat A (seq_take X I)) (seq_take (ef_suffix X N I) R) = io_cat A (seq_take X (pAdd I R))"
			(proof
				(p #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → bytes_seq (seq_take X I) I ∧ (bytes_seq (ef_suffix X N I) (yw_sub u40 N I) ∧ io_moved (yw_sub u40 N I) R)" ef_prefix_parts)
				(k #"ef_advance N I R → pNat R ∧ ¬ paLT (yw_sub u40 N I) R" (iand anrl (Lsyl anr anrr)))
				(e #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → bytes_cat (seq_take X I) I (seq_take (ef_suffix X N I) R) = seq_take X (pAdd I R)"
					(Lsyl ef_prefix_cut (iand (iand (Lsyl bytes_nat (anld p)) (Lsyl bytes_nat (Lsyl anrl p))) (Lsyl k anr))))
				(mEqTrd (Lsyl ef_prefix_cat (iand (iand anr (anld (Lsyl p anl))) (Lsyl ioTakeSeq (anrd (Lsyl p anl))))) (Lsyl ioCatC (iand (La1i mEqId) (Lsyl e anl))))))
		(theorem F pub ef_prefix_out ((H A X N I R class))
			#"((bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R) ∧ (x_seq A ∧ ef_out H (io_cat A (seq_take X I))) → ef_out (pr (linux_amd64_writeEvent u1 (ef_suffix X N I) R) H) (io_cat A (seq_take X (pAdd I R)))"
			(proof
				(p #"(bytes_seq X N ∧ paLT N blc_most) ∧ ef_advance N I R → bytes_seq (seq_take X I) I ∧ (bytes_seq (ef_suffix X N I) (yw_sub u40 N I) ∧ io_moved (yw_sub u40 N I) R)" ef_prefix_parts)
				(mpbid (Lsyl ef_out_eq (iand (La1i mEqId) (Lsyl ef_prefix_append (iand anl anrl))))
					(Lsyl ef_out_write (iand (iand anrr (Lsyl ioCatSeq (iand anrl (anld (Lsyl p anl))))) (anrd (Lsyl p anl)))))))
	))
