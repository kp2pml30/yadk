(define-library (backend baseline proof elf-finish-advance)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof elf-finish-writes) F) backend/baseline/proof/elf-finish-writes:)
		(prefix (only (backend baseline proof elf-finish-log) F) backend/baseline/proof/elf-finish-log:)
		(prefix (only (backend baseline proof start-areas) F) backend/baseline/proof/start-areas:)
		(prefix (only (backend baseline proof regs-words) F) backend/baseline/proof/regs-words:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-advance"))
		(import-unit F backend/baseline/proof/elf-finish-writes:F)
		(import-unit F backend/baseline/proof/elf-finish-log:F)
		(import-unit F backend/baseline/proof/start-areas:F)
		(import-unit F backend/baseline/proof/regs-words:F)

		(theorem F pub ef_sub_exact ((X Y class))
			#"(yb_bits u40 X ∧ yb_bits u40 Y) ∧ ¬ paLT X Y → yb_bits u40 (yw_sub u40 X Y) ∧ pAdd Y (yw_sub u40 X Y) = X"
			(proof
				(w #"(pNat X ∧ pNat Y) ∧ ¬ paLT X Y → ∃ z (finiteNat z ∧ pAdd Y z = X)" (!! ya_behind z))
				(f #"finiteNat z → pNat z" indNatCv)
				(n #"yb_bits u40 X → pNat X" (yl_word_nat Lid))
				(a #"((pNat X ∧ pNat z) ∧ pNat Y) ∧ pAdd Y z = X → pAdd z Y = X ∧ ¬ paLT X z" yz_less_word)
				(b #"(yb_bits u40 X ∧ pNat z) ∧ ¬ paLT X z → yb_bits u40 z" yz_less_bits)
				(s #"(yb_bits u40 X ∧ yb_bits u40 Y) ∧ (yb_bits u40 z ∧ pAdd z Y = X) → yw_sub u40 X Y = z" yw_sub_known)
				(c #"yw_sub u40 X Y = z → (yb_bits u40 (yw_sub u40 X Y) ∧ pAdd Y (yw_sub u40 X Y) = X ↔ yb_bits u40 z ∧ pAdd Y z = X)" (by congr))
				(k #"((yb_bits u40 X ∧ yb_bits u40 Y) ∧ ¬ paLT X Y) ∧ (finiteNat z ∧ pAdd Y z = X) → yb_bits u40 (yw_sub u40 X Y) ∧ pAdd Y (yw_sub u40 X Y) = X" (by taut f n a b s c (yb_bits u40 Y)))
				(!! opsUse z (Lsyl w (iand (iand (yl_word_nat anll) (yl_word_nat anlr)) anr)) k)))
		(theorem F ef_small_word ((N class)) #"pNat N ∧ paLT N blc_most → yb_bits u40 N"
			(proof
				(l #"pNat N ∧ paLT N blc_most → paLT N u10000000000000000" (by lia :cert ((0 1))))
				(Lsyl rl_word (iand anl l))))
		(theorem F pub ef_remainder ((N I class))
			#"(pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yb_bits u40 (yw_sub u40 N I) ∧ pAdd I (yw_sub u40 N I) = N"
			(proof
				(n #"(pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yb_bits u40 N" (Lsyl ef_small_word anl))
				(Lsyl ef_sub_exact (iand (iand n (Lsyl yz_less_bits (iand (iand n anrl) anrr))) anrr))))
		(theorem F pub ef_suffix_seq ((X N I class))
			#"(bytes_seq X N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → bytes_seq (ef_suffix X N I) (yw_sub u40 N I)"
			(proof
				(d #"(bytes_seq X N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yb_bits u40 (yw_sub u40 N I) ∧ pAdd I (yw_sub u40 N I) = N"
					(Lsyl ef_remainder (iand (iand (Lsyl bytes_nat anll) anlr) anr)))
				(Lmpd (orld (anrd d)) (Lmpd (yl_word_nat (anld d)) (sylc bytes_sliceSeq anll anrl)))))

		(theorem F ef_count_bound ((N I D R class))
			#"((pNat N ∧ pNat I) ∧ (pNat D ∧ pNat R)) ∧ (pAdd I D = N ∧ ¬ paLT D R) → ¬ paLT N (pAdd I R)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ef_count_sum ((N I R class))
			#"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ pNat R)) ∧ ¬ paLT N (pAdd I R) → yw_add u40 I R = pAdd I R ∧ paLT R u8000000000000000"
			(proof
				(l #"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ pNat R)) ∧ ¬ paLT N (pAdd I R) → paLT (pAdd I R) u10000000000000000 ∧ paLT R u8000000000000000" (by lia :cert (((0 1) (1 1)) ((0 1) (1 1)))))
				(i #"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ pNat R)) ∧ ¬ paLT N (pAdd I R) → paLT I blc_most ∧ paLT R blc_most" (by lia :cert (((0 1) (1 1)) ((0 1) (1 1)))))
				(iand (Lsyl rl_add_exact (iand (iand (Lsyl ef_small_word (iand (Lsyl anrl anl) (anld i))) (Lsyl ef_small_word (iand (Lsyl anrr anl) (anrd i)))) (anld l))) (anrd l))))
		(theorem F pub ef_count_fit ((N I R class))
			#"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I)) ∧ linux_amd64_count (yw_sub u40 N I) R → (pNat (pAdd I R) ∧ ¬ paLT N (pAdd I R)) ∧ (yw_add u40 I R = pAdd I R ∧ paLT R u8000000000000000)"
			(proof
				(d #"(pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I) → yb_bits u40 (yw_sub u40 N I) ∧ pAdd I (yw_sub u40 N I) = N" ef_remainder)
				(m #"yb_bits u40 (yw_sub u40 N I) → pNat (yw_sub u40 N I)" (yl_word_nat Lid))
				(b #"((pNat N ∧ pNat I) ∧ (pNat (yw_sub u40 N I) ∧ pNat R)) ∧ (pAdd I (yw_sub u40 N I) = N ∧ ¬ paLT (yw_sub u40 N I) R) → ¬ paLT N (pAdd I R)" ef_count_bound)
				(n #"pNat I → pNat R → pNat (pAdd I R)" pAddNat)
				(a #"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ pNat R)) ∧ ¬ paLT N (pAdd I R) → yw_add u40 I R = pAdd I R ∧ paLT R u8000000000000000" ef_count_sum)
				(by taut d m b n a (linux_amd64_count (yw_sub u40 N I) R))))
		(theorem F pub ef_advance_ok ((N I R class))
			#"(pNat N ∧ paLT N blc_most) ∧ ef_advance N I R → (pNat (pAdd I R) ∧ ¬ paLT N (pAdd I R)) ∧ (yw_add u40 I R = pAdd I R ∧ io_moved (yw_sub u40 N I) R)"
			(proof
				(l #"(pNat I ∧ pNat N) ∧ paLT I N → ¬ paLT N I" (by lia :cert ((0 1))))
				(c #"((pNat N ∧ paLT N blc_most) ∧ (pNat I ∧ ¬ paLT N I)) ∧ linux_amd64_count (yw_sub u40 N I) R → (pNat (pAdd I R) ∧ ¬ paLT N (pAdd I R)) ∧ (yw_add u40 I R = pAdd I R ∧ paLT R u8000000000000000)" ef_count_fit)
				(e #"paLT R u8000000000000000 → ¬ linux_amd64_error R" (!! ys_no_error z))
				(by taut l c e (ef_advance N I R) (linux_amd64_count (yw_sub u40 N I) R) (io_moved (yw_sub u40 N I) R))))
	))
