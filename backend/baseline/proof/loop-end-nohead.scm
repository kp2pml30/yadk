(define-library (backend baseline proof loop-end-nohead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:)
		(prefix (only (logic bytes boundary) F) logic/bytes/boundary:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-nohead"))
		(import-unit F backend/baseline/proof/records:F)
		(import-unit F logic/bytes/boundary:F)

		# Readable at A means there is an octet at A + 0
		(theorem F lce_first_octet ((O A Y class) (bound z j b set))
			#"((bytes_seq O Y ∧ A = Y) ∧ (finiteNat z ∧ z = mz)) ∧ (finiteNat j ∧ j = Y) → ¬ mem_raw_readable O A u8"
			`(:steps
				(t #"bytes_seq O Y → pNat Y" bytes_nat)
				(a #"(A = Y ∧ z = mz) ∧ pNat Y → pAdd A z = Y" (mEqTrd (sylc pAddEq anll anlr) (Lsyl pAdd0 anr)))
				(r #"pAdd A z = Y ∧ j = Y → pAdd A z = j" (mEqTrd anl (opsSym anr)))
				(l #"z = mz → (paLT z u8 ↔ paLT mz u8)" word_ltCongL)
				(u #"paLT mz u8" ,(bkM-lt 0 8))
				(w #"finiteNat z ∧ paLT z u8 → word_below u8 z" Lid)
				(ex #"mem_raw_readable O A u8 → word_below u8 z → ∃ b bytes_at (bytes_slice O A u8) z b" (!! bytes_total z b))
				(i #"pAdd A z = j → (bytes_at (bytes_slice O A u8) z b ↔ word_below u8 z ∧ bytes_at O j b)" bytes_sliceIndex)
				(e #"bytes_seq O Y → j = Y → ¬ bytes_at O j b" (!! bytes_seqEnd j b))
				(f #"bytes_at (bytes_slice O A u8) z b → bytes_seq O Y ∧ j = Y → ¬ pAdd A z = j" (by taut i e))
				(g #"(∃ b bytes_at (bytes_slice O A u8) z b) → bytes_seq O Y ∧ j = Y → ¬ pAdd A z = j" (!! eex b f))
				(by taut t a r l u w ex g)))
		(theorem F lce_no_readable ((O A Y class)) #"bytes_seq O Y ∧ A = Y → ¬ mem_raw_readable O A u8"
			'(!! opsUseNat z (La1i pZeroNat) (!! opsUseNat j (Lsyl bytes_nat anll) (!! lce_first_octet z j b))))
		(theorem F lce_no_word ((O P Y X class)) #"bytes_seq O Y ∧ P = Y → ¬ br_word O P mz X"
			`(:steps
				(m #"pMul u8 mz = mz" (ax_mp ,(bkM-nat 8) pMul0))
				(a #"bytes_seq O Y ∧ P = Y → pAdd P (pMul u8 mz) = Y" (mEqTrd (sylc pAddEq anr (La1i m)) (Lsyl pAdd0 (Lsyl bytes_nat anl))))
				(r #"br_word O P mz X → mem_raw_readable O (pAdd P (pMul u8 mz)) u8" anlr)
				(n #"bytes_seq O Y ∧ P = Y → ¬ mem_raw_readable O (pAdd P (pMul u8 mz)) u8" (Lsyl lce_no_readable (iand anl a)))
				(by taut r n)))

		(theorem F lce_no_record ((O P Y R E Q class)) #"bytes_seq O Y ∧ P = Y → ¬ br_record O P R E Q"
			(proof
				(r #"br_record O P R E Q → Q = pAdd (pAdd P u40) (pMul u8 E) ∧ ∃ i ∃ n ∃ a ∃ b ∃ c ∃ d ∃ v (R = br_put i n a b c d v ∧ (((br_word O P mz i ∧ br_word O P u1 n) ∧ (br_word O P u2 E ∧ br_word O P (Tb1 u1) a)) ∧ ((br_word O P u4 b ∧ br_word O P (Tb1 u2) c) ∧ (br_word O P (Tb0 (Tb1 u1)) d ∧ br_word O P (Tb1 (Tb1 u1)) v))))" Lid)
				(w #"br_record O P R E Q → ∃ i br_word O P mz i" (Lsyl (!! eximi i (!! eex n (!! eex a (!! eex b (!! eex c (!! eex d (!! eex v (Lsyl anll anrl)))))))) (anrd r)))
				(no #"bytes_seq O Y ∧ P = Y → ¬ br_word O P mz i" lce_no_word)
				(f #"br_word O P mz i → ¬ (bytes_seq O Y ∧ P = Y)" (by taut no))
				(g #"(∃ i br_word O P mz i) → ¬ (bytes_seq O Y ∧ P = Y)" (!! eex i f))
				(by taut w g)))
		(theorem F pub lce_no_head ((O Y P W B S K Q class)) #"bytes_seq O Y ∧ P = Y → ¬ br_head O P W B S K Q"
			(proof
				(h #"br_head O P W B S K Q → ∃ e ((∀ w (pr B w ∈ W ↔ w = pr S K) ∧ br_record O P (br_put mz mz mz B mz mz mz) e Q) ∧ (br_row S e ∧ ∀ j ∀ t (word_below e j ∧ pr (ms j) t ∈ S → ∃ x (br_item O P j x ∧ br_kind t x))))" Lid)
				(n #"bytes_seq O Y ∧ P = Y → ¬ br_record O P (br_put mz mz mz B mz mz mz) e Q" lce_no_record)
				(f #"br_record O P (br_put mz mz mz B mz mz mz) e Q → ¬ (bytes_seq O Y ∧ P = Y)" (by taut n))
				(g #"br_head O P W B S K Q → ¬ (bytes_seq O Y ∧ P = Y)" (Lsyl (!! eex e (Lsyl f anlr)) h))
				(by taut g)))
	))
