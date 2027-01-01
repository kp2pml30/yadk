(define-library (backend baseline proof elf-finish-octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof state) F) backend/baseline/proof/state:)
		(prefix (only (backend amd64-bootstrap proof sx oat) F) backend/amd64-bootstrap/proof/sx/oat:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-octets"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/state:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/oat:F)

		(theorem F ef_subarea ((Q wff) (M P N I K class) (a #"Q → ya_area M P N")
				(i #"Q → pNat I") (k #"Q → pNat K") (u #"Q → ¬ paLT N (pAdd I K)"))
			#"Q → ya_area M (pAdd P I) K"
			(proof
				(p #"Q → pNat P" (anld (anld (Lsyl ya_area_size a))))
				(r #"Q → pNat (pAdd P I)" (sylc pAddNat p i))
				(d #"Q → ¬ paLT (pAdd P I) (pAdd P I)" (Lsyl ordIrrefl r))
				(o #"Q → ya_off (pAdd P I) P I I" (iand (iand (iand r p) (iand i i)) (iand d d)))
				(c #"x = I → (ya_off (pAdd P I) P x x ∧ ¬ paLT N (pAdd x K) ↔ ya_off (pAdd P I) P I I ∧ ¬ paLT N (pAdd I K))" (by congr))
				(t #"(ya_area M P N ∧ ya_off (pAdd P I) P x x) ∧ (pNat K ∧ ¬ paLT N (pAdd x K)) → ya_area M (pAdd P I) K" yv_area_in)
				(w #"Q ∧ (finiteNat x ∧ x = I) → ya_area M (pAdd P I) K" (by taut a k u o c t))
				(!! opsUseNat x i w)))
		(theorem F pub ef_file_word ((Q wff) (M P N I W class)
				(m #"Q → yi_memory M") (a #"Q → ya_area M P N")
				(i #"Q → pNat I") (u #"Q → ¬ paLT N (pAdd I u8)")
				(g #"Q → yw_get M (pAdd P I) = W")) #"Q → ya_word M (pAdd P I) u8 W"
			'(yv_word_is g (yz_get m (ef_subarea a i (La1i yz_nat8) u))))

		# --Use set names only for the two graph indices and the value
		(theorem F ef_low_at ((Q wff) (M R K W J V class) (j x set)
				(l #"Q → yw_low M R K W") (b #"Q → paLT J K") (h #"Q → pr J V ∈ mem_raw_le u8 W"))
			#"(Q ∧ (finiteNat j ∧ j = J)) ∧ (finiteNat x ∧ x = V) → pr (pAdd R J) V ∈ M"
			(proof
				(c #"j = J → (paLT j K ↔ paLT J K)" (by congr))
				(d #"j = J ∧ x = V → (pr j x ∈ mem_raw_le u8 W ↔ pr J V ∈ mem_raw_le u8 W)" (by congr))
				(e #"j = J ∧ x = V → (pr (pAdd R j) x ∈ M ↔ pr (pAdd R J) V ∈ M)" (by congr))
				(t #"Q → word_below K j → (pr (pAdd R j) x ∈ M ↔ pr j x ∈ mem_raw_le u8 W)" (Lsyl yw_low_at l))
				(by taut b h c d e t (word_below K j))))
		(theorem F ef_slice_at ((Q wff) (M P N I V class) (i x set)
				(s #"Q → bytes_seq (bytes_slice M P N) N") (p #"Q → pNat P") (u #"Q → paLT I N")
				(h #"Q → pr (pAdd P I) V ∈ M"))
			#"(Q ∧ (finiteNat i ∧ i = I)) ∧ (finiteNat x ∧ x = V) → x_at (bytes_slice M P N) I = V"
			(proof
				(c #"i = I → (paLT i N ↔ paLT I N)" (by congr))
				(d #"i = I ∧ x = V → (pr (pAdd P i) x ∈ M ↔ pr (pAdd P I) V ∈ M)" (by congr))
				(t #"Q → (pr i x ∈ bytes_slice M P N ↔ word_below N i ∧ pr (pAdd P i) x ∈ M)" (Lsyl (!! yz_slice_at z) p))
				(e #"bytes_at (bytes_slice M P N) i x ↔ pr i x ∈ bytes_slice M P N" xEdge)
				(w #"(Q ∧ (finiteNat i ∧ i = I)) ∧ (finiteNat x ∧ x = V) → bytes_at (bytes_slice M P N) i x" (by taut u h c d t e (word_below N i)))
				(mEqTrd (Lsyl x_atCong (opsSym (Lsyl anrr anl))) (mEqTrd (sylc x_atRead (Lsyl s anll) w) anrr))))
		(theorem F ef_byte_bound ((N I K J class))
			#"((pNat N ∧ pNat I) ∧ (pNat K ∧ pNat J)) ∧ (¬ paLT N (pAdd I K) ∧ paLT J K) → paLT (pAdd I J) N"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub ef_file_byte ((Q wff) (M P N I K W J V class)
				(m #"Q → yi_memory M") (a #"Q → ya_area M P N")
				(i #"Q → pNat I") (k #"Q → pNat K") (u #"Q → ¬ paLT N (pAdd I K)")
				(l #"Q → yw_low M (pAdd P I) K W") (j #"Q → pNat J") (b #"Q → paLT J K")
				(v #"Q → pNat V ∧ paLT V word_mod8") (h #"Q → pr J V ∈ mem_raw_le u8 W"))
			#"Q → abs_ob (bytes_slice M P N) (pAdd I J) V"
			(proof
				(p #"Q → pNat P" (anld (anld (Lsyl ya_area_size a))))
				(n #"Q → pNat N" (anrd (anld (Lsyl ya_area_size a))))
				(s #"Q → bytes_seq (bytes_slice M P N) N" (sylc ya_area_octets m a))
				(t #"Q → paLT (pAdd I J) N" (Lsyl ef_byte_bound (iand (iand (iand n i) (iand k j)) (iand u b))))
				(r #"Q → pr (pAdd (pAdd P I) J) V ∈ M" (!! opsUseNat y j (!! opsUseNat x (Lsyl (anld v) anl) (ef_low_at l b h))))
				(c #"pAdd (pAdd P I) J = pAdd P (pAdd I J) → (pr (pAdd (pAdd P I) J) V ∈ M ↔ pr (pAdd P (pAdd I J)) V ∈ M)" (by congr))
				(e #"Q → pr (pAdd P (pAdd I J)) V ∈ M" (mpbid (Lsyl c (Daddass p i j)) r))
				(w #"Q → x_at (bytes_slice M P N) (pAdd I J) = V" (!! opsUseNat z (sylc pAddNat i j) (!! opsUseNat x (Lsyl (anld v) anl) (ef_slice_at s p t e))))
				(iand (iand (mpbird (Lsyl ordLtCongR (Lsyl x_seqLength s)) t) w) v)))
	))
