(define-library (backend baseline proof raw-elf-ordered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-octets) F) backend/baseline/proof/raw-elf-octets:)
		(prefix (only (model yair raw parts) F) model/yair/raw/parts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ordered"))
		(import-unit F backend/baseline/proof/raw-elf-octets:F)
		(import-unit F model/yair/raw/parts:F)

		(theorem F rbe_singletonAt ((W I Z S class) (bound i z set) (hz #"is_set Z"))
			#"(pNat I ∧ yq_part W I S) ∧ S = bytes_one Z → ∃ i ∃ z ((i = I ∧ bytes_at W i z) ∧ z = Z)"
			(proof
				(c #"S = bytes_one Z → (yq_part W I S ↔ yq_part W I (bytes_one Z))" (by congr))
				(p #"(pNat I ∧ yq_part W I S) ∧ S = bytes_one Z → pair I Z ∈ W" (sylc (ax_mp hz (Lcom12 yq_part_one)) anll (mpbid (Lsyl c anr) anlr)))
				(q #"a = I ∧ b = Z → (pair a b ∈ W ↔ pair I Z ∈ W)" (by congr))
				(r #"(((pNat I ∧ yq_part W I S) ∧ S = bytes_one Z) ∧ a = I) ∧ b = Z → (a = I ∧ bytes_at W a b) ∧ b = Z"
					(iand (iand anlr (Lsyl (bi2i yq_pair_at) (mpbird (Lsyl q (iand anlr anr)) (Lsyl p anll)))) anr))
				(e #"(((pNat I ∧ yq_part W I S) ∧ S = bytes_one Z) ∧ a = I) ∧ b = Z → ∃ i ∃ z ((i = I ∧ bytes_at W i z) ∧ z = Z)" (by exi r a b))
				(!! opsUse a (Lsyl (!! eximi a anr) anll) @ !! opsUse b (La1i hz) e)))
		(theorem F pub rbe_accessSplit ((T W I P K O D A C class) (x s n set) (bound i z set))
			#"((pNat I ∧ pNat K ∧ pNat x) ∧ yq_part W I s) ∧ ym_actions T P K O x D A C s n → (n = K ∧ rbe_Octets T W I P K (mem_raw_le K x) D A C) ∨ (n = u1 ∧ ∃ i ∃ z ((i = I ∧ bytes_at W i z) ∧ z = ym_action (ym_label T (ym_word P K) O x) D A C))"
			(proof
				(a #"ym_actions T P K O x D A C s n → (O = ord_na ∧ n = K ∧ s = ym_octets T P K O x D A C) ∨ (¬ O = ord_na ∧ n = u1 ∧ s = bytes_one (ym_action (ym_label T (ym_word P K) O x) D A C))" Lid)
				(c #"O = ord_na → (ym_actions T P K O x D A C s n ↔ ym_actions T P K ord_na x D A C s n)" (by congr))
				(b #"yq_part W I s ∧ ((pNat K ∧ pNat x) ∧ ym_actions T P K ord_na x D A C s n) → n = K ∧ rbe_Octets T W I P K (mem_raw_le K x) D A C" rbe_naOctets)
				(w #"(pNat I ∧ yq_part W I s) ∧ s = bytes_one (ym_action (ym_label T (ym_word P K) O x) D A C) → ∃ i ∃ z ((i = I ∧ bytes_at W i z) ∧ z = ym_action (ym_label T (ym_word P K) O x) D A C)" (!! rbe_singletonAt i z ym_action_set))
				(by taut a c b w)))
		(theorem F pub rbe_orderedEnd ((W I M H N V class) (i set))
			#"(pNat I ∧ N = u1) ∧ i = I → rbe_Segment W i M H (ms i) V H → rbe_Segment W I M H (pAdd I N) V H"
			(proof
				(a #"i = I → (rbe_Segment W i M H (ms i) V H ↔ rbe_Segment W I M H (ms I) V H)" (by congr))
				(b #"N = u1 → (rbe_Segment W I M H (pAdd I N) V H ↔ rbe_Segment W I M H (pAdd I u1) V H)" (by congr))
				(c #"pAdd I u1 = ms I → (rbe_Segment W I M H (pAdd I u1) V H ↔ rbe_Segment W I M H (ms I) V H)" (by congr))
				(d #"pNat I → pAdd I u1 = ms I" yq_add_one)
				(by taut a b c d)))
	))
