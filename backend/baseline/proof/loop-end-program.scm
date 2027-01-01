(define-library (backend baseline proof loop-end-program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(prefix (only (backend baseline proof loop-end-derive) F) backend/baseline/proof/loop-end-derive:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-program"))
		(import-unit F backend/baseline/proof/loop-end-derive:F)

		(theorem F lce_program_view ((O Y W N T class) (bound s w k v q d set))
			#"br_program O Y W N T → ((bytes_seq O Y ∧ ∃ s br_header O N T s) ∧ ∀ w (w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below N k))) ∧ (∃ q br_record O u40 (br_put mz mz mz mz mz mz mz) mz q ∧ ∃ d (∀ k (pr k mz ∈ d ↔ word_below N k) ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d)))" 'Lid)
		(theorem F pub lce_shape ((O Y W N T class) (w set) (bound k v set))
			#"br_program O Y W N T → w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below N k)"
			(proof
				(a #"br_program O Y W N T → ∀ i (i ∈ W → ∃ k ∃ v (i = pr k v ∧ word_below N k))" (Lsyl anlr (!! lce_program_view s i k v q d)))
				(by inst a w)))
		(theorem F lce_key ((N class) (b x w k v set))
			#"w = pr k v ∧ word_below N k → w = pr b x → word_below N b"
			(proof
				(t #"w = pr k v ∧ w = pr b x → pr k v = pr b x" (mEqTrd (opsSym anl) anr))
				(i #"pr k v = pr b x → k = b ∧ v = x" (xInjD xSetS xSetS xSetS xSetS Lid))
				(c #"k = b → (word_below N k ↔ word_below N b)" (by subst))
				(by taut t i c)))
		(theorem F pub lce_range ((O Y W N T class) (b x set))
			#"br_program O Y W N T → pr b x ∈ W → word_below N b"
			(proof
				(s #"br_program O Y W N T → w ∈ W → ∃ k ∃ v (w = pr k v ∧ word_below N k)" (!! lce_shape k v))
				(i #"(∃ k ∃ v (w = pr k v ∧ word_below N k)) → w = pr b x → word_below N b" (!! eex k (!! eex v lce_key)))
				(c #"w = pr b x → (w ∈ W ↔ pr b x ∈ W)" (by congr))
				(f #"w = pr b x → br_program O Y W N T → pr b x ∈ W → word_below N b" (by taut s i c))
				(ax_mp ym_pair_set (!! yi_val0 w f))))

		(theorem F lce_marked ((O Y W class) (b x y d set))
			#"bytes_seq O Y ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d) → pr b x ∈ W ∧ pr b y ∈ W → pr b mz ∈ d → x = y"
			`(:steps
				(p #"is_set u40" (ax_mp ,(bkM-nat 64) yn_number))
				(a #"sx_ind (br_rule O W) (br_is_blocks u40 empty_class q d) → pr b x ∈ W ∧ pr b y ∈ W → pr b mz ∈ d → pr b mz ∈ empty_class ∨ x = y" (lce_derive p empty_is_set set_is_set))
				(c #"q = Y → (sx_ind (br_rule O W) (br_is_blocks u40 empty_class q d) ↔ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d))" (by congr))
				(n #"¬ pr b mz ∈ empty_class" not_in_empty)
				(f #"(bytes_seq O Y ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d)) ∧ (finiteNat q ∧ q = Y) → pr b x ∈ W ∧ pr b y ∈ W → pr b mz ∈ d → x = y" (by taut a c n))
				(!! opsUseNat q (Lsyl bytes_nat anl) f)))
		(theorem F pub lce_payload ((O Y W N T class) (b x y set))
			#"br_program O Y W N T → pr b x ∈ W ∧ pr b y ∈ W → x = y"
			(proof
				(a #"br_program O Y W N T → bytes_seq O Y" (Lsyl anll (anld (!! lce_program_view s w k v q d))))
				(h #"br_program O Y W N T → ∃ d (∀ k (pr k mz ∈ d ↔ word_below N k) ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d))" (Lsyl anrr (!! lce_program_view s w k v q d)))
				(r #"br_program O Y W N T → pr b x ∈ W → word_below N b" lce_range)
				(m #"(∀ k (pr k mz ∈ d ↔ word_below N k)) → ∀ k (pr k mz ∈ d ↔ word_below N k)" Lid)
				(j #"(∀ k (pr k mz ∈ d ↔ word_below N k)) → (pr b mz ∈ d ↔ word_below N b)" (by inst m b))
				(u #"bytes_seq O Y ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d) → pr b x ∈ W ∧ pr b y ∈ W → pr b mz ∈ d → x = y" lce_marked)
				(f #"br_program O Y W N T → (∀ k (pr k mz ∈ d ↔ word_below N k) ∧ sx_ind (br_rule O W) (br_is_blocks u40 empty_class Y d)) → pr b x ∈ W ∧ pr b y ∈ W → x = y" (by taut a r j u))
				(Lmpd h (!! opsElim d f))))
	))
