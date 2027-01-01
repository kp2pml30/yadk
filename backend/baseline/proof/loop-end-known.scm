(define-library (backend baseline proof loop-end-known)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-state) F) backend/baseline/proof/loop-state:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-known"))
		(import-unit F backend/baseline/proof/loop-state:F)

		(theorem F pub lce_i_nat ((O W Y F Z G A H B C U J M V N S D P I K class))
			#"lc_state O W Y F Z G A H B C U J M V N S D P I K → pNat I" '(Lsyl anl anlr))
		(theorem F pub lce_label_state ((O W Y F Z G A H B C U J M V N S D P I K class))
			#"lc_state O W Y F Z G A H B C U J M V N S D P I K → ll_state M A H B C (natv Z) S" 'anrl)
		(theorem F pub lce_known ((O W Y F Z A C U J M V N S D P I K class))
			#"lc_rest O W Y F Z A C U J M V N S D P I K → lc_known W M C Z D I K" '(Lsyl anrl anrr))
		(theorem F pub lce_sites ((O W Y F Z A C U J M V N S D P I K class))
			#"lc_rest O W Y F Z A C U J M V N S D P I K → lc_sites M U Z S N" '(Lsyl anl anrr))
		(theorem F pub lce_open ((O W Y F Z G A H B C U J M V N S D P I class))
			#"lc_between O W Y F Z G A H B C U J M V N S D P I → lc_open W M A H B C U Z S V D empty_class" '(Lsyl anr anrr))

		(theorem F lce_known_view ((W M C Z D I K class) (bound l m v x set))
			#"lc_known W M C Z D I K → ∀ l (pr l mz ∈ D → (∃ x pr l x ∈ W ∧ ∃ v ll_set (ll_entry M C l) v)) ∧ ∀ l ∀ v (word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → (¬ paLT (x_addr I) v ∧ (K = mz → paLT v (x_addr I))) ∧ ∀ m (word_below (natv Z) m ∧ ll_set (ll_entry M C m) v → l = m))" 'Lid)
		(theorem F pub lce_seen ((W M C Z D I K class) (bound l x v set))
			#"lc_known W M C Z D I K → pr l mz ∈ D → (∃ x pr l x ∈ W ∧ ∃ v ll_set (ll_entry M C l) v)"
			'(Lsyl (!! eal l) (anld (!! lce_known_view l m v x))))
		(theorem F lce_known_at ((W M C Z D I K class) (bound l m v set))
			#"lc_known W M C Z D I K ∧ (word_below (natv Z) l ∧ ll_set (ll_entry M C l) v) → (¬ paLT (x_addr I) v ∧ (K = mz → paLT v (x_addr I))) ∧ ∀ m (word_below (natv Z) m ∧ ll_set (ll_entry M C m) v → l = m)"
			'(imp (Lsyl (!! eal v) (Lsyl (!! eal l) (anrd (!! lce_known_view l m v x))))))
		(theorem F pub lce_strict ((W M C Z D I class) (bound l v set))
			#"lc_known W M C Z D I mz → word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → paLT v (x_addr I)"
			'(exp (Lmpd (La1i mEqId) (Lsyl anlr (!! lce_known_at l m v)))))
		(theorem F pub lce_unique ((W M C Z D I K class) (bound l m v set))
			#"lc_known W M C Z D I K → word_below (natv Z) l ∧ ll_set (ll_entry M C l) v → word_below (natv Z) m ∧ ll_set (ll_entry M C m) v → l = m"
			'(exp (Lsyl (!! eal m) (anrd (!! lce_known_at l m v)))))
	))
