(define-library (backend baseline proof loop-end-mark)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof open-kept) F) backend/baseline/proof/open-kept:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-mark"))
		(import-unit F backend/baseline/proof/open-kept:F)

		(theorem F pub lce_head_at ((O P W B S K R class) (x set))
			#"br_head O P W B S K R → (pr B x ∈ W ↔ x = pr S K)"
			(proof
				(h #"br_head O P W B S K R → ∃ e ((∀ w (pr B w ∈ W ↔ w = pr S K) ∧ br_record O P (br_put mz mz mz B mz mz mz) e R) ∧ (br_row S e ∧ ∀ j ∀ t (word_below e j ∧ pr (ms j) t ∈ S → ∃ v (br_item O P j v ∧ br_kind t v))))" Lid)
				(a #"br_head O P W B S K R → ∀ w (pr B w ∈ W ↔ w = pr S K)" (Lsyl (!! eex e anll) h))
				(by inst a x)))
		(theorem F pub lce_mark ((O P W B S K R D class) (b x y set))
			#"br_head O P W B S K R → pr b x ∈ W ∧ pr b y ∈ W → pr b mz ∈ yb_set D B mz → pr b mz ∈ D ∨ x = y"
			(proof
				(m #"pr b mz ∈ yb_set D B mz ↔ (b = B ∧ mz = mz ∨ ¬ b = B ∧ pr b mz ∈ D)" (!! ob_set_at w))
				(c #"b = B → (pr b x ∈ W ∧ pr b y ∈ W ↔ pr B x ∈ W ∧ pr B y ∈ W)" (by congr))
				(h #"br_head O P W B S K R → (pr B x ∈ W ↔ x = pr S K)" lce_head_at)
				(k #"br_head O P W B S K R → (pr B y ∈ W ↔ y = pr S K)" lce_head_at)
				(t #"x = pr S K ∧ y = pr S K → x = y" (mEqTrd anl (opsSym anr)))
				(by taut m c h k t)))
	))
