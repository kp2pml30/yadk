(define-library (backend baseline proof loop-end-head)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-open) F) backend/baseline/proof/loop-open:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-head"))
		(import-unit F backend/baseline/proof/loop-open:F)

		(theorem F pub lce_head ((W M A H B C U Z S V D T E class) (bound l set))
			#"lc_open W M A H B C U Z S V D T ∧ (is_set E ∧ lc_file M A H B C Z S E l) → lc_head E"
			(proof
				(f #"e = E → (lc_file M A H B C Z S e l ↔ lc_file M A H B C Z S E l)" (by congr))
				(h #"e = E → (lc_head e ↔ lc_head E)" (by congr))
				(r #"lc_open W M A H B C U Z S V D T ∧ lc_file M A H B C Z S e l → lc_head e"
					(anld (sylc (!! lc_open_at e l) anl anr)))
				(!! opsUse e anrl (mpbid (Lsyl h anr) (Lsyl r (iand anll (mpbird (Lsyl f anr) (Lsyl anrr anl))))))))
	))
