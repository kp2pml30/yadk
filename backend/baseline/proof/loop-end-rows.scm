(define-library (backend baseline proof loop-end-rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-arms) F) backend/baseline/proof/loop-end-arms:)
		(prefix (only (backend baseline proof loop-end-program) F) backend/baseline/proof/loop-end-program:)
		(prefix (only (backend baseline proof loop-end-total) F) backend/baseline/proof/loop-end-total:)
		(prefix (only (backend baseline proof raw-elf-rows) F) backend/baseline/proof/raw-elf-rows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-rows"))
		(import-unit F backend/baseline/proof/loop-end-arms:F)
		(import-unit F backend/baseline/proof/loop-end-program:F)
		(import-unit F backend/baseline/proof/loop-end-total:F)
		(import-unit F backend/baseline/proof/raw-elf-rows:F)

		(theorem F pub lce_open_rows ((W M A H B C U Z S V D N class) (bound e l set))
			#"lc_open W M A H B C U Z S V D empty_class ∧ (lc_waiting V N ∧ N = mz) → lc_file M A H B C Z S e l → lc_rows W e l Z D"
			'(exp (Lmpd (iand (La1i empty_sub) (Lsyl lce_arms anlr)) (anrd (sylc (!! lc_open_at e l) anll anr)))))
		(theorem F lce_row_at ((W E Ls Z D class) (bound b x set))
			#"lc_rows W E Ls Z D → pr b x ∈ W ∧ pr b mz ∈ D → rbe_row W E (lc_layout Ls Z) Ls Z (pr b x)"
			'(Lsyl (!! eal x) (!! eal b)))
		(theorem F lce_row_of ((Q wff) (W E Ls Z D class) (bound b x r set)
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)") (rows #"Q → lc_rows W E Ls Z D"))
			#"Q ∧ r ∈ W → r = pr b x ∧ word_below (natv Z) b → rbe_row W E (lc_layout Ls Z) Ls Z r"
			(proof
				(m #"Q → (pr b mz ∈ D ↔ word_below (natv Z) b)" (Lsyl (!! eal b) all))
				(g #"Q → pr b x ∈ W ∧ pr b mz ∈ D → rbe_row W E (lc_layout Ls Z) Ls Z (pr b x)" (Lsyl (!! lce_row_at b x) rows))
				(c #"r = pr b x → (r ∈ W ↔ pr b x ∈ W)" (by congr))
				(f #"r = pr b x → (rbe_row W E (lc_layout Ls Z) Ls Z r ↔ rbe_row W E (lc_layout Ls Z) Ls Z (pr b x))" rbe_rowCong)
				(by taut m g c f)))
		(theorem F pub lce_rows ((Q wff) (O Y W T M C Z D I K E Ls class) (bound b set)
				(program #"Q → br_program O Y W (natv Z) T") (known #"Q → lc_known W M C Z D I K")
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)") (rows #"Q → lc_rows W E Ls Z D"))
			#"Q → rbe_rows W E (lc_layout Ls Z) Ls Z"
			(proof
				(s #"Q ∧ r ∈ W → ∃ b ∃ x (r = pr b x ∧ word_below (natv Z) b)" (sylc (!! lce_shape b x) (anwl program) anr))
				(h #"Q ∧ r ∈ W → rbe_row W E (lc_layout Ls Z) Ls Z r" (Lmpd s (!! opsElim b (!! opsElim x (!! lce_row_of b x r all rows)))))
				(iand (!! iald r (exp h)) (!! iald b (!! lce_total b x known all)))))
	))
