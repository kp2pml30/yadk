(define-library (backend baseline proof loop-end-fitting)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-rows) F) backend/baseline/proof/loop-end-rows:)
		(prefix (only (backend baseline proof loop-end-transport) F) backend/baseline/proof/loop-end-transport:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-fitting"))
		(import-unit F backend/baseline/proof/loop-end-rows:F)
		(import-unit F backend/baseline/proof/loop-end-transport:F)

		(theorem F pub lce_file_labels ((M A H B C Z S E Ls class))
			#"lc_file M A H B C Z S E Ls → sx_isLabels Ls ∧ abs_lb Ls"
			(with-dummies (l v x t) '(Lsyl anrl anl)))
		(theorem F pub lce_fitting ((Q wff) (O Y W T M A H B C U Z S V N D I K E class) (bound b ls set)
				(program #"Q → br_program O Y W (natv Z) T")
				(known #"Q → lc_known W M C Z D I K")
				(all #"Q → ∀ b (pr b mz ∈ D ↔ word_below (natv Z) b)")
				(open #"Q → lc_open W M A H B C U Z S V D empty_class")
				(none #"Q → lc_waiting V N ∧ N = mz") (es #"Q → is_set E"))
			#"Q → lc_file M A H B C Z S E ls → rbe_rows W E (lc_layout ls Z) ls Z"
			(proof
				(f #"e = E → (lc_file M A H B C Z S e ls ↔ lc_file M A H B C Z S E ls)" (by congr))
				(c #"e = E → (rbe_rows W e (lc_layout ls Z) ls Z ↔ rbe_rows W E (lc_layout ls Z) ls Z)"
					(Lsyl lce_transport (iand Lid (iand (La1i mEqId) (La1i mEqId)))))
				(r #"Q ∧ lc_file M A H B C Z S e ls → lc_rows W e ls Z D"
					(sylc (!! lce_open_rows e ls) (anwl (iand open none)) anr))
				(h #"Q ∧ lc_file M A H B C Z S e ls → rbe_rows W e (lc_layout ls Z) ls Z"
					(!! lce_rows b (anwl program) (anwl known) (anwl all) r))
				(exp (!! opsUse e (anwl es) (mpbid (Lsyl c anr) (Lsyl h (iand anll (mpbird (Lsyl f anr) anlr))))))))
	))
