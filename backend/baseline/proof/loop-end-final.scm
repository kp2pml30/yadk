(define-library (backend baseline proof loop-end-final)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-guarded) F) backend/baseline/proof/loop-end-guarded:)
		(prefix (only (backend baseline proof loop-end-raw) F) backend/baseline/proof/loop-end-raw:)
		(prefix (only (backend baseline proof loop-end-sink) F) backend/baseline/proof/loop-end-sink:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-final"))
		(import-unit F backend/baseline/proof/loop-end-guarded:F)
		(import-unit F backend/baseline/proof/loop-end-raw:F)
		(import-unit F backend/baseline/proof/loop-end-sink:F)

		# Keep the coverage binder fresh for the file proof under the sink continuation
		(theorem F lce_rebind ((D Z class) (bound k r set))
			#"(∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)) → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)"
			(proof
				(a #"(∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)) → ∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)" Lid)
				(i #"(∀ k (pr k mz ∈ D ↔ word_below (natv Z) k)) → (pr r mz ∈ D ↔ word_below (natv Z) r)" (by inst a r))
				(!! iald r i)))
		(theorem F lce_continue ((Q wff) (Prog L O W Y Z In Stop H B Source A C U J End class)
				(F V N S D P I M Tr set) (bound r set)
				(has #"blb_has Prog") (links #"yw_links Prog L ∧ yw_alone L")
				(run #"Q → lc_run O W Y F Z In Stop H B Source") (program #"Q → br_program O Y W (natv Z) mz")
				(between #"Q → lc_between O W Y F Z In A H B C U J M V N S D P I") (out #"Q → ef_out Tr mz")
				(sink #"Q → yr_ok_sink_finish L M A In Stop C (natv Z) U J H End Source")
				(zero #"Q → yp_field M A blf_entry_count = mz") (pos #"Q → yp_field M A blf_pos = pAdd H I")
				(none #"Q → N = mz") (all #"Q → ∀ r (pr r mz ∈ D ↔ word_below (natv Z) r)"))
			#"Q → yp_at bln_sink_finish (yp_1 A) M Tr ∈ yk_until Prog L (ob_K A H End) (lce_exits W) empty_class"
			'(!! lce_sink n has links set_is_set set_is_set sink zero out
				(!! lce_raw_patch r ls b v set_is_set (Lsyl between anll) (Lsyl sink anll) (Lsyl pos anll) (Lsyl none anll)
					(Lsyl all anll) anlr anr (Lsyl run anll) (Lsyl program anll))))
		(theorem F pub lce_end ((Q wff) (Prog L O W Y Z In Stop H B Source A C U J End class)
				(F V N S D P I M Tr set)
				(has #"blb_has Prog") (links #"yw_links Prog L ∧ yw_alone L")
				(run #"Q → lc_run O W Y F Z In Stop H B Source") (program #"Q → br_program O Y W (natv Z) mz")
				(between #"Q → lc_between O W Y F Z In A H B C U J M V N S D P I")
				(ok #"Q → yr_ok_next L M A In Stop C (natv Z) U J H End Source")
				(rows #"Q → yj_rows L Source A") (tables #"Q → yj_tables Source M A")
				(stop #"Q → yp_field M A blf_next = Stop") (out #"Q → ef_out Tr mz"))
			#"Q → yp_at bln_next (yp_1 A) M Tr ∈ yk_until Prog L (ob_K A H End) (lce_exits W) empty_class"
			'(!! lce_guarded k has links lce_refused_sub set_is_set set_is_set run between ok rows tables stop
				(!! lce_continue r has links (Lsyl run anll) (Lsyl program anll) (Lsyl between anll) (Lsyl out anll)
					anlr (Lsyl anll anrl) (Lsyl anlr anrl) (Lsyl anlr anrr) (Lsyl (!! lce_rebind k r) (Lsyl anrr anrr)))))
	))
