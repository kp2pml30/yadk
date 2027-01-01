(define-library (backend baseline proof loop-end-next)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof closed) set-of-block)
		(prefix (only (backend baseline proof loop-end-finish) F) backend/baseline/proof/loop-end-finish:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-next"))
		(import-unit F backend/baseline/proof/loop-end-finish:F)

		# Instantiate the ten reads of the unreachable pop with zero
		(theorem F lce_no_pop ((Q R wff) (X class)) #"Q ∧ ¬ X = X → R"
			'(sylc absurdr (La1i mEqId) anr))
		(theorem F lce_no_read ((Q wff) (X M Y class)) #"Q ∧ ¬ X = X → ya_word M Y u8 mz"
			'lce_no_pop)
		(theorem F pub lce_next ((Q wff) (P L E J M H A In Stop Blocks Count Opens Opens_end Out End Source class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (exit #"ys_refused ⊆ E") (m #"is_set M") (h #"is_set H")
				(ok #"Q → yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source")
				(rows #"Q → yj_rows L Source A") (tables #"Q → yj_tables Source M A")
				(stop #"Q → yp_field M A blf_next = Stop")
				(sink #"(((Q ∧ yp_field M A blf_body = mz) ∧ yp_field M A blf_open = Opens) ∧ yp_field M A blf_blocks_seen = Count) ∧ yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yp_at bln_sink_finish (yp_1 A) M H ∈ yk_until P L (ob_K A Out End) E J"))
			#"Q → yp_at bln_next (yp_1 A) M H ∈ yk_until P L (ob_K A Out End) E J"
			`(:steps
				(s #"Q → yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source" ok)
				(a #"Q → ya_area M A blc_size_arena" (Lsyl (Lsyl anr anll) (Lsyl ef_layout_of s)))
				(w #"Q → (ya_word M (pAdd A blf_top) u8 (pAdd A blf_stack) ∧ ya_off (pAdd A blf_stack) A blf_stack blf_blocks) ∧ (ya_word M (pAdd A blf_next) u8 (yp_field M A blf_next) ∧ ya_word M A u8 Stop)" (Lsyl lce_next_words ok))
				(f #"Q → yp_at bln_finish (yp_1 A) M H ∈ yk_until P L (ob_K A Out End) E J"
					(lce_finish has links exit m h ok rows tables sink))
				(b #"Q → yi_body P L (yk_until P L (ob_K A Out End) E J) E (yp_1 A) blb_next M H"
					(!! yw_next v has lce_one_env (Lsyl anl s) (Lsyl yp_1_1 (Lsyl yp_bits a)) a
						(Lsyl anll w) (Lsyl anlr w) (yz_lift (Lsyl anrl w)) (yz_lift (Lsyl anrr w))
						(yz_lift (yz_lift f)) (sylc absurdr (Lsyl stop anll) anr)
						lce_no_pop lce_no_read lce_no_pop (yz_lift (yz_lift lce_no_pop))
						(yz_lift lce_no_read) (yz_lift lce_no_read) (yz_lift lce_no_read)
						(yz_lift lce_no_read) (yz_lift lce_no_read) (yz_lift lce_no_read)
						(yz_lift lce_no_read) (yz_lift lce_no_read) (yz_lift lce_no_read)
						(yz_lift (yz_lift lce_no_pop))))
				(lce_one_block (ax_mp links anl) m h ,(set-of-block 'next) ym_pair_set lce_in_next (ax_mp has blb_at_next) b)))
	))
