(define-library (backend baseline proof loop-end-sink)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof loop-end-compiled) F) backend/baseline/proof/loop-end-compiled:)
		(prefix (only (backend baseline proof loop-end-widen) F) backend/baseline/proof/loop-end-widen:)
		(prefix (only (backend baseline proof elf-finish-sink) F) backend/baseline/proof/elf-finish-sink:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-sink"))
		(import-unit F backend/baseline/proof/loop-end-compiled:F)
		(import-unit F backend/baseline/proof/loop-end-widen:F)
		(import-unit F backend/baseline/proof/elf-finish-sink:F)

		(theorem F pub lce_sink ((Q wff) (Prog L M Tr A In Stop C Count U J H End Source W class) (bound n set)
				(has #"blb_has Prog") (links #"yw_links Prog L ∧ yw_alone L") (m #"is_set M") (tr #"is_set Tr")
				(sink #"Q → yr_ok_sink_finish L M A In Stop C Count U J H End Source")
				(zero #"Q → yp_field M A blf_entry_count = mz") (out #"Q → ef_out Tr mz")
				(file #"(Q ∧ paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_most) ∧ ef_patch M n H (yw_sub u40 (yp_field M A blf_pos) H) → ef_ready M n H (yw_sub u40 (yp_field M A blf_pos) H) ∧ rawFile W (bytes_slice n H (yw_sub u40 (yp_field M A blf_pos) H))"))
			#"Q → yp_at bln_sink_finish (yp_1 A) M Tr ∈ yk_until Prog L (ob_K A H End) (lce_exits W) empty_class"
			(proof
				(l #"yw_links Prog L" (ax_mp links anl))
				(d #"Q → ef_layout M A C H End (yp_field M A blf_pos)" (Lsyl ef_layout_of sink))
				(a #"Q → ya_area M A blc_size_arena" (Lsyl anr (Lsyl anll d)))
				(w #"Q → ya_word M (pAdd A blf_entry_count) u8 mz" (Lsyl ef_entry_zero (iand (Lsyl anll d) zero)))
				# Widen for every possible patch before specializing to the compiled successor
				(e #"Q → ef_exits M Tr H (yw_sub u40 (yp_field M A blf_pos) H) ⊆ lce_exits W" (!! lce_widen n out file))
				(c #"((Q ∧ paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_most) ∧ mz = mz) ∧ ef_patch M n H (yw_sub u40 (yp_field M A blf_pos) H) → yp_at bln_compiled (yp_1 A) n Tr ∈ yk_until Prog L (ob_K A H End) (lce_exits W) empty_class"
					(lce_compiled has l tr (Lsyl d (Lsyl anl anll)) (Lsyl (anld file) (iand anll anr)) (Lsyl e (Lsyl anl anll))))
				(r #"Q ∧ ¬ paLT (yw_sub u40 (yp_field M A blf_pos) H) blc_most → yp_at bln_refused (rl_2 A (Tb1 u4)) M Tr ∈ yk_until Prog L (ob_K A H End) (lce_exits W) empty_class"
					(lce_refused has links lce_refused_sub m tr (yz_lift sink) (La1i ef_reason)))
				(y #"Q → yi_body Prog L (yk_until Prog L (ob_K A H End) (lce_exits W) empty_class) (lce_exits W) (yp_1 A) blb_sink_finish M Tr"
					(!! yw_sink_finish n has ef_one_env (Lsyl anl sink) (Lsyl yp_1_1 (Lsyl yp_bits a)) a (Lsyl anl (Lsyl anlr d)) (Lsyl anr (Lsyl anlr d))
						(yz_lift (anld (Lsyl ef_patch_room d))) (yz_lift (anrd (Lsyl ef_patch_room d))) (yz_lift w) c ef_no_entry ef_no_page ef_no_page r))
				(lce_one_block l m tr ef_sink_label ym_pair_set lce_in_sink_finish (ax_mp has blb_at_sink_finish) y)))
	))
