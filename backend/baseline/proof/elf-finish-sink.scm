(define-library (backend baseline proof elf-finish-sink)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof closed) set-of-block)
		(prefix (only (backend baseline proof elf-finish-patch) F) backend/baseline/proof/elf-finish-patch:)
		(prefix (only (backend baseline proof elf-finish-stdout) F) backend/baseline/proof/elf-finish-stdout:)
		(prefix (only (backend baseline proof walk-control) F) backend/baseline/proof/walk-control:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/elf-finish-sink"))
		(import-unit F backend/baseline/proof/elf-finish-patch:F)
		(import-unit F backend/baseline/proof/elf-finish-stdout:F)
		(import-unit F backend/baseline/proof/walk-control:F)

		# The walk reads Out_end only for a nonzero entry count
		(theorem F ef_no_entry ((Q wff) (M A class)) #"Q ∧ ¬ mz = mz → ya_word M (pAdd A blf_out_end) u8 mz"
			'(sylc absurdr (La1i mEqId) anr))
		(theorem F ef_no_page ((Q R S T wff)) #"((Q ∧ ¬ mz = mz) ∧ R) ∧ S → T"
			'(sylc absurdr (La1i mEqId) (Lsyl anr anll)))
		(theorem F ef_sink_body ((Q wff) (P L M H A In Stop Blocks Count Opens Opens_end Out End Source Pos class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (m #"is_set M") (h #"is_set H")
				(r #"Q → yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source")
				(g #"Q → yw_get M (pAdd A blf_entry_count) = mz") (f #"Q → ef_header M Out")
				(d #"Q → ef_layout M A Blocks Out End Pos"))
			#"Q → yi_body P L (yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class) (ef_exits M H Out (yw_sub u40 Pos Out)) (yp_1 A) blb_sink_finish M H"
			(proof
				(l #"yw_links P L" (ax_mp links anl))
				(a #"Q → ya_area M A blc_size_arena" (Lsyl anr (Lsyl anll d)))
				(w #"Q → ya_word M (pAdd A blf_entry_count) u8 mz" (Lsyl ef_entry_zero (iand (Lsyl anll d) g)))
				(c #"((Q ∧ paLT (yw_sub u40 Pos Out) blc_most) ∧ mz = mz) ∧ ef_patch M n Out (yw_sub u40 Pos Out) → pair bln_compiled (pair (yp_1 A) (pair n H)) ∈ yk_until P L yk_all (ef_exits M H Out (yw_sub u40 Pos Out)) empty_class"
					(Lsyl (ef_patched has l h) (iand (Lsyl (iand (yz_lift (iand d f)) anr) anll) anr)))
				(!! yw_sink_finish n has ef_one_env (Lsyl anl r) (Lsyl yp_1_1 (Lsyl yp_bits a)) a (Lsyl anl (Lsyl anlr d)) (Lsyl anr (Lsyl anlr d))
					(yz_lift (anld (Lsyl ef_patch_room d))) (yz_lift (anrd (Lsyl ef_patch_room d))) (yz_lift w) c ef_no_entry ef_no_page ef_no_page
					(Lsyl (ef_refused_until has links m h) (iand (yz_lift r) anr)))))
		(theorem F ef_sink_label () #"is_set bln_sink_finish" (set-of-block 'sink_finish))
		(theorem F pub ef_sink_finish ((P L M H A In Stop Blocks Count Opens Opens_end Out End Source class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (m #"is_set M") (h #"is_set H"))
			#"yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source ∧ (yw_get M (pAdd A blf_entry_count) = mz ∧ ef_header M Out) → pair bln_sink_finish (pair (yp_1 A) (pair M H)) ∈ yk_until P L yk_all (ef_exits M H Out (yw_sub u40 (yw_get M (pAdd A blf_pos)) Out)) empty_class"
			'(ef_one_block (ax_mp links anl) m h ef_sink_label ym_pair_set (ax_mp has blb_at_sink_finish)
				(ef_sink_body has links m h anl anrl anrr (Lsyl ef_layout_of anl))))
	))
