(define-library (backend baseline proof loop-end-finish)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-calls) word-bits)
		(only (backend baseline proof closed) set-of-block)
		(prefix (only (backend baseline proof loop-end-row) F) backend/baseline/proof/loop-end-row:)
		(prefix (only (backend baseline proof loop-end-refusal) F) backend/baseline/proof/loop-end-refusal:)
		(prefix (only (backend baseline proof loop-end-fixed) F) backend/baseline/proof/loop-end-fixed:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-finish"))
		(import-unit F backend/baseline/proof/loop-end-row:F)
		(import-unit F backend/baseline/proof/loop-end-refusal:F)
		(import-unit F backend/baseline/proof/loop-end-fixed:F)

		(define (lce_checked k) `(yz_lift (yz_lift (yz_lift ,k))))
		(theorem F pub lce_finish ((Q wff) (P L E J M H A In Stop Blocks Count Opens Opens_end Out End Source class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (exit #"ys_refused ⊆ E") (m #"is_set M") (h #"is_set H")
				(ok #"Q → yr_ok_finish L M A In Stop Blocks Count Opens Opens_end Out End Source")
				(rows #"Q → yj_rows L Source A") (tables #"Q → yj_tables Source M A")
				(sink #"(((Q ∧ yp_field M A blf_body = mz) ∧ yp_field M A blf_open = Opens) ∧ yp_field M A blf_blocks_seen = Count) ∧ yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source → yp_at bln_sink_finish (yp_1 A) M H ∈ yk_until P L (ob_K A Out End) E J"))
			#"Q → yp_at bln_finish (yp_1 A) M H ∈ yk_until P L (ob_K A Out End) E J"
			`(:steps
				(s #"Q → yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source" ok)
				(a #"Q → ya_area M A blc_size_arena" (Lsyl (Lsyl anr anll) (Lsyl ef_layout_of s)))
				(n #"Q → yr_ok_next L M A In Stop Blocks Count Opens Opens_end Out End Source" ok)
				(w #"Q → ((ya_word M (pAdd A blf_body) u8 (yp_field M A blf_body) ∧ ya_word M (pAdd A blf_rank) u8 mz) ∧ (ya_word M (pAdd A blf_open) u8 (yp_field M A blf_open) ∧ ya_word M (pAdd A blf_opens) u8 Opens)) ∧ (ya_word M (pAdd A blf_blocks_seen) u8 (yp_field M A blf_blocks_seen) ∧ ya_word M (pAdd A blf_block_count) u8 Count)" (Lsyl lce_finish_words n))
				(r3 #"Q → yp_at bln_refused (rl_2 A (Tb1 u1)) M H ∈ yk_until P L (ob_K A Out End) E J"
					(lce_refused has links exit m h s (La1i ,(word-bits 3))))
				(r4 #"Q → yp_at bln_refused (rl_2 A u4) M H ∈ yk_until P L (ob_K A Out End) E J"
					(lce_refused has links exit m h s (La1i ,(word-bits 4))))
				(b #"Q → yi_body P L (yk_until P L (ob_K A Out End) E J) E (yp_1 A) blb_finish M H"
					(!! yw_finish v has lce_one_env (Lsyl anl s) (Lsyl yp_1_1 (Lsyl yp_bits a)) a
						(Lsyl anl (Lsyl anll w)) (yz_lift (Lsyl anl (Lsyl anlr w))) (yz_lift (Lsyl anr (Lsyl anlr w)))
						(yz_lift (yz_lift (Lsyl anrl w))) (yz_lift (yz_lift (Lsyl anrr w))) ,(lce_checked '(Lsyl anr (Lsyl anll w)))
						(lce_finish_34 has links m h ,(lce_checked 'ok) ,(lce_checked 'rows) ,(lce_checked 'tables) sink)
						,(lce_checked 'r4) (yz_lift (yz_lift r3)) (yz_lift r3)))
				(lce_one_block (ax_mp links anl) m h ,(set-of-block 'finish) ym_pair_set lce_in_finish (ax_mp has blb_at_finish) b)))
	))
