(define-library (backend baseline proof loop-end-refusal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof closed) block-of)
		(prefix (only (backend baseline proof states) theorem name-with of-run run-binder sets variables-of state-pair as-sets ok-of) states:)
		(prefix (only (backend baseline proof loop-end-blocks) F) backend/baseline/proof/loop-end-blocks:)
		(prefix (only (backend baseline proof loop-end-until) F) backend/baseline/proof/loop-end-until:)
		(prefix (only (backend baseline proof elf-finish-refusal) F) backend/baseline/proof/elf-finish-refusal:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-refusal"))
		(import-unit F backend/baseline/proof/loop-end-blocks:F)
		(import-unit F backend/baseline/proof/loop-end-until:F)
		(import-unit F backend/baseline/proof/elf-finish-refusal:F)

		# Project the block number without opening the memory or the parameters
		(define (lce_tag name)
			(define b (block-of name))
			(define vs (states:sets (states:variables-of b)))
			(define is (term->text (states:of-run (states:name-with "yr_is_" name) 'B 'Z)))
			(define tag (string-append "B = bln_" (symbol->string name)))
			(define args (term->text (states:as-sets (states:state-pair b))))
			(define ok (term->text (states:as-sets (states:ok-of b))))
			(define body (foldr (λ (v r) (string-append "∃ " (symbol->string v) " " r)) (string-append "(Z = " args " ∧ " ok ")") vs))
			(states:theorem (states:name-with "lce_tag_" name) 'local (list states:run-binder (cons 'bound (append vs '(set))))
				(string-append is " → " tag) `(:steps (lce_is ,(string-append is " → " tag " ∧ " body) Lid) (Lsyl anl lce_is))))
		(define F (add-decls F (map lce_tag '(refused digits refused_18))))

		(theorem F lce_block_at ((B I class) (x q z set) (inside #"yp_in B ⊆ I"))
			#"zOp q z x ∧ q = B → x ∈ I"
			(proof
				(m #"x ∈ yp_in B ↔ ∃ v x = pair B v" (by member))
				(t #"zOp q z x ∧ q = B → x = pair B z" (mEqTrd (Lsyl (bi1i pair_op) anl) (Lsyl pair_eq1 anr)))
				(e #"zOp q z x ∧ q = B → ∃ v x = pair B v" (by exi t z))
				(Lsyl (ax_mp inside sub_mem) (Lsyl (bi2i m) e))))
		(theorem F pub lce_refusing_in ((L A In Stop Blocks Count Opens Opens_end Out End Source class))
			#"ef_W L A In Stop Blocks Count Opens Opens_end Out End Source ⊆ ob_K A Out End"
			(proof
				(o #"x ∈ ef_W L A In Stop Blocks Count Opens Opens_end Out End Source ↔ ∃ q ∃ z (zOp q z x ∧ ef_refusing L A In Stop Blocks Count Opens Opens_end Out End Source q z)" (bitr set_mem (!! relationBit q z)))
				(d #"ef_refusing L A In Stop Blocks Count Opens Opens_end Out End Source q z → yr_is_refused L A In Stop Blocks Count Opens Opens_end Out End Source q z ∨ (yr_is_digits L A In Stop Blocks Count Opens Opens_end Out End Source q z ∨ yr_is_refused_18 L A In Stop Blocks Count Opens Opens_end Out End Source q z)" Lid)
				(a #"yr_is_refused L A In Stop Blocks Count Opens Opens_end Out End Source q z → q = bln_refused" (!! lce_tag_refused vm vh v2))
				(b #"yr_is_digits L A In Stop Blocks Count Opens Opens_end Out End Source q z → q = bln_digits" (!! lce_tag_digits vm vh v1 v2 v3))
				(c #"yr_is_refused_18 L A In Stop Blocks Count Opens Opens_end Out End Source q z → q = bln_refused_18" (!! lce_tag_refused_18 vm vh v1 v2 v3 v4 v5 v6))
				(r #"zOp q z x ∧ q = bln_refused → x ∈ ob_K A Out End" (lce_block_at lce_in_refused))
				(s #"zOp q z x ∧ q = bln_digits → x ∈ ob_K A Out End" (lce_block_at lce_in_digits))
				(t #"zOp q z x ∧ q = bln_refused_18 → x ∈ ob_K A Out End" (lce_block_at lce_in_refused_18))
				(k #"zOp q z x ∧ ef_refusing L A In Stop Blocks Count Opens Opens_end Out End Source q z → x ∈ ob_K A Out End" (by taut d a b c r s t))
				(ax_mp tru (!! yk_sub x (La1i (Lsyl (!! eex q (!! eex z k)) (bi1i o)))))))

		(theorem F pub lce_refused ((Q wff) (P L E J M H A In Stop Blocks Count Opens Opens_end Out End Source X class)
				(has #"blb_has P") (links #"yw_links P L ∧ yw_alone L") (exit #"ys_refused ⊆ E") (m #"is_set M") (h #"is_set H")
				(ok #"Q → yr_ok_sink_finish L M A In Stop Blocks Count Opens Opens_end Out End Source") (reason #"Q → yb_bits u40 X"))
			#"Q → yp_at bln_refused (rl_2 A X) M H ∈ yk_until P L (ob_K A Out End) E J"
			(proof
				(w #"ef_W L A In Stop Blocks Count Opens Opens_end Out End Source ⊆ yk_until P L (ob_K A Out End) E J"
					(ax_mp (iani (iani lce_refusing_in exit) (ax_mp (ef_refusal has links) yk_safe_part)) lce_part_until))
				(a #"Q → yp_at bln_refused (rl_2 A X) M H ∈ ef_W L A In Stop Blocks Count Opens Opens_end Out End Source"
					(ef_at_refused m h (iand (Lsyl anl ok) (iand (Lsyl anrl ok) (iand (Lsyl anrr ok) reason)))))
				(Lsyl (ax_mp w sub_mem) a)))
	))
