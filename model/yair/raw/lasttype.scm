(define-library (model yair raw lasttype)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw canonical) F) model/yair/raw/canonical:)
		(prefix (only (model yair raw shape) F) model/yair/raw/shape:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/lasttype"))
		(import-unit F model/yair/raw/canonical:F)
		(import-unit F model/yair/raw/shape:F)
		# A value of the right type supplies the width when no write precedes the cut
		(theorem F yc_last_exists ((P T M W N L Y class) (bound x set))
			#"ym_wf P T M → pNat N → yc_typed L Y → ∃ x yc_last M W N L x"
			(proof
				(f #"pNat N → yc_clear W N L ∨ ∃ j yc_latest W N L j" (!! yc_find j))
				(i #"ym_wf P T M → yc_typed L Y → ∃ x yc_initial M L x" (!! yc_initial_some x))
				(c #"yc_clear W N L → ∃ x yc_initial M L x → ∃ x yc_last M W N L x" (!! eximd x yc_last_of_clear))
				(e #"yc_latest W N L j → x = yc_val (value W j) → yc_last M W N L x" (exp (Lmpd (opsSym anr) (Lsyl yc_last_of_latest anl))))
				(w #"yc_latest W N L j → ∃ x yc_last M W N L x" (Lmpd (La1i yc_val_set) (!! eximd x e)))
				(h #"∃ j yc_latest W N L j → ∃ x yc_last M W N L x" (!! eex j w))
				(by taut f i c h)))
		(theorem F yc_last_some ((P T M W N L Y class) (bound x set))
			#"ym_wf P T M → yc_shape W N → yc_typed L Y → ∃ x yc_last M W N L x"
			(proof
				(n #"yc_shape W N → pNat N" (Lsyl seq_nat yc_shape_seq))
				(h #"ym_wf P T M → pNat N → yc_typed L Y → ∃ x yc_last M W N L x" (!! yc_last_exists x))
				(by taut n h)))
		(theorem F yc_latest_typed ((W N L X class) (j set))
			#"yc_shape W N → yc_latest W N L j ∧ yc_val (value W j) = X → yc_typed L X"
			(proof
				(d #"yc_latest W N L j → pNat j ∧ paLT j N ∧ yc_write W j L" yc_latest_data)
				(b #"pNat j ∧ paLT j N → word_below N j" (iand (Lsyl lit_fin anl) anr))
				(w #"yc_write W j L → yc_kind (value W j) = kind_write ∧ yc_loc (value W j) = L" yc_write_at)
				(v #"yc_shape W N → word_below N j → yc_valid (value W j)" yc_shape_valid)
				(t #"yc_valid (value W j) → yc_kind (value W j) = kind_read ∨ yc_kind (value W j) = kind_write → ¬ yc_ord (value W j) = ord_sc ∧ yc_typed (yc_loc (value W j)) (yc_val (value W j))" yc_valid_access)
				(c #"yc_loc (value W j) = L ∧ yc_val (value W j) = X → (yc_typed (yc_loc (value W j)) (yc_val (value W j)) ↔ yc_typed L X)" (by congr))
				(by taut d b w v t c)))
		(theorem F yc_last_typed ((M W N L X class)) #"yc_shape W N → yc_last M W N L X → yc_typed L X"
			'(!! yc_last_elim j (La1i (Lsyl yc_initial_typed anr)) yc_latest_typed))
	))
