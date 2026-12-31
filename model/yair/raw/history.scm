(define-library (model yair raw history)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw latest) F) model/yair/raw/latest:)
		(prefix (only (model yair raw paths) F) model/yair/raw/paths:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/history"))
		(import-unit F model/yair/raw/latest:F)
		(import-unit F model/yair/raw/paths:F)
		# Only the actions before J matter
		(def F local yc_history ((W V J class) (dummy i set)) wff #"∀ i (word_below J i → value W i = value V i)")
		(theorem F yc_history_of ((bound i set) (G wff) (W V J class) (h #"G → word_below J i → value W i = value V i"))
			#"G → yc_history W V J" '(!! iald i h))
		(theorem F yc_history_at ((W V J class) (i set)) #"yc_history W V J → word_below J i → value W i = value V i"
			(proof
				(h #"yc_history W V J → ∀ k (word_below J k → value W k = value V k)" Lid)
				(by inst h i)))
		(theorem F yc_history_value ((W V J K class)) #"yc_history W V J → pNat K ∧ paLT K J → value W K = value V K"
			(proof
				(a #"yc_history W V J → word_below J k → value W k = value V k" yc_history_at)
				(c #"k = K → (paLT k J ∧ value W k = value V k ↔ paLT K J ∧ value W K = value V K)" (by congr))
				(l #"k = K → (paLT k J ↔ paLT K J)" (by congr))
				(f #"yc_history W V J → finiteNat k ∧ k = K → paLT K J → value W K = value V K" (by taut a c l (word_below J k)))
				(h #"yc_history W V J → pNat K → paLT K J → value W K = value V K" (!! opsElim k f))
				(by taut h)))
		(theorem F yc_history_write ((W V J K L class)) #"yc_history W V J → pNat K ∧ paLT K J → (yc_write W K L ↔ yc_write V K L)"
			(proof
				(c #"value W K = value V K → (yc_write W K L ↔ yc_write V K L)" (by congr))
				(syl6 c yc_history_value)))
		(theorem F yc_history_clear ((W V J L class)) #"yc_history W V J → (yc_clear W J L ↔ yc_clear V J L)"
			(proof
				(a #"yc_history W V J → word_below J i → value W i = value V i" yc_history_at)
				(c #"value W i = value V i → (yc_write W i L ↔ yc_write V i L)" (by congr))
				(h #"yc_history W V J → ((word_below J i → ¬ yc_write W i L) ↔ (word_below J i → ¬ yc_write V i L))" (by taut a c))
				(!! aleqd i h)))
		(theorem F yc_history_latest ((W V J L K class)) #"yc_history W V J → (yc_latest W J L K ↔ yc_latest V J L K)"
			(proof
				(w #"yc_history W V J → pNat K ∧ paLT K J → (yc_write W K L ↔ yc_write V K L)" yc_history_write)
				(d #"yc_history W V J → (pNat K ∧ paLT K J ∧ yc_write W K L ↔ pNat K ∧ paLT K J ∧ yc_write V K L)" (by taut w))
				(a #"yc_history W V J → word_below J i → value W i = value V i" yc_history_at)
				(c #"value W i = value V i → (yc_write W i L ↔ yc_write V i L)" (by congr))
				(h #"yc_history W V J → ((word_below J i ∧ paLT K i → ¬ yc_write W i L) ↔ (word_below J i ∧ paLT K i → ¬ yc_write V i L))" (by taut a c))
				(aneqd d (!! aleqd i h))))
		# An inclusion preserves the history through the length N of the shorter sequence
		(theorem F yc_included_value ((W N V R class) (i set))
			#"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → word_below N i → value W i = value V i"
			(proof
				(t #"seq_of W N seq_univ → word_below N i → ∃ a bytes_at W i a" (!! seq_total a))
				(p #"yq_included W V → bytes_at W i a → bytes_at V i a" yq_included_at)
				(w #"seq_of W N seq_univ → bytes_at W i a → value W i = a" yc_value_at)
				(v #"seq_of V R seq_univ → bytes_at V i a → value V i = a" yc_value_at)
				(e #"value W i = a → value V i = a → value W i = value V i" Teqtr4)
				(f #"seq_of W N seq_univ ∧ seq_of V R seq_univ ∧ yq_included W V → bytes_at W i a → value W i = value V i" (by taut p w v e))
				(h #"seq_of W N seq_univ ∧ seq_of V R seq_univ ∧ yq_included W V → ∃ a bytes_at W i a → value W i = value V i" (!! opsElim a f))
				(by taut t h)))
		(theorem F yc_included_history ((W N V R J class))
			#"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → pNat J ∧ ¬ paLT N J → yc_history W V J"
			(proof
				(v #"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → word_below N i → value W i = value V i" yc_included_value)
				(n #"seq_of W N seq_univ → pNat N" seq_nat)
				(m #"word_below J i → pNat i" (word_belowNat Lid))
				(b #"pNat J ∧ pNat N ∧ ¬ paLT N J → pNat i ∧ paLT i J → paLT i N" yc_lt_bound)
				(g #"seq_of W N seq_univ → pNat J ∧ ¬ paLT N J → word_below J i → word_below N i" (by taut n m b (word_below J i) (word_below N i)))
				(h #"seq_of W N seq_univ ∧ seq_of V R seq_univ ∧ yq_included W V ∧ (pNat J ∧ ¬ paLT N J) → word_below J i → value W i = value V i" (by taut v g))
				(exp (exp (exp (!! yc_history_of i h))))))
		(theorem F yc_included_at ((W N V R J class) (i set))
			#"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → pNat J ∧ ¬ paLT N J → word_below J i → value W i = value V i"
			'(exp (exp (exp (Lsyl yc_history_at (imp (imp (imp yc_included_history))))))))
		(theorem F yc_included_clear ((W N V R J L class))
			#"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → pNat J ∧ ¬ paLT N J → (yc_clear W J L ↔ yc_clear V J L)"
			'(exp (exp (exp (Lsyl yc_history_clear (imp (imp (imp yc_included_history))))))))
		(theorem F yc_included_latest ((W N V R J L K class))
			#"seq_of W N seq_univ → seq_of V R seq_univ → yq_included W V → pNat J ∧ ¬ paLT N J → (yc_latest W J L K ↔ yc_latest V J L K)"
			'(exp (exp (exp (Lsyl yc_history_latest (imp (imp (imp yc_included_history))))))))
	))
