(define-library (model yair raw canonical)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw last) F) model/yair/raw/last:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/canonical"))
		(import-unit F model/yair/raw/last:F)
		# Every read takes the last value of its own location
		(def F local yc_canonical ((M W N class) (dummy i set)) wff
			#"∀ i (word_below N i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i)))")
		(theorem F yc_canonical_of ((bound i set) (G wff) (M W N class)
				(h #"G → word_below N i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i))"))
			#"G → yc_canonical M W N" '(!! iald i h))
		(theorem F yc_canonical_at ((M W N class) (i set))
			#"yc_canonical M W N → word_below N i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i))"
			(proof
				(h #"yc_canonical M W N → ∀ j (word_below N j ∧ yc_kind (value W j) = kind_read → yc_last M W j (yc_loc (value W j)) (yc_val (value W j)))" Lid)
				(by inst h i)))
		(theorem F yc_canonical_zero ((M W class)) #"yc_canonical M W mz"
			(proof
				(n #"word_below mz i → pNat i" (word_belowNat Lid))
				(l #"pNat i → ¬ paLT i mz" ordZeroLeast)
				(h #"word_below mz i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i))" (by taut n l (word_below mz i)))
				(!! ax_gen i h)))
		(theorem F yc_history_before ((W V N I class)) #"yc_history W V N → paLT I N → yc_history W V I"
			(proof
				(a #"yc_history W V N → word_below N j → value W j = value V j" yc_history_at)
				(n #"word_below I j → pNat j" (word_belowNat Lid))
				(t #"pNat j → paLT j I → paLT I N → paLT j N" ordTrans)
				(h #"yc_history W V N ∧ paLT I N → word_below I j → value W j = value V j" (by taut a n t (word_below I j) (word_below N j)))
				(exp (!! yc_history_of j h))))
		(theorem F yc_history_canonical ((M W V N class)) #"yc_canonical M W N → yc_history W V N → yc_canonical M V N"
			(proof
				(a #"yc_canonical M W N → word_below N i ∧ yc_kind (value W i) = kind_read → yc_last M W i (yc_loc (value W i)) (yc_val (value W i))" yc_canonical_at)
				(b #"yc_history W V N → paLT i N → yc_history W V i" yc_history_before)
				(l #"yc_history W V i → (yc_last M W i (yc_loc (value W i)) (yc_val (value W i)) ↔ yc_last M V i (yc_loc (value W i)) (yc_val (value W i)))" yc_history_last)
				(v #"yc_history W V N → word_below N i → value W i = value V i" yc_history_at)
				(r #"value W i = value V i → (yc_kind (value W i) = kind_read ↔ yc_kind (value V i) = kind_read)" (by congr))
				(c #"value W i = value V i → (yc_last M V i (yc_loc (value W i)) (yc_val (value W i)) ↔ yc_last M V i (yc_loc (value V i)) (yc_val (value V i)))" (by congr))
				(h #"yc_canonical M W N ∧ yc_history W V N → word_below N i ∧ yc_kind (value V i) = kind_read → yc_last M V i (yc_loc (value V i)) (yc_val (value V i))" (by taut a b l v r c (word_below N i)))
				(exp (!! yc_canonical_of i h))))
		(theorem F yc_canonical_extend ((bound i set) (G wff) (M W V N H class)
				(p #"G → yc_canonical M W N") (v #"G → yc_history W V N")
				(s #"G → word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read → yc_last M V i (yc_loc (value V i)) (yc_val (value V i))"))
			#"G → yc_canonical M V H"
			(proof
				(c #"G → yc_canonical M V N" (sylc yc_history_canonical p v))
				(a #"yc_canonical M V N → word_below N i ∧ yc_kind (value V i) = kind_read → yc_last M V i (yc_loc (value V i)) (yc_val (value V i))" yc_canonical_at)
				(h #"G → word_below H i ∧ yc_kind (value V i) = kind_read → yc_last M V i (yc_loc (value V i)) (yc_val (value V i))" (by taut c a s (word_below N i) (word_below H i)))
				(!! yc_canonical_of i h)))
	))
