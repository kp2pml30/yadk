(define-library (model yair raw blockforce)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw blocklead) F) model/yair/raw/blocklead:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/blockforce"))
		(import-unit F model/yair/raw/blocklead:F)
		# At IO and space a load gives the last value at the cut
		(theorem F yc_special_loaded ((M W N U H L X class))
			#"yc_special M W N U H → yc_loaded U H L X → L = ym_io ∨ L = ym_space → yc_last M W N L X"
			(proof
				(i #"yc_special M W N U H → yc_last M W N ym_io H" yc_special_io)
				(s #"yc_special M W N U H → yc_last M W N ym_space (ym_domain U)" yc_special_space)
				(a #"L = ym_io → (yc_loaded U H L X ↔ yc_loaded U H ym_io X)" (by congr))
				(b #"L = ym_space → (yc_loaded U H L X ↔ yc_loaded U H ym_space X)" (by congr))
				(v #"yc_loaded U H ym_io X → X = H" yc_loaded_io)
				(w #"yc_loaded U H ym_space X → X = ym_domain U" yc_loaded_space)
				(c #"L = ym_io ∧ X = H → (yc_last M W N L X ↔ yc_last M W N ym_io H)" (by congr))
				(d #"L = ym_space ∧ X = ym_domain U → (yc_last M W N L X ↔ yc_last M W N ym_space (ym_domain U))" (by congr))
				(by taut i s a b v w c d)))
		(theorem F yc_sync_last_r ((M W N U H A B class))
			#"yc_special M W N U H → yc_sync M W N A B → yc_loaded U H (yc_loc A) (yc_val A) → yc_last M W N (yc_loc B) (yc_val B)"
			(proof
				(l #"yc_sync M W N A B → yc_loc A = yc_loc B" (anrd yc_sync_reads))
				(v #"yc_sync M W N A B → yc_last M W N (yc_loc B) (yc_val B) ∨ ((yc_loc A = ym_io ∨ yc_loc A = ym_space) ∧ yc_val A = yc_val B)" yc_sync_values)
				(s #"yc_special M W N U H → yc_loaded U H (yc_loc A) (yc_val A) → yc_loc A = ym_io ∨ yc_loc A = ym_space → yc_last M W N (yc_loc A) (yc_val A)" yc_special_loaded)
				(c #"yc_loc A = yc_loc B ∧ yc_val A = yc_val B → (yc_last M W N (yc_loc A) (yc_val A) ↔ yc_last M W N (yc_loc B) (yc_val B))" (by congr))
				(by taut l v s c)))
		# The two paths agree on each leading read they execute
		(theorem F yc_sync_last_l ((M W N U H A B class))
			#"yc_special M W N U H → yc_sync M W N A B → yc_valid A → yc_valid B → yc_loaded U H (yc_loc A) (yc_val A) → yc_loaded U H (yc_loc B) (yc_val B) → yc_last M W N (yc_loc A) (yc_val A)"
			(proof
				(r #"yc_sync M W N A B → yc_kind A = kind_read ∧ yc_kind B = kind_read ∧ yc_loc A = yc_loc B" yc_sync_reads)
				(a #"yc_valid A → yc_kind A = kind_read → yc_typed (yc_loc A) (yc_val A)" (syl5 orl (syl6 anr yc_valid_access)))
				(b #"yc_valid B → yc_kind B = kind_read → yc_typed (yc_loc B) (yc_val B)" (syl5 orl (syl6 anr yc_valid_access)))
				(t #"yc_loc A = yc_loc B → (yc_loaded U H (yc_loc A) (yc_val A) ∧ yc_typed (yc_loc A) (yc_val A) ↔ yc_loaded U H (yc_loc B) (yc_val A) ∧ yc_typed (yc_loc B) (yc_val A))" (by congr))
				(e #"yc_loaded U H (yc_loc B) (yc_val A) → yc_loaded U H (yc_loc B) (yc_val B) → yc_typed (yc_loc B) (yc_val A) → yc_typed (yc_loc B) (yc_val B) → yc_val A = yc_val B" yc_loaded_unique)
				(v #"yc_special M W N U H → yc_sync M W N A B → yc_loaded U H (yc_loc A) (yc_val A) → yc_last M W N (yc_loc B) (yc_val B)" yc_sync_last_r)
				(c #"yc_loc A = yc_loc B ∧ yc_val A = yc_val B → (yc_last M W N (yc_loc A) (yc_val A) ↔ yc_last M W N (yc_loc B) (yc_val B))" (by congr))
				(by taut r a b t e v c)))
	))
