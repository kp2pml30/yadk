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
		(def F local yc_force_from ((M W N V H Z P class) (u h set)) wff
			#"yc_shape W N ∧ yc_canonical M W N ∧ yc_special M W N u h ∧ yc_shift M W N V H Z P ∧ yc_shape V H ∧ yc_shape Z P ∧ yc_path V N u h H")
		(theorem F yc_force_at_r ((M W N V H Z P class) (u h i set))
			#"yc_force_from M W N V H Z P u h → word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read → yc_last M Z i (yc_loc (value Z i)) (yc_val (value Z i))"
			(proof
				(n #"yc_shape W N → pNat N" (Lsyl seq_nat yc_shape_seq))
				(k #"word_below P i → pNat i" (word_belowNat Lid))
				(z #"yc_shift M W N V H Z P → yc_history W Z N" yc_shift_history_r)
				(a #"yc_shift M W N V H Z P → word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)" yc_shift_read_r)
				(r #"yc_sync M W N (value V i) (value Z i) → yc_kind (value V i) = kind_read" (anld (anld yc_sync_reads)))
				(v #"yc_shape V H → pNat N → yc_path V N u h H → word_below H i → ¬ paLT i N → yc_lead V N i → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" (Lsyl yc_lead_loaded yc_shape_seq))
				(b #"yc_special M W N u h → yc_sync M W N (value V i) (value Z i) → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i)) → yc_last M W N (yc_loc (value Z i)) (yc_val (value Z i))" yc_sync_last_r)
				(c #"yc_history W Z N → pNat N → ¬ paLT i N → pNat i → yc_lead Z N i → (yc_last M W N (yc_loc (value Z i)) (yc_val (value Z i)) ↔ yc_last M Z i (yc_loc (value Z i)) (yc_val (value Z i)))" yc_lead_last)
				(by taut n k z a r v b c (yc_force_from M W N V H Z P u h))))
		(theorem F yc_force_at_l ((M W N V H Z P class) (u h i set))
			#"yc_force_from M W N V H Z P u h ∧ yc_path Z N u h P → word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read → yc_last M V i (yc_loc (value V i)) (yc_val (value V i))"
			(proof
				(n #"yc_shape W N → pNat N" (Lsyl seq_nat yc_shape_seq))
				(k #"word_below H i → pNat i" (word_belowNat Lid))
				(w #"yc_shift M W N V H Z P → yc_history W V N" yc_shift_history_l)
				(a #"yc_shift M W N V H Z P → word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)" yc_shift_read_l)
				(r #"yc_sync M W N (value V i) (value Z i) → yc_kind (value Z i) = kind_read" (anrd (anld yc_sync_reads)))
				(d #"yc_shape V H → word_below H i → yc_valid (value V i)" yc_shape_valid)
				(e #"yc_shape Z P → word_below P i → yc_valid (value Z i)" yc_shape_valid)
				(v #"yc_shape V H → pNat N → yc_path V N u h H → word_below H i → ¬ paLT i N → yc_lead V N i → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" (Lsyl yc_lead_loaded yc_shape_seq))
				(z #"yc_shape Z P → pNat N → yc_path Z N u h P → word_below P i → ¬ paLT i N → yc_lead Z N i → yc_kind (value Z i) = kind_read → yc_loaded u h (yc_loc (value Z i)) (yc_val (value Z i))" (Lsyl yc_lead_loaded yc_shape_seq))
				(b #"yc_special M W N u h → yc_sync M W N (value V i) (value Z i) → yc_valid (value V i) → yc_valid (value Z i) → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i)) → yc_loaded u h (yc_loc (value Z i)) (yc_val (value Z i)) → yc_last M W N (yc_loc (value V i)) (yc_val (value V i))" yc_sync_last_l)
				(c #"yc_history W V N → pNat N → ¬ paLT i N → pNat i → yc_lead V N i → (yc_last M W N (yc_loc (value V i)) (yc_val (value V i)) ↔ yc_last M V i (yc_loc (value V i)) (yc_val (value V i)))" yc_lead_last)
				(by taut n k w a r d e v z b c (yc_force_from M W N V H Z P u h))))
		# The alternate list is canonical even before it has a path
		(theorem F yc_force_r ((M W N V H Z P class) (u h set))
			#"yc_shape W N → yc_canonical M W N → yc_special M W N u h → yc_shift M W N V H Z P → yc_shape V H → yc_shape Z P → yc_path V N u h H → yc_canonical M Z P"
			(proof
				(p #"yc_force_from M W N V H Z P u h → yc_canonical M W N" an5lr)
				(s #"yc_force_from M W N V H Z P u h → yc_shift M W N V H Z P" an3lr)
				(e #"yc_force_from M W N V H Z P u h → yc_canonical M Z P" (!! yc_canonical_extend i p (Lsyl yc_shift_history_r s) yc_force_at_r))
				(by taut e (yc_force_from M W N V H Z P u h))))
		(theorem F yc_force_l ((M W N V H Z P class) (u h set))
			#"yc_shape W N → yc_canonical M W N → yc_special M W N u h → yc_shift M W N V H Z P → yc_shape V H → yc_shape Z P → yc_path V N u h H → yc_path Z N u h P → yc_canonical M V H"
			(proof
				(p #"yc_force_from M W N V H Z P u h → yc_canonical M W N" an5lr)
				(s #"yc_force_from M W N V H Z P u h → yc_shift M W N V H Z P" an3lr)
				(e #"yc_force_from M W N V H Z P u h ∧ yc_path Z N u h P → yc_canonical M V H" (!! yc_canonical_extend i (anwl p) (anwl (Lsyl yc_shift_history_l s)) yc_force_at_l))
				(by taut e (yc_force_from M W N V H Z P u h))))
	))
