(define-library (model yair raw latest)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw inspect) F) model/yair/raw/inspect:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/latest"))
		(import-unit F model/yair/raw/inspect:F)
		# The location is that of the whole access
		(def F local yc_write ((W I L class)) wff #"yc_kind (value W I) = kind_write ∧ yc_loc (value W I) = L")
		(def F local yc_read ((W I L class)) wff #"yc_kind (value W I) = kind_read ∧ yc_loc (value W I) = L")
		(theorem F yc_write_of ((W I L class)) #"yc_kind (value W I) = kind_write → yc_loc (value W I) = L → yc_write W I L" '(exp Lid))
		(theorem F yc_write_at ((W I L class)) #"yc_write W I L → yc_kind (value W I) = kind_write ∧ yc_loc (value W I) = L" 'Lid)
		(theorem F yc_read_of ((W I L class)) #"yc_kind (value W I) = kind_read → yc_loc (value W I) = L → yc_read W I L" '(exp Lid))
		(theorem F yc_read_at ((W I L class)) #"yc_read W I L → yc_kind (value W I) = kind_read ∧ yc_loc (value W I) = L" 'Lid)
		(theorem F yc_read_skip ((W I L M class)) #"yc_read W I L → ¬ yc_write W I M"
			(proof
				(d #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(e #"yc_kind (value W I) = kind_read → yc_kind (value W I) = kind_write → kind_read = kind_write" Teqtr3)
				(by taut d e (yc_read W I L) (yc_write W I M))))
		# Before I, no write or the last write at J
		(def F local yc_clear ((W I L class) (dummy j set)) wff #"∀ j (word_below I j → ¬ yc_write W j L)")
		(def F local yc_latest ((W I L J class) (dummy k set)) wff
			#"(pNat J ∧ paLT J I ∧ yc_write W J L) ∧ ∀ k (word_below I k ∧ paLT J k → ¬ yc_write W k L)")
		(theorem F yc_clear_of ((bound j set) (G wff) (W I L class) (h #"G → word_below I j → ¬ yc_write W j L"))
			#"G → yc_clear W I L" '(!! iald j h))
		(theorem F yc_clear_at ((W I L class) (j set)) #"yc_clear W I L → word_below I j → ¬ yc_write W j L"
			(proof
				(h #"yc_clear W I L → ∀ k (word_below I k → ¬ yc_write W k L)" Lid)
				(by inst h j)))
		(theorem F yc_latest_of ((bound k set) (G wff) (W I L J class) (w #"G → pNat J ∧ paLT J I ∧ yc_write W J L")
				(h #"G → word_below I k ∧ paLT J k → ¬ yc_write W k L"))
			#"G → yc_latest W I L J" '(iand w (!! iald k h)))
		(theorem F yc_latest_data ((W I L J class)) #"yc_latest W I L J → pNat J ∧ paLT J I ∧ yc_write W J L" (with-dummies (k) 'anl))
		(theorem F yc_latest_at ((W I L J class) (k set)) #"yc_latest W I L J → word_below I k ∧ paLT J k → ¬ yc_write W k L"
			(proof
				(h #"yc_latest W I L J → ∀ j (word_below I j ∧ paLT J j → ¬ yc_write W j L)" anr)
				(by inst h k)))
		(theorem F yc_clear_excludes ((W I L J class)) #"yc_clear W I L → pNat J ∧ paLT J I → ¬ yc_write W J L"
			(proof
				(a #"yc_clear W I L → word_below I j → ¬ yc_write W j L" yc_clear_at)
				(c #"j = J → (paLT j I ∧ yc_write W j L ↔ paLT J I ∧ yc_write W J L)" (by congr))
				(f #"yc_clear W I L → finiteNat j ∧ j = J → paLT J I → ¬ yc_write W J L" (by taut a c (word_below I j)))
				(h #"yc_clear W I L → pNat J → paLT J I → ¬ yc_write W J L" (!! opsElim j f))
				(by taut h)))
		(theorem F yc_latest_excludes ((W I L J K class)) #"yc_latest W I L J → pNat K ∧ paLT K I ∧ paLT J K → ¬ yc_write W K L"
			(proof
				(a #"yc_latest W I L J → word_below I k ∧ paLT J k → ¬ yc_write W k L" yc_latest_at)
				(c #"k = K → (paLT k I ∧ paLT J k ∧ yc_write W k L ↔ paLT K I ∧ paLT J K ∧ yc_write W K L)" (by congr))
				(f #"yc_latest W I L J → finiteNat k ∧ k = K → paLT K I ∧ paLT J K → ¬ yc_write W K L" (by taut a c (word_below I k)))
				(h #"yc_latest W I L J → pNat K → paLT K I ∧ paLT J K → ¬ yc_write W K L" (!! opsElim k f))
				(by taut h)))
		(theorem F yc_clear_not_latest ((W I L J class)) #"yc_clear W I L → ¬ yc_latest W I L J"
			(proof
				(a #"yc_clear W I L → pNat J ∧ paLT J I → ¬ yc_write W J L" yc_clear_excludes)
				(w #"yc_latest W I L J → pNat J ∧ paLT J I ∧ yc_write W J L" yc_latest_data)
				(by taut a w)))
		(theorem F yc_latest_unique ((W I L J K class)) #"yc_latest W I L J → yc_latest W I L K → J = K"
			(proof
				(j #"yc_latest W I L J → pNat J ∧ paLT J I ∧ yc_write W J L" yc_latest_data)
				(k #"yc_latest W I L K → pNat K ∧ paLT K I ∧ yc_write W K L" yc_latest_data)
				(a #"yc_latest W I L J → pNat K ∧ paLT K I ∧ paLT J K → ¬ yc_write W K L" yc_latest_excludes)
				(b #"yc_latest W I L K → pNat J ∧ paLT J I ∧ paLT K J → ¬ yc_write W J L" yc_latest_excludes)
				(t #"pNat J ∧ pNat K → ¬ paLT K J → J = K ∨ paLT J K" (by lia :cert ((0 1))))
				(by taut j k a b t)))
		(theorem F yc_clear_zero ((W L class)) #"yc_clear W mz L"
			(proof
				(n #"word_below mz j → pNat j" (word_belowNat Lid))
				(l #"pNat j → ¬ paLT j mz" ordZeroLeast)
				(h #"word_below mz j → ¬ yc_write W j L" (by taut n l (word_below mz j)))
				(!! ax_gen j h)))
		(theorem F yc_latest_write ((W I L class)) #"pNat I → yc_write W I L → yc_latest W (ms I) L I"
			(proof
				(n #"word_below (ms I) k → pNat k" (word_belowNat Lid))
				(l #"pNat I ∧ pNat k → paLT I k → ¬ paLT k (ms I)" (by lia :cert ((0 1))))
				(h #"pNat I ∧ yc_write W I L → word_below (ms I) k ∧ paLT I k → ¬ yc_write W k L" (by taut n l (word_below (ms I) k)))
				(exp (!! yc_latest_of k (iand (iand anl (anwl ordLtSuccSelf)) anr) h))))
		# No write of L from I up to but not including H
		(def F local yc_gap ((W I H L class) (dummy k set)) wff #"∀ k (word_below H k ∧ ¬ paLT k I → ¬ yc_write W k L)")
		(theorem F yc_gap_of ((bound k set) (G wff) (W I H L class) (h #"G → word_below H k ∧ ¬ paLT k I → ¬ yc_write W k L"))
			#"G → yc_gap W I H L" '(!! iald k h))
		(theorem F yc_gap_at ((W I H L class) (k set)) #"yc_gap W I H L → word_below H k ∧ ¬ paLT k I → ¬ yc_write W k L"
			(proof
				(h #"yc_gap W I H L → ∀ j (word_below H j ∧ ¬ paLT j I → ¬ yc_write W j L)" Lid)
				(by inst h k)))
		(theorem F yc_gap_skip ((W I L class)) #"pNat I → ¬ yc_write W I L → yc_gap W I (ms I) L"
			(proof
				(n #"word_below (ms I) k → pNat k" (word_belowNat Lid))
				(l #"pNat k ∧ pNat I → paLT k (ms I) → k = I ∨ paLT k I" (by lia :cert ((0 1))))
				(c #"k = I → (yc_write W k L ↔ yc_write W I L)" (by congr))
				(h #"pNat I ∧ ¬ yc_write W I L → word_below (ms I) k ∧ ¬ paLT k I → ¬ yc_write W k L" (by taut n l c (word_below (ms I) k)))
				(exp (!! yc_gap_of k h))))
		(theorem F yc_clear_extend ((W I H L class)) #"yc_gap W I H L → yc_clear W I L → yc_clear W H L"
			(proof
				(a #"yc_clear W I L → word_below I k → ¬ yc_write W k L" yc_clear_at)
				(b #"yc_gap W I H L → word_below H k ∧ ¬ paLT k I → ¬ yc_write W k L" yc_gap_at)
				(h #"yc_gap W I H L ∧ yc_clear W I L → word_below H k → ¬ yc_write W k L" (by taut a b (word_below I k) (word_below H k)))
				(exp (!! yc_clear_of k h))))
		(theorem F yc_lt_bound ((J I H class)) #"pNat I ∧ pNat H ∧ ¬ paLT H I → pNat J ∧ paLT J I → paLT J H"
			(proof
				(b #"(pNat J ∧ pNat I ∧ pNat H) ∧ (paLT J I ∧ ¬ paLT H I) → paLT J H" (by lia :cert ((0 1) (1 1))))
				(by taut b)))
		(theorem F yc_latest_extend ((W I H L J class)) #"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → yc_latest W I L J → yc_latest W H L J"
			(proof
				(a #"yc_latest W I L J → word_below I k ∧ paLT J k → ¬ yc_write W k L" yc_latest_at)
				(b #"yc_gap W I H L → word_below H k ∧ ¬ paLT k I → ¬ yc_write W k L" yc_gap_at)
				(h #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L ∧ yc_latest W I L J → word_below H k ∧ paLT J k → ¬ yc_write W k L" (by taut a b (word_below I k) (word_below H k)))
				(t #"pNat I ∧ pNat H ∧ ¬ paLT H I → pNat J ∧ paLT J I → paLT J H" yc_lt_bound)
				(d #"yc_latest W I L J → pNat J ∧ paLT J I ∧ yc_write W J L" yc_latest_data)
				(w #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L ∧ yc_latest W I L J → pNat J ∧ paLT J H ∧ yc_write W J L" (by taut t d))
				(exp (exp (!! yc_latest_of k w h)))))
		(theorem F yc_step_bound ((I class)) #"pNat I → pNat I ∧ pNat (ms I) ∧ ¬ paLT (ms I) I"
			(proof
				(n #"pNat I → pNat (ms I)" pSuccNat)
				(l #"pNat I → ¬ paLT (ms I) I" (by lia))
				(by taut n l)))
		# Induction on the length of the prefix
		(theorem F yc_find_step ((W L class) (i set) (bound j set))
			#"pNat i → (yc_clear W i L ∨ ∃ j yc_latest W i L j) → yc_clear W (ms i) L ∨ ∃ j yc_latest W (ms i) L j"
			(proof
				(w #"pNat i ∧ yc_write W i L → yc_latest W (ms i) L i" (imp yc_latest_write))
				(r #"pNat i ∧ yc_write W i L → ∃ j yc_latest W (ms i) L j" (by exi w i))
				(g #"pNat i → ¬ yc_write W i L → yc_gap W i (ms i) L" yc_gap_skip)
				(n #"pNat i → pNat i ∧ pNat (ms i) ∧ ¬ paLT (ms i) i" yc_step_bound)
				(c #"yc_gap W i (ms i) L → yc_clear W i L → yc_clear W (ms i) L" yc_clear_extend)
				(a #"pNat i ∧ yc_gap W i (ms i) L → yc_latest W i L j → yc_latest W (ms i) L j" (imp (Lsyl yc_latest_extend n)))
				(e #"pNat i ∧ yc_gap W i (ms i) L → ∃ j yc_latest W i L j → ∃ j yc_latest W (ms i) L j" (!! eximd j a))
				(by taut r g n c e)))
		(theorem F yc_find_congr ((W I H L class) (bound j set))
			#"I = H → ((yc_clear W I L ∨ ∃ j yc_latest W I L j) ↔ (yc_clear W H L ∨ ∃ j yc_latest W H L j))" (proof (by congr)))
		(theorem F yc_find ((W I L class) (bound j set)) #"pNat I → yc_clear W I L ∨ ∃ j yc_latest W I L j"
			(proof
				(z #"yc_clear W mz L ∨ ∃ j yc_latest W mz L j" (orl yc_clear_zero))
				(!! interpInd u v (!! yc_find_congr j) (!! yc_find_congr j) (!! yc_find_congr j) (!! yc_find_congr j) z (!! yc_find_step j))))
		# Use existence at the earlier cut for the reverse implications
		(theorem F yc_gap_clear ((W I H L class))
			#"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → (yc_clear W I L ↔ yc_clear W H L)"
			(proof
				(f #"pNat I → yc_clear W I L ∨ ∃ j yc_latest W I L j" (!! yc_find j))
				(a #"yc_gap W I H L → yc_clear W I L → yc_clear W H L" yc_clear_extend)
				(b #"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → yc_latest W I L j → yc_latest W H L j" yc_latest_extend)
				(d #"yc_clear W H L → ¬ yc_latest W H L j" yc_clear_not_latest)
				(g #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L → yc_latest W I L j → ¬ yc_clear W H L" (by taut b d))
				(r #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L → ∃ j yc_latest W I L j → ¬ yc_clear W H L" (!! opsElim j g))
				(by taut f a r)))
		(theorem F yc_gap_latest ((W I H L J class))
			#"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → (yc_latest W I L J ↔ yc_latest W H L J)"
			(proof
				(f #"pNat I → yc_clear W I L ∨ ∃ k yc_latest W I L k" (!! yc_find k))
				(a #"yc_gap W I H L → yc_clear W I L → yc_clear W H L" yc_clear_extend)
				(d #"yc_clear W H L → ¬ yc_latest W H L J" yc_clear_not_latest)
				(b #"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → yc_latest W I L k → yc_latest W H L k" yc_latest_extend)
				(u #"yc_latest W H L k → yc_latest W H L J → k = J" yc_latest_unique)
				(c #"k = J → (yc_latest W I L k ↔ yc_latest W I L J)" (by congr))
				(g #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L → yc_latest W I L k → yc_latest W H L J → yc_latest W I L J" (by taut b u c))
				(r #"(pNat I ∧ pNat H ∧ ¬ paLT H I) ∧ yc_gap W I H L → ∃ k yc_latest W I L k → yc_latest W H L J → yc_latest W I L J" (!! opsElim k g))
				(t #"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → yc_latest W I L J → yc_latest W H L J" yc_latest_extend)
				(by taut f a d r t)))
		(theorem F yc_clear_skip ((W I L class)) #"pNat I → ¬ yc_write W I L → (yc_clear W I L ↔ yc_clear W (ms I) L)"
			'(exp (Lmpd (imp yc_gap_skip) (Lsyl yc_gap_clear (anwl yc_step_bound)))))
		(theorem F yc_latest_skip ((W I L J class)) #"pNat I → ¬ yc_write W I L → (yc_latest W I L J ↔ yc_latest W (ms I) L J)"
			'(exp (Lmpd (imp yc_gap_skip) (Lsyl yc_gap_latest (anwl yc_step_bound)))))
	))
