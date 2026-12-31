(define-library (model yair raw leadpath)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw loadedone) F) model/yair/raw/loadedone:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/leadpath"))
		(import-unit F model/yair/raw/loadedone:F)
		# A path of actions with no constraint on the final memory or trace
		(def F local yc_path ((V N U H K class) (dummy q z v r set)) wff
			#"∃ q ∃ z ∃ v ∃ r (q = pair N (pair U H) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z)")
		(theorem F yc_path_intro ((V N U H K class) (q z v r set))
			#"q = pair N (pair U H) → z = pair K (pair v r) → reaches (yq_acts V) q z → yc_path V N U H K"
			(proof
				(h #"q = pair N (pair U H) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z → q = pair N (pair U H) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z" Lid)
				(p #"q = pair N (pair U H) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z → ∃ x ∃ y ∃ m ∃ j (x = pair N (pair U H) ∧ y = pair K (pair m j) ∧ reaches (yq_acts V) x y)" (by exi h q z v r))
				(exp (exp p))))
		(theorem F yc_path_elim ((V N U H K class) (bound q z v r set) (Q wff)
				(h #"q = pair N (pair U H) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z → Q"))
			#"yc_path V N U H K → Q" '(!! eex q (!! eex z (!! eex v (!! eex r h)))))
		(def F local yc_lead ((V N I class) (dummy j set)) wff
			#"∀ j (word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read)")
		(theorem F yc_lead_of ((V N I class) (bound j set) (Q wff)
				(h #"Q → word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read"))
			#"Q → yc_lead V N I" '(!! iald j h))
		(theorem F yc_lead_at ((V N I class) (j set))
			#"yc_lead V N I → word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read"
			(proof
				(h #"yc_lead V N I → ∀ k (word_below I k ∧ ¬ paLT k N → yc_kind (value V k) = kind_read)" Lid)
				(by inst h j)))
		# Up to cut I a prefix of reads preserves the initial memory and trace
		(def F local yc_hold ((N I U H J X class)) wff
			#"¬ paLT J N ∧ (¬ paLT I J → X = pair J (pair U H))")
		(theorem F yc_hold_at ((N I class) (u h j x m r set))
			#"yc_hold N I u h j x → x = pair j (pair m r) → ¬ paLT I j → m = u ∧ r = h"
			(proof
				(s #"x = pair j (pair m r) → x = pair j (pair u h) → j = j ∧ m = u ∧ r = h" yd_same_source)
				(by taut s (yc_hold N I u h j x))))
		(theorem F yc_hold_act ((V N K I class) (u h x y j a m r b d set))
			#"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_hold N I u h j x → x = pair j (pair m r) ∧ y = pair (ms j) (pair b d) → bytes_at V j a ∧ yq_act a m r b d → yc_hold N I u h (ms j) y"
			(proof
				(n #"seq_of V K seq_univ → bytes_at V j a → word_below K j" (syl6 anl seq_bound))
				(p #"word_below K j → pNat j" (word_belowNat Lid))
				(l #"pNat j ∧ pNat N → ¬ paLT j N → ¬ paLT (ms j) N" (by lia :cert ((0 1))))
				(t #"pNat j ∧ pNat I → (¬ paLT I (ms j) ↔ paLT j I)" yq_cut_after)
				(g #"pNat j ∧ pNat I → paLT j I → ¬ paLT I j" (by lia :cert ((0 1))))
				(e #"yc_hold N I u h j x → x = pair j (pair m r) → ¬ paLT I j → m = u ∧ r = h" yc_hold_at)
				(k #"yc_lead V N I → word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read" yc_lead_at)
				(v #"seq_of V K seq_univ → bytes_at V j a → value V j = a" yc_value_at)
				(c #"value V j = a → (yq_act (value V j) m r b d ↔ yq_act a m r b d)" (by congr))
				(f #"yq_act (value V j) m r b d → yc_kind (value V j) = kind_read → b = m ∧ d = r" yc_act_read)
				(s #"b = m → m = u → b = u" Teqtr)
				(w #"d = r → r = h → d = h" Teqtr)
				(q #"b = u ∧ d = h → (y = pair (ms j) (pair b d) ↔ y = pair (ms j) (pair u h))" (by congr))
				(by taut n p l t g e k v c f s w q (word_below K j) (word_below I j) (yc_hold N I u h j x) (yc_hold N I u h (ms j) y))))
		(def F local yc_held ((N I U H X class)) wff #"yc_hold N I U H (yd_index X) X")
		(theorem F yc_held_pair ((N I U H J X M R class))
			#"is_set J → X = pair J (pair M R) → (yc_held N I U H X ↔ yc_hold N I U H J X)"
			(proof
				(p #"is_set J → X = pair J (pair M R) → yd_index X = J" yd_index_of)
				(c #"yd_index X = J → (yc_hold N I U H (yd_index X) X ↔ yc_hold N I U H J X)" (by congr))
				(syl6 c p)))
		(theorem F yc_held_edge ((V N K I class) (u h x y set))
			#"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_held N I u h x ∧ related (yq_acts V) x y → yc_held N I u h y"
			(proof
				(n #"seq_of V K seq_univ → bytes_at V j a → word_below K j" (syl6 anl seq_bound))
				(s #"word_below K j → is_set (ms j)" (Lsyl (!! eximi i anr) (Lsyl pSuccNat (word_belowNat Lid))))
				(p #"x = pair j (pair m r) → (yc_held N I u h x ↔ yc_hold N I u h j x)" (ax_mp set_is_set yc_held_pair))
				(q #"is_set (ms j) → y = pair (ms j) (pair b d) → (yc_held N I u h y ↔ yc_hold N I u h (ms j) y)" yc_held_pair)
				(t #"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_hold N I u h j x → x = pair j (pair m r) ∧ y = pair (ms j) (pair b d) → bytes_at V j a ∧ yq_act a m r b d → yc_hold N I u h (ms j) y" yc_hold_act)
				(f #"(x = pair j (pair m r) ∧ y = pair (ms j) (pair b d)) ∧ (bytes_at V j a ∧ yq_act a m r b d) → seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_held N I u h x → yc_held N I u h y" (by taut n s p q t))
				(e #"related (yq_acts V) x y → seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_held N I u h x → yc_held N I u h y" (!! yd_edge_elim j a m r b d f))
				(by taut e)))
		(theorem F yc_held_reaches ((V N K I class) (q z u h set))
			#"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → q = pair N (pair u h) → reaches (yq_acts V) q z → yc_held N I u h z"
			(proof
				(n #"pNat N → is_set N" (!! eximi j anr))
				(l #"pNat N → ¬ paLT N N" ordIrrefl)
				(p #"is_set N → q = pair N (pair u h) → (yc_held N I u h q ↔ yc_hold N I u h N q)" yc_held_pair)
				(a #"pNat N → q = pair N (pair u h) → yc_held N I u h q" (by taut n l p (yc_hold N I u h N q)))
				(mq #"q ∈ {v | yc_held N I u h v} ↔ yc_held N I u h q" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | yc_held N I u h v} ↔ yc_held N I u h x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | yc_held N I u h v} ↔ yc_held N I u h y" (!! in_abs v (by subst)))
				(mz1 #"z ∈ {v | yc_held N I u h v} ↔ yc_held N I u h z" (!! in_abs v (by subst)))
				(s #"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → yc_held N I u h x ∧ related (yq_acts V) x y → yc_held N I u h y" yc_held_edge)
				(f #"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → x ∈ {v | yc_held N I u h v} ∧ related (yq_acts V) x y → y ∈ {v | yc_held N I u h v}" (by taut mx my s))
				(g #"seq_of V K seq_univ ∧ pNat N ∧ pNat I ∧ yc_lead V N I → ∀ x ∀ y (x ∈ {v | yc_held N I u h v} ∧ related (yq_acts V) x y → y ∈ {v | yc_held N I u h v})" (!! iald x (!! iald y f)))
				(i #"q ∈ {v | yc_held N I u h v} → ∀ x ∀ y (x ∈ {v | yc_held N I u h v} ∧ related (yq_acts V) x y → y ∈ {v | yc_held N I u h v}) → reaches (yq_acts V) q z → z ∈ {v | yc_held N I u h v}" (!! reaches_induction x y))
				(by taut a mq mz1 g i)))
		# At a cut strictly before the end the path uses the action there
		(theorem F yc_path_cross ((V N U H K B R class) (q z i set))
			#"seq_of V K seq_univ → pNat N → q = pair N (pair U H) → z = pair K (pair B R) → reaches (yq_acts V) q z → word_below K i → ¬ paLT i N → yd_used V q i"
			(proof
				(b #"pNat N → q = pair N (pair U H) → pNat (yd_index q) ∧ yd_index q = N" yd_start_index)
				(s #"seq_of V K seq_univ → is_set K" (Lsyl (!! eximi k anr) seq_nat))
				(e #"is_set K → z = pair K (pair B R) → yd_index z = K" yd_index_of)
				(c #"yd_index q = N → (paLT i (yd_index q) ↔ paLT i N)" ordLtCongR)
				(d #"yd_index z = K → (paLT i (yd_index z) ↔ paLT i K)" ordLtCongR)
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(p #"seq_of V K seq_univ ∧ pNat i → ¬ paLT i (yd_index q) → reaches (yq_acts V) q z → paLT i (yd_index z) → yd_used V q i" yd_pass_path)
				(by taut b s e c d n p (word_below K i))))
		(theorem F yc_lead_used ((V N K class) (q u h i set))
			#"yd_used V q i → seq_of V K seq_univ ∧ pNat N ∧ pNat i ∧ yc_lead V N i → q = pair N (pair u h) → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))"
			(proof
				(r #"seq_of V K seq_univ ∧ pNat N ∧ pNat i ∧ yc_lead V N i → q = pair N (pair u h) → reaches (yq_acts V) q x → yc_held N i u h x" yc_held_reaches)
				(p #"x = pair i (pair m j) → (yc_held N i u h x ↔ yc_hold N i u h i x)" (ax_mp set_is_set yc_held_pair))
				(l #"pNat i → ¬ paLT i i" ordIrrefl)
				(e #"yc_hold N i u h i x → x = pair i (pair m j) → ¬ paLT i i → m = u ∧ j = h" yc_hold_at)
				(v #"seq_of V K seq_univ → bytes_at V i a → value V i = a" yc_value_at)
				(c #"value V i = a → (yq_act (value V i) m j b d ↔ yq_act a m j b d)" (by congr))
				(t #"m = u ∧ j = h → (yq_act (value V i) m j b d ↔ yq_act (value V i) u h b d)" (by congr))
				(w #"yq_act (value V i) u h b d → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" yc_act_loaded)
				(f #"(x = pair i (pair m j) ∧ reaches (yq_acts V) q x) ∧ (bytes_at V i a ∧ yq_act a m j b d) → seq_of V K seq_univ ∧ pNat N ∧ pNat i ∧ yc_lead V N i → q = pair N (pair u h) → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" (by taut r p l e v c t w))
				(!! eex m (!! eex j (!! eex a (!! eex b (!! eex d (!! eex x f))))))))
		(theorem F yc_lead_loaded ((V N K class) (u h i set))
			#"seq_of V K seq_univ → pNat N → yc_path V N u h K → word_below K i → ¬ paLT i N → yc_lead V N i → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))"
			(proof
				(a #"seq_of V K seq_univ → pNat N → q = pair N (pair u h) → z = pair K (pair v r) → reaches (yq_acts V) q z → word_below K i → ¬ paLT i N → yd_used V q i" yc_path_cross)
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(b #"yd_used V q i → seq_of V K seq_univ ∧ pNat N ∧ pNat i ∧ yc_lead V N i → q = pair N (pair u h) → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" yc_lead_used)
				(f #"q = pair N (pair u h) ∧ z = pair K (pair v r) ∧ reaches (yq_acts V) q z → seq_of V K seq_univ ∧ pNat N → word_below K i → ¬ paLT i N → yc_lead V N i → yc_kind (value V i) = kind_read → yc_loaded u h (yc_loc (value V i)) (yc_val (value V i))" (by taut a n b))
				(exp (Lcom12 (!! yc_path_elim q z v r f)))))
	))
