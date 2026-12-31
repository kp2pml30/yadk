(define-library (model yair raw simulate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw transfer) F) model/yair/raw/transfer:)
		(prefix (only (model yair raw pack) F) model/yair/raw/pack:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/simulate"))
		(import-unit F model/yair/raw/transfer:F)
		(import-unit F model/yair/raw/pack:F)
		(theorem F yq_target_nat ((P L R B class) (v t i set))
			#"ym_at P L R B v → yq_target v t i → pNat i"
			(proof
				(s #"ym_at P L R B v → v = ym_state g d c e t i k → seq_of t i seq_univ" yq_state_seq)
				(!! yq_target_elim g d c e k (syl6 seq_nat s))))
		(theorem F yq_target_keeps ((P L R class) (v t i u s j set))
			#"yq_target v t i → yq_target u s j → related (ym_step P L R) v u → yq_included t s"
			(proof
				(p #"v = ym_state g d c e t i k → u = ym_state f l o a s j b → related (ym_step P L R) v u → bytes_at t n z → bytes_at s n z" ym_step_keeps)
				(q #"v = ym_state g d c e t i k → u = ym_state f l o a s j b → related (ym_step P L R) v u → yq_included t s" (exp (exp (!! iald n (!! iald z (imp (imp p)))))))
				(r #"v = ym_state g d c e t i k → yq_target u s j → related (ym_step P L R) v u → yq_included t s" (!! yq_target_elim f l o a b q))
				(Lcom12 (!! yq_target_elim g d c e k (Lcom12 r)))))
		# Use the memory and trace at i to run the actions through j
		(theorem F yq_match_transfer ((P L R B M G W N F class) (v t i u s j set))
			#"yq_match P L B M G F v i → yq_target v t i → yq_target u s j → related (ym_step P L R) v u → yq_graph G M W N F → yq_included s W → pNat i → yq_match P L B M G F u j"
			(proof
				(a #"yq_match P L B M G F v i ↔ ∃ m ∃ h (yq_at P L B M v m h ∧ yq_inv G F i m h)" (!! yq_match_is m h))
				(b #"yq_graph G M W N F → yq_included s W → pNat i → yq_inv G F i m h → yq_ready G M W N F s i m h" yq_ready_of)
				(c #"yq_ready G M W N F s i m h → yq_target u s j → yq_from G M W N F i m h u s j" yq_from_intro)
				(d #"yq_target v t i → yq_from G M W N F i m h u s j → related (ym_step P L R) v u → related (ym_step P L m) v u ∧ yq_done G F s i m h j" yq_from_step)
				(e #"yq_target v t i → yq_target u s j → yq_at P L B M v m h → related (ym_step P L m) v u → yq_done G F s i m h j → yq_match P L B M G F u j" yq_match_next)
				(f #"yq_at P L B M v m h ∧ yq_inv G F i m h → yq_target v t i → yq_target u s j → related (ym_step P L R) v u → yq_graph G M W N F → yq_included s W → pNat i → yq_match P L B M G F u j" (by taut b c d e))
				(Lsyl (!! eex m (!! eex h f)) (bi1i a))))
		# A reached state has a sequential match if its actions occur in W
		(def F local yq_prefixes ((P L R B M G W F class) (dummy v t i set)) class
			#"{v | ym_at P L R B v ∧ ∀ t ∀ i (yq_target v t i → yq_included t W → yq_match P L B M G F v i)}")
		(theorem F yq_prefixes_at ((P L R B M G W F class) (v set) (bound t i set))
			#"v ∈ yq_prefixes P L R B M G W F ↔ ym_at P L R B v ∧ ∀ t ∀ i (yq_target v t i → yq_included t W → yq_match P L B M G F v i)"
			(proof
				(c #"x = v → (ym_at P L R B x ∧ ∀ t ∀ i (yq_target x t i → yq_included t W → yq_match P L B M G F x i) ↔ ym_at P L R B v ∧ ∀ t ∀ i (yq_target v t i → yq_included t W → yq_match P L B M G F v i))" (by subst))
				(!! in_abs x c)))
		(theorem F yq_prefixes_match ((P L R B M G W F class) (v t i set))
			#"v ∈ yq_prefixes P L R B M G W F → yq_target v t i → yq_included t W → yq_match P L B M G F v i"
			(proof
				(h #"v ∈ yq_prefixes P L R B M G W F → ∀ s ∀ j (yq_target v s j → yq_included s W → yq_match P L B M G F v j)" (anrd (bi1i (!! yq_prefixes_at s j))))
				(by inst h t i)))
		(theorem F yq_prefixes_start ((P L R B M G W F class) (v k set) (hm #"is_set M"))
			#"yq_inv G F mz M mz → pr B (pr mz k) ∈ P ∧ v = ym_start k → v ∈ yq_prefixes P L R B M G W F"
			(proof
				(a #"pr B (pr mz k) ∈ P ∧ v = ym_start k → ym_at P L R B v" ym_at_start)
				(b #"pr B (pr mz k) ∈ P → v = ym_start k → yq_inv G F mz M mz → yq_match P L B M G F v mz" (yq_match_start hm))
				(d #"yq_target v t i → v = ym_state empty_class empty_class empty_class mz empty_class mz k → empty_class = t ∧ mz = i" (yq_target_align set_is_set))
				(e #"yq_target v t i → v = ym_start k → mz = i" (syl6 anr d))
				(c #"mz = i → (yq_match P L B M G F v mz ↔ yq_match P L B M G F v i)" (by congr))
				(p #"yq_inv G F mz M mz ∧ (pr B (pr mz k) ∈ P ∧ v = ym_start k) → yq_target v t i → yq_included t W → yq_match P L B M G F v i" (by taut b e c))
				(exp (sylibr (!! yq_prefixes_at t i) (iand (anwr a) (!! iald t (!! iald i p)))))))
		# Inclusion in W passes backwards across the step, the match forwards
		(theorem F yq_prefixes_step ((P L R B M G W N F class) (v u set))
			#"yq_graph G M W N F → v ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) v u → u ∈ yq_prefixes P L R B M G W F"
			(proof
				(a #"v ∈ yq_prefixes P L R B M G W F → ym_at P L R B v" (anld (bi1i (!! yq_prefixes_at t i))))
				(b #"ym_at P L R B v ∧ related (ym_step P L R) v u → ym_at P L R B u" ym_at_step)
				(src #"related (ym_step P L R) v u → ∃ t ∃ i yq_target v t i" (!! yq_step_source t i))
				(n #"ym_at P L R B v → yq_target v t i → pNat i" yq_target_nat)
				(k #"yq_target v t i → yq_target u s j → related (ym_step P L R) v u → yq_included t s" yq_target_keeps)
				(l #"yq_included t s → yq_included s W → yq_included t W" yq_included_trans)
				(ih #"v ∈ yq_prefixes P L R B M G W F → yq_target v t i → yq_included t W → yq_match P L B M G F v i" yq_prefixes_match)
				(r #"yq_match P L B M G F v i → yq_target v t i → yq_target u s j → related (ym_step P L R) v u → yq_graph G M W N F → yq_included s W → pNat i → yq_match P L B M G F u j" yq_match_transfer)
				(p #"yq_target v t i → yq_graph G M W N F ∧ (v ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) v u) → yq_target u s j → yq_included s W → yq_match P L B M G F u j" (by taut a n k l ih r))
				(q #"related (ym_step P L R) v u → yq_graph G M W N F ∧ (v ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) v u) → yq_target u s j → yq_included s W → yq_match P L B M G F u j" (Lsyl (!! eex t (!! eex i p)) src))
				(h #"yq_graph G M W N F ∧ (v ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) v u) → yq_target u s j → yq_included s W → yq_match P L B M G F u j" (by taut q))
				(w #"yq_graph G M W N F ∧ (v ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) v u) → ym_at P L R B u" (by taut a b))
				(exp (sylibr (!! yq_prefixes_at s j) (iand w (!! iald s (!! iald j h)))))))
		(theorem F yq_simulate ((P L R B M G W N F class) (v t i set) (hm #"is_set M"))
			#"yq_graph G M W N F → yq_inv G F mz M mz → ym_at P L R B v → yq_target v t i → yq_included t W → yq_match P L B M G F v i"
			(proof
				(a #"yq_inv G F mz M mz → ∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ yq_prefixes P L R B M G W F)" (!! iald k (!! iald u (yq_prefixes_start hm))))
				(b #"yq_graph G M W N F → ∀ x ∀ y (x ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) x y → y ∈ yq_prefixes P L R B M G W F)" (!! iald x (!! iald y yq_prefixes_step)))
				(r #"∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ yq_prefixes P L R B M G W F) → ∀ x ∀ y (x ∈ yq_prefixes P L R B M G W F ∧ related (ym_step P L R) x y → y ∈ yq_prefixes P L R B M G W F) → ym_at P L R B v → v ∈ yq_prefixes P L R B M G W F" (!! ym_at_induction k u x y))
				(p #"v ∈ yq_prefixes P L R B M G W F → yq_target v t i → yq_included t W → yq_match P L B M G F v i" yq_prefixes_match)
				(by taut a b r p)))
	))
