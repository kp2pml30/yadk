(define-library (model yair raw pack)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/pack"))
		(import-unit F model/yair/raw/targets:F)
		# The sequential thread reaches v with a memory and trace that agree at action I
		(def F local yq_match ((P L B M G F class) (v set) (I class) (dummy m h set)) wff
			#"∃ m ∃ h (yq_at P L B M v m h ∧ yq_inv G F I m h)")
		(theorem F yq_match_is ((P L B M G F I class) (v set) (bound m h set))
			#"yq_match P L B M G F v I ↔ ∃ m ∃ h (yq_at P L B M v m h ∧ yq_inv G F I m h)" 'Lbiid)
		(theorem F yq_match_of ((P L B M G F I class) (v m h set))
			#"yq_at P L B M v m h ∧ yq_inv G F I m h → yq_match P L B M G F v I"
			(proof
				(a #"yq_at P L B M v m h ∧ yq_inv G F I m h → yq_at P L B M v m h ∧ yq_inv G F I m h" Lid)
				(by exi a m h)))
		(theorem F yq_at_start ((P L B M class) (k v m h set))
			#"pr B (pr mz k) ∈ P → v = ym_start k → m = M ∧ h = mz → yq_at P L B M v m h"
			(proof
				(r #"reaches (yq_step P L) x x" reaches_refl)
				(c #"v = ym_start k ∧ m = M ∧ h = mz → pair (ym_start k) (pair M mz) = pair v (pair m h)" (by congr))
				(t #"x = pair (ym_start k) (pair M mz) → pair (ym_start k) (pair M mz) = pair v (pair m h) → x = pair v (pair m h)" Teqtr)
				(a #"x = pair (ym_start k) (pair M mz) ∧ pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ (m = M ∧ h = mz) → (pr B (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair M mz)) ∧ (x = pair v (pair m h) ∧ reaches (yq_step P L) x x)" (by taut r c t))
				(b #"x = pair (ym_start k) (pair M mz) ∧ pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ (m = M ∧ h = mz) → yq_at P L B M v m h" (by exi a k x x))
				(ax_mp ym_pair_set (!! eex x (exp (exp (exp b)))))))
		(theorem F yq_match_start ((P L B M G F class) (k v set) (hm #"is_set M"))
			#"pr B (pr mz k) ∈ P → v = ym_start k → yq_inv G F mz M mz → yq_match P L B M G F v mz"
			(proof
				(a #"pr B (pr mz k) ∈ P → v = ym_start k → m = M ∧ h = mz → yq_at P L B M v m h" yq_at_start)
				(c #"m = M ∧ h = mz → (yq_inv G F mz m h ↔ yq_inv G F mz M mz)" (by congr))
				(p #"yq_at P L B M v m h ∧ yq_inv G F mz m h → yq_match P L B M G F v mz" yq_match_of)
				(b #"m = M ∧ h = mz → pr B (pr mz k) ∈ P → v = ym_start k → yq_inv G F mz M mz → yq_match P L B M G F v mz" (by taut a c p))
				(ax_mp (iani hm ym_no_set) (!! yq_end_sets m h b))))
		# Pack the two states of a step separately from the two ends of its action path
		(theorem F yq_pack_states ((P L class) (v t i u s j m h n r q z g d c e k f l o a b set))
			#"q = pair i (pair m h) ∧ z = pair j (pair n r) ∧ reaches (yq_acts s) q z → v = ym_state g d c e t i k → u = ym_state f l o a s j b → related (ym_step P L m) v u → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))"
			(proof
				(p #"x = pair v (pair m h) → y = pair u (pair n r) → ((v = ym_state g d c e t i k ∧ u = ym_state f l o a s j b ∧ z = pair j (pair n r)) ∧ related (ym_step P L m) v u) ∧ (q = pair i (pair m h) ∧ reaches (yq_acts s) q z) → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))" (!! q_step_of v1 g1 d1 c1 e1 k1 x1 y1 s1 m1 h1 u1 n1 j1 w1 i1 q1 z1))
				(w #"((v = ym_state g d c e t i k ∧ u = ym_state f l o a s j b ∧ z = pair j (pair n r)) ∧ related (ym_step P L m) v u) ∧ (q = pair i (pair m h) ∧ reaches (yq_acts s) q z) → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))" (ax_mp ym_pair_set (!! eex y (ax_mp ym_pair_set (!! eex x p)))))
				(by taut w)))
		(theorem F yq_pack_actions ((P L class) (v t i u s j m h n r set) (bound q z set))
			#"∃ q ∃ z (q = pair i (pair m h) ∧ z = pair j (pair n r) ∧ reaches (yq_acts s) q z) → yq_target v t i → yq_target u s j → related (ym_step P L m) v u → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))"
			(proof
				(p #"q = pair i (pair m h) ∧ z = pair j (pair n r) ∧ reaches (yq_acts s) q z → v = ym_state g d c e t i k → u = ym_state f l o a s j b → related (ym_step P L m) v u → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))" yq_pack_states)
				(w #"q = pair i (pair m h) ∧ z = pair j (pair n r) ∧ reaches (yq_acts s) q z → v = ym_state g d c e t i k → yq_target u s j → related (ym_step P L m) v u → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))" (exp (!! yq_target_elim f l o a b (imp p))))
				(!! eex q (!! eex z (!! yq_target_elim g d c e k w)))))
		(theorem F yq_match_next ((P L B M G F class) (v t i u s j m h set))
			#"yq_target v t i → yq_target u s j → yq_at P L B M v m h → related (ym_step P L m) v u → yq_done G F s i m h j → yq_match P L B M G F u j"
			(proof
				(r0 #"yq_path G F s i m h j n r → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair j (pair n r) ∧ reaches (yq_acts s) q z)" (!! yq_path_reaches q z))
				(s0 #"yq_path G F s i m h j n r → yq_target v t i → yq_target u s j → related (ym_step P L m) v u → related (yq_step P L) (pair v (pair m h)) (pair u (pair n r))" (Lsyl (!! yq_pack_actions q z) r0))
				(a #"yq_at P L B M v m h ∧ related (yq_step P L) (pair v (pair m h)) (pair u (pair n r)) → yq_at P L B M u n r" (!! q_at_step x y w k k1 x1 y1))
				(p #"yq_path G F s i m h j n r → yq_inv G F j n r" yq_path_inv)
				(d #"yq_at P L B M u n r ∧ yq_inv G F j n r → yq_match P L B M G F u j" yq_match_of)
				(b #"yq_target v t i ∧ yq_target u s j ∧ yq_at P L B M v m h ∧ related (ym_step P L m) v u → yq_path G F s i m h j n r → yq_match P L B M G F u j" (by taut s0 a p d))
				(exp (exp (exp (!! yq_done_elim n r b))))))
	))
