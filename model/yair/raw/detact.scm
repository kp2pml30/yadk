(define-library (model yair raw detact)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw locations) F) model/yair/raw/locations:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/detact"))
		(import-unit F model/yair/raw/locations:F)
		# Only writes change the memory or the trace
		(theorem F yd_effect_cases ((T L M H N J class) (x set) (bound a k set) (Q wff)
				(same #"¬ T = kind_write ∧ (N = M ∧ J = H) → Q")
				(octet #"T = kind_write ∧ L = ym_octet a ∧ (N = seq_write M a (bytes_one x) u1 ∧ J = H) → Q")
				(word #"T = kind_write ∧ L = ym_word a k ∧ (N = seq_write M a (mem_raw_le k x) k ∧ J = H) → Q")
				(space #"T = kind_write ∧ L = ym_space ∧ (N = yq_remap M x ∧ J = H) → Q")
				(io #"T = kind_write ∧ L = ym_io ∧ (N = M ∧ J = x) → Q"))
			#"yq_effect T L M H N J x → Q"
			(proof
				(d #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(r #"T = kind_read → T = kind_write → kind_read = kind_write" Teqtr3)
				(f #"T = kind_write → T = kind_fence → kind_write = kind_fence" Teqtr3)
				(o #"(L = ym_octet a ∧ (value_defined M a ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)) → Q" (by taut d r same octet))
				(w #"(L = ym_word a k ∧ (ym_mapped M a k ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)) → Q" (by taut d r same word))
				(o1 #"∃ a ((L = ym_octet a ∧ (value_defined M a ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1))) → Q" (!! eex a o))
				(w1 #"∃ a ∃ k ((L = ym_word a k ∧ (ym_mapped M a k ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k))) → Q" (!! eex a (!! eex k w)))
				(o2 #"yq_on_octet T L M H N J x → Q" o1)
				(w2 #"yq_on_word T L M H N J x → Q" w1)
				(by taut (yq_effect T L M H N J x) d r f o2 w2 same space io)))
		(theorem F yd_unchanged ((T L M H N J class) (x set))
			#"yq_effect T L M H N J x → ¬ T = kind_write → N = M ∧ J = H"
			(proof (!! yd_effect_cases a k (by taut) (by taut) (by taut) (by taut) (by taut))))
		(theorem F yd_other_loc ((T L A B class) (P Q wff) (d #"¬ A = B"))
			#"T = kind_write ∧ L = A ∧ P → T = kind_write → L = B → Q"
			(proof (e #"L = A → L = B → A = B" Teqtr3) (by taut d e)))
		(theorem F yd_other_rev ((T L A B class) (P Q wff) (d #"¬ B = A"))
			#"T = kind_write ∧ L = A ∧ P → T = kind_write → L = B → Q"
			(proof (e #"L = B → L = A → B = A" Teqtr3) (by taut d e)))
		(theorem F yd_octet_write ((T L M H N J class) (x a b set))
			#"T = kind_write ∧ L = ym_octet b ∧ (N = seq_write M b (bytes_one x) u1 ∧ J = H) → T = kind_write → L = ym_octet a → N = seq_write M a (bytes_one x) u1 ∧ J = H"
			(proof
				(e #"L = ym_octet b → L = ym_octet a → ym_octet b = ym_octet a" Teqtr3)
				(i #"ym_octet b = ym_octet a → b = a" yq_octet_inj)
				(c #"b = a → (N = seq_write M b (bytes_one x) u1 ↔ N = seq_write M a (bytes_one x) u1)" (by congr))
				(by taut e i c)))
		(theorem F yd_word_write ((T L M H N J class) (x a k b n set))
			#"T = kind_write ∧ L = ym_word b n ∧ (N = seq_write M b (mem_raw_le n x) n ∧ J = H) → T = kind_write → L = ym_word a k → N = seq_write M a (mem_raw_le k x) k ∧ J = H"
			(proof
				(e #"L = ym_word b n → L = ym_word a k → ym_word b n = ym_word a k" Teqtr3)
				(i #"ym_word b n = ym_word a k → b = a ∧ n = k" yq_word_inj)
				(c #"b = a ∧ n = k → (N = seq_write M b (mem_raw_le n x) n ↔ N = seq_write M a (mem_raw_le k x) k)" (by congr))
				(by taut e i c)))
		(theorem F yd_effect_octet ((T L M H N J class) (x a set))
			#"yq_effect T L M H N J x → T = kind_write → L = ym_octet a → N = seq_write M a (bytes_one x) u1 ∧ J = H"
			(proof (!! yd_effect_cases b n (by taut) yd_octet_write (yd_other_rev yq_octet_no_word) (yd_other_rev yq_octet_no_space) (yd_other_rev yq_octet_no_io))))
		(theorem F yd_effect_word ((T L M H N J class) (x a k set))
			#"yq_effect T L M H N J x → T = kind_write → L = ym_word a k → N = seq_write M a (mem_raw_le k x) k ∧ J = H"
			(proof (!! yd_effect_cases b n (by taut) (yd_other_loc yq_octet_no_word) yd_word_write (yd_other_rev yq_word_no_space) (yd_other_rev yq_word_no_io))))
		(theorem F yd_effect_space ((T L M H N J class) (x set))
			#"yq_effect T L M H N J x → T = kind_write → L = ym_space → N = yq_remap M x ∧ J = H"
			(proof (!! yd_effect_cases b n (by taut) (yd_other_loc yq_octet_no_space) (yd_other_loc yq_word_no_space) (by taut) (yd_other_rev yq_space_no_io))))
		(theorem F yd_effect_io ((T L M H N J class) (x set))
			#"yq_effect T L M H N J x → T = kind_write → L = ym_io → N = M ∧ J = x"
			(proof (!! yd_effect_cases b n (by taut) (yd_other_loc yq_octet_no_io) (yd_other_loc yq_word_no_io) (yd_other_loc yq_space_no_io) (by taut))))
		(theorem F yd_agree ((N J V R B C class) (P Q S wff) (h #"S → P → Q → V = B ∧ R = C"))
			#"P ∧ Q ∧ (N = B ∧ J = C) → S → N = V ∧ J = R"
			(proof
				(n #"N = B → V = B → N = V" Teqtr4)
				(j #"J = C → R = C → J = R" Teqtr4)
				(by taut h n j)))
		(theorem F yd_effect_unique ((T L M H N J V R class) (x set))
			#"yq_effect T L M H N J x → yq_effect T L M H V R x → N = V ∧ J = R"
			(proof
				(u #"yq_effect T L M H V R x → ¬ T = kind_write → V = M ∧ R = H" yd_unchanged)
				(n #"N = M → V = M → N = V" Teqtr4)
				(j #"J = H → R = H → J = R" Teqtr4)
				(p #"¬ T = kind_write ∧ (N = M ∧ J = H) → yq_effect T L M H V R x → N = V ∧ J = R" (by taut u n j))
				(!! yd_effect_cases a k p (yd_agree yd_effect_octet) (yd_agree yd_effect_word) (yd_agree yd_effect_space) (yd_agree yd_effect_io))))
		# The same action has the same kind, location and value
		(theorem F yd_act_fields ((A class) (t l o x e d u p i y f c set))
			#"A = pair (pair t (pair l (pair o (pair x e)))) d → A = pair (pair u (pair p (pair i (pair y f)))) c → t = u ∧ l = p ∧ x = y"
			(proof
				(b #"A = pair (pair t (pair l (pair o (pair x e)))) d → A = pair (pair u (pair p (pair i (pair y f)))) c → pair (pair t (pair l (pair o (pair x e)))) d = pair (pair u (pair p (pair i (pair y f)))) c" Teqtr3)
				(k #"pair (pair t (pair l (pair o (pair x e)))) d = pair (pair u (pair p (pair i (pair y f)))) c → pair t (pair l (pair o (pair x e))) = pair u (pair p (pair i (pair y f))) ∧ d = c" (pair_inj ym_pair_set set_is_set ym_pair_set set_is_set))
				(m #"pair t (pair l (pair o (pair x e))) = pair u (pair p (pair i (pair y f))) → t = u ∧ pair l (pair o (pair x e)) = pair p (pair i (pair y f))" (ym_pair_sets ym_pair_set ym_pair_set))
				(n #"pair l (pair o (pair x e)) = pair p (pair i (pair y f)) → l = p ∧ pair o (pair x e) = pair i (pair y f)" (ym_pair_sets ym_pair_set ym_pair_set))
				(r #"pair o (pair x e) = pair i (pair y f) → o = i ∧ pair x e = pair y f" (ym_pair_sets ym_pair_set ym_pair_set))
				(s #"pair x e = pair y f → x = y" ym_pair_left)
				(by taut b k m n r s)))
		(theorem F yd_act_unique ((A M H N J V R class))
			#"yq_act A M H N J → yq_act A M H V R → N = V ∧ J = R"
			(proof
				(a #"yq_act A M H N J → ∃ t ∃ l ∃ o ∃ x ∃ e ∃ d (A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x)" Lid)
				(b #"yq_act A M H V R → ∃ u ∃ p ∃ i ∃ y ∃ f ∃ c (A = pair (pair u (pair p (pair i (pair y f)))) c ∧ yq_effect u p M H V R y)" Lid)
				(s #"A = pair (pair t (pair l (pair o (pair x e)))) d → A = pair (pair u (pair p (pair i (pair y f)))) c → t = u ∧ l = p ∧ x = y" yd_act_fields)
				(g #"t = u ∧ l = p ∧ x = y → (yq_effect t l M H V R x ↔ yq_effect u p M H V R y)" (by subst))
				(h #"yq_effect t l M H N J x → yq_effect t l M H V R x → N = V ∧ J = R" yd_effect_unique)
				(r #"A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → A = pair (pair u (pair p (pair i (pair y f)))) c ∧ yq_effect u p M H V R y → N = V ∧ J = R" (by taut s g h))
				(k #"∃ t ∃ l ∃ o ∃ x ∃ e ∃ d (A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x) → ∃ u ∃ p ∃ i ∃ y ∃ f ∃ c (A = pair (pair u (pair p (pair i (pair y f)))) c ∧ yq_effect u p M H V R y) → N = V ∧ J = R" (!! eex t (!! eex l (!! eex o (!! eex x (!! eex e (!! eex d (!! opsElim u (!! opsElim p (!! opsElim i (!! opsElim y (!! opsElim f (!! opsElim c r)))))))))))))
				(by taut a b k)))
	))
