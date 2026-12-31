(define-library (model yair raw effectsread)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw detact) F) model/yair/raw/detact:)
		(prefix (only (model yair raw lasttype) F) model/yair/raw/lasttype:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/effectsread"))
		(import-unit F model/yair/raw/detact:F)
		(import-unit F model/yair/raw/lasttype:F)
		# The dependencies need not be a triple for an action to have an effect
		(theorem F yc_effect_fields ((A class) (t l o x e d set))
			#"A = pair (pair t (pair l (pair o (pair x e)))) d → yc_kind A = t ∧ yc_loc A = l ∧ yc_val A = x"
			(proof
				(p #"yc_label (pair (pair t (pair l (pair o (pair x e)))) d) = pair t (pair l (pair o (pair x e)))" (yc_left_of ym_pair_set set_is_set))
				(t1 #"yc_left (pair t (pair l (pair o (pair x e)))) = t" (yc_left_of set_is_set ym_pair_set))
				(l1 #"yc_right (pair t (pair l (pair o (pair x e)))) = pair l (pair o (pair x e))" (yc_right_of set_is_set ym_pair_set))
				(l2 #"yc_left (yc_right (pair t (pair l (pair o (pair x e))))) = l" (yc_left_next l1 set_is_set ym_pair_set))
				(o1 #"yc_right (yc_right (pair t (pair l (pair o (pair x e))))) = pair o (pair x e)" (yc_right_next l1 set_is_set ym_pair_set))
				(x1 #"yc_left (yc_right (yc_right (yc_right (pair t (pair l (pair o (pair x e))))))) = x" (yc_left_next (yc_right_next o1 set_is_set ym_pair_set) set_is_set set_is_set))
				(q #"A = pair (pair t (pair l (pair o (pair x e)))) d → yc_label A = pair t (pair l (pair o (pair x e)))" (mEqTrd congr_yc_label (La1i p)))
				(iand (iand (mEqTrd (Lsyl congr_yc_left q) (La1i t1)) (mEqTrd (Lsyl congr_yc_left (Lsyl congr_yc_right q)) (La1i l2)))
					(mEqTrd (Lsyl congr_yc_left (Lsyl congr_yc_right (Lsyl congr_yc_right (Lsyl congr_yc_right q)))) (La1i x1)))))
		(theorem F yc_act_elim ((A M H N J class) (bound x set) (Q wff)
				(h #"yc_val A = x ∧ yq_effect (yc_kind A) (yc_loc A) M H N J x → Q"))
			#"yq_act A M H N J → Q"
			(proof
				(a #"yq_act A M H N J → ∃ t ∃ l ∃ o ∃ x ∃ e ∃ d (A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x)" Lid)
				(p #"A = pair (pair t (pair l (pair o (pair x e)))) d → yc_kind A = t ∧ yc_loc A = l ∧ yc_val A = x" yc_effect_fields)
				(c #"yc_kind A = t ∧ yc_loc A = l → (yq_effect (yc_kind A) (yc_loc A) M H N J x ↔ yq_effect t l M H N J x)" (by congr))
				(f #"A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → Q" (by taut h p c))
				(Lsyl (!! eex t (!! eex l (!! eex o (!! eex x (!! eex e (!! eex d f)))))) a)))
		(def F local yc_loaded ((M H L X class) (dummy a k set)) wff
			#"∃ a (L = ym_octet a ∧ (value_defined M a ∧ value M a = X)) ∨ ∃ a ∃ k (L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k X)) ∨ (L = ym_space ∧ X = ym_domain M) ∨ (L = ym_io ∧ X = H)")
		(theorem F yc_loaded_case ((M H L X class) (bound a k set) (Q wff)
				(o #"L = ym_octet a ∧ (value_defined M a ∧ value M a = X) → Q")
				(w #"L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k X) → Q")
				(s #"L = ym_space ∧ X = ym_domain M → Q") (i #"L = ym_io ∧ X = H → Q")) #"yc_loaded M H L X → Q"
			'(eori (eori (eori (!! eex a o) (!! eex a (!! eex k w))) s) i))
		(theorem F yc_effect_read ((T L M H N J class) (x set))
			#"yq_effect T L M H N J x → T = kind_read → yc_loaded M H L x"
			(proof
				(d #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(r #"T = kind_read → T = kind_write → kind_read = kind_write" Teqtr3)
				(f #"T = kind_read → T = kind_fence → kind_read = kind_fence" Teqtr3)
				(p #"bytes_at M a x ↔ pair a x ∈ M" yq_pair_at)
				(v #"value_defined M a → (pair a x ∈ M ↔ value M a = x)" value_at)
				(o #"T = kind_read → (L = ym_octet a ∧ (value_defined M a ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)) → L = ym_octet a ∧ (value_defined M a ∧ value M a = x)" (by taut d r p v))
				(w #"T = kind_read → (L = ym_word a k ∧ (ym_mapped M a k ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)) → L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x)" (by taut d r))
				(co #"T = kind_read → yq_on_octet T L M H N J x → ∃ a (L = ym_octet a ∧ (value_defined M a ∧ value M a = x))" (!! eximd a o))
				(cw #"T = kind_read → yq_on_word T L M H N J x → ∃ a ∃ k (L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x))" (!! eximd a (!! eximd k w)))
				(h #"yq_effect T L M H N J x → T = kind_read → ∃ a (L = ym_octet a ∧ (value_defined M a ∧ value M a = x)) ∨ ∃ a ∃ k (L = ym_word a k ∧ (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x)) ∨ (L = ym_space ∧ x = ym_domain M) ∨ (L = ym_io ∧ x = H)" (by taut (yq_effect T L M H N J x) d r f co cw))
				h))
		(theorem F yc_act_read ((A M H N J class)) #"yq_act A M H N J → yc_kind A = kind_read → N = M ∧ J = H"
			(proof
				(d #"¬ kind_read = kind_write" (ax_mp kinds_differ anll))
				(r #"yc_kind A = kind_read → yc_kind A = kind_write → kind_read = kind_write" Teqtr3)
				(u #"yq_effect (yc_kind A) (yc_loc A) M H N J x → ¬ yc_kind A = kind_write → N = M ∧ J = H" yd_unchanged)
				(!! yc_act_elim x (by taut d r u))))
		(theorem F yc_act_loaded ((A M H N J class)) #"yq_act A M H N J → yc_kind A = kind_read → yc_loaded M H (yc_loc A) (yc_val A)"
			(proof
				(r #"yq_effect (yc_kind A) (yc_loc A) M H N J x → yc_kind A = kind_read → yc_loaded M H (yc_loc A) x" yc_effect_read)
				(c #"yc_val A = x → (yc_loaded M H (yc_loc A) (yc_val A) ↔ yc_loaded M H (yc_loc A) x)" (by congr))
				(!! yc_act_elim x (by taut c r))))
		(theorem F yc_act_at ((A M H N J L class)) #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = L → yc_loaded M H L (yc_val A)"
			(proof
				(r #"yq_act A M H N J → yc_kind A = kind_read → yc_loaded M H (yc_loc A) (yc_val A)" yc_act_loaded)
				(c #"yc_loc A = L → (yc_loaded M H (yc_loc A) (yc_val A) ↔ yc_loaded M H L (yc_val A))" (by congr))
				(by taut c r)))
		(theorem F yc_act_space ((A M H N J class)) #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_space → yc_val A = ym_domain M"
			(proof
				(r #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_space → yc_loaded M H ym_space (yc_val A)" yc_act_at)
				(h #"yc_loaded M H ym_space (yc_val A) → yc_val A = ym_domain M" (!! yc_loaded_case a k (yc_other yq_octet_no_space) (yc_other yq_word_no_space) anr (yc_apart yq_space_no_io)))
				(by taut r h)))
		(theorem F yc_act_io ((A M H N J class)) #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_io → yc_val A = H"
			(proof
				(r #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_io → yc_loaded M H ym_io (yc_val A)" yc_act_at)
				(h #"yc_loaded M H ym_io (yc_val A) → yc_val A = H" (!! yc_loaded_case a k (yc_other yq_octet_no_io) (yc_other yq_word_no_io) (yc_other yq_space_no_io) anr))
				(by taut r h)))
		(theorem F yc_act_octet ((A M H N J class) (a set))
			#"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_octet a → value_defined M a ∧ value M a = yc_val A"
			(proof
				(r #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_octet a → yc_loaded M H (ym_octet a) (yc_val A)" yc_act_at)
				(i #"ym_octet a = ym_octet p → a = p" yq_octet_inj)
				(c #"a = p → (value_defined M a ∧ value M a = yc_val A ↔ value_defined M p ∧ value M p = yc_val A)" (by congr))
				(h #"yc_loaded M H (ym_octet a) (yc_val A) → value_defined M a ∧ value M a = yc_val A" (!! yc_loaded_case p k (by taut i c) (yc_apart yq_octet_no_word) (yc_apart yq_octet_no_space) (yc_apart yq_octet_no_io)))
				(by taut r h)))
		(theorem F yc_act_word ((A M H N J class) (a k set))
			#"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_word a k → ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k (yc_val A)"
			(proof
				(r #"yq_act A M H N J → yc_kind A = kind_read → yc_loc A = ym_word a k → yc_loaded M H (ym_word a k) (yc_val A)" yc_act_at)
				(i #"ym_word a k = ym_word p n → a = p ∧ k = n" yq_word_inj)
				(c #"a = p ∧ k = n → (ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k (yc_val A) ↔ ym_mapped M p n ∧ bytes_slice M p n = mem_raw_le n (yc_val A))" (by congr))
				(h #"yc_loaded M H (ym_word a k) (yc_val A) → ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k (yc_val A)" (!! yc_loaded_case p n (yc_other yq_octet_no_word) (by taut i c) (yc_apart yq_word_no_space) (yc_apart yq_word_no_io)))
				(by taut r h)))
	))
