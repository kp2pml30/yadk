(define-library (model yair raw actions)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw prefix) F) model/yair/raw/prefix:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/actions"))
		(import-unit F model/yair/raw/prefix:F)
		# The effect of a label ignores its order, exclusiveness and dependencies
		(def F local yq_on_octet ((T L M H N J class) (x set) (dummy a set)) wff
			#"∃ a ((L = ym_octet a ∧ (value_defined M a ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)))")
		(def F local yq_on_word ((T L M H N J class) (x set) (dummy a k set)) wff
			#"∃ a ∃ k ((L = ym_word a k ∧ (ym_mapped M a k ∧ J = H)) ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)))")
		(def F local yq_effect ((T L M H N J class) (x set)) wff
			#"((T = kind_fence ∧ (N = M ∧ J = H)) ∨ yq_on_octet T L M H N J x ∨ yq_on_word T L M H N J x) ∨ ((L = ym_space ∧ J = H) ∧ ((T = kind_read ∧ (x = ym_domain M ∧ N = M)) ∨ (T = kind_write ∧ N = yq_remap M x))) ∨ ((L = ym_io ∧ N = M) ∧ ((T = kind_read ∧ (x = H ∧ J = H)) ∨ (T = kind_write ∧ J = x)))")
		(theorem F yq_act_set ((A M H N J class) (t l o x e d set))
			#"A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → yq_act A M H N J"
			(proof
				(h #"A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x" Lid)
				(b #"A = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → ∃ t1 ∃ l1 ∃ o1 ∃ x1 ∃ e1 ∃ d1 (A = pair (pair t1 (pair l1 (pair o1 (pair x1 e1)))) d1 ∧ yq_effect t1 l1 M H N J x1)" (by exi h t l o x e d))
				b))
		(theorem F yq_act_of ((T L O E D M H N J class) (x set) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (he #"is_set E") (hd #"is_set D"))
			#"yq_effect T L M H N J x → yq_act (pair (pair T (pair L (pair O (pair x E)))) D) M H N J"
			(proof
				(a #"pair (pair T (pair L (pair O (pair x E)))) D = pair (pair t (pair l (pair o (pair x e)))) d ∧ yq_effect t l M H N J x → yq_act (pair (pair T (pair L (pair O (pair x E)))) D) M H N J" yq_act_set)
				(b #"t = T ∧ l = L ∧ o = O ∧ e = E ∧ d = D → pair (pair T (pair L (pair O (pair x E)))) D = pair (pair t (pair l (pair o (pair x e)))) d" (by congr))
				(c #"t = T ∧ l = L → (yq_effect t l M H N J x ↔ yq_effect T L M H N J x)" (by congr))
				(f #"t = T → l = L → o = O → e = E → d = D → yq_effect T L M H N J x → yq_act (pair (pair T (pair L (pair O (pair x E)))) D) M H N J" (by taut a b c))
				(ax_mp hd (!! eex d (ax_mp he (!! eex e (ax_mp ho (!! eex o (ax_mp hl (!! eex l (ax_mp ht (!! eex t f))))))))))))
		(theorem F yq_octet_of ((T M H N class) (a x set))
			#"value_defined M a ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)) → yq_effect T (ym_octet a) M H N H x"
			(proof
				(l #"ym_octet a = ym_octet a" mEqId)
				(h #"H = H" mEqId)
				(b #"value_defined M a ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)) → (ym_octet a = ym_octet a ∧ (value_defined M a ∧ H = H)) ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1))" (by taut l h))
				(c #"value_defined M a ∧ ((T = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (bytes_one x) u1)) → yq_on_octet T (ym_octet a) M H N H x" (by exi b a))
				(by taut c (yq_effect T (ym_octet a) M H N H x))))
		(theorem F yq_octet_read_set ((M H D Q C class) (a x set))
			#"value_defined M a ∧ pair a x ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet a) ord_na x) D Q C) M H M H"
			(proof
				(b #"bytes_at M a x ↔ pr a x ∈ M" xEdge)
				(p #"bytes_at M a x ↔ pair a x ∈ M" b)
				(t #"kind_read = kind_read" mEqId)
				(m #"M = M" mEqId)
				(r #"value_defined M a ∧ ((kind_read = kind_read ∧ (bytes_at M a x ∧ M = M)) ∨ (kind_read = kind_write ∧ M = seq_write M a (bytes_one x) u1)) → yq_effect kind_read (ym_octet a) M H M H x" yq_octet_of)
				(s #"yq_effect kind_read (ym_octet a) M H M H x → yq_act (ym_action (ym_label kind_read (ym_octet a) ord_na x) D Q C) M H M H" (yq_act_of ym_read_set ym_octet_set ym_no_set ym_no_set ym_pair_set))
				(by taut p t m r s)))
		(theorem F yq_octet_write_set ((M H D Q C class) (a x set))
			#"value_defined M a → yq_act (ym_action (ym_label kind_write (ym_octet a) ord_na x) D Q C) M H (seq_write M a (bytes_one x) u1) H"
			(proof
				(t #"kind_write = kind_write" mEqId)
				(m #"seq_write M a (bytes_one x) u1 = seq_write M a (bytes_one x) u1" mEqId)
				(r #"value_defined M a ∧ ((kind_write = kind_read ∧ (bytes_at M a x ∧ seq_write M a (bytes_one x) u1 = M)) ∨ (kind_write = kind_write ∧ seq_write M a (bytes_one x) u1 = seq_write M a (bytes_one x) u1)) → yq_effect kind_write (ym_octet a) M H (seq_write M a (bytes_one x) u1) H x" yq_octet_of)
				(s #"yq_effect kind_write (ym_octet a) M H (seq_write M a (bytes_one x) u1) H x → yq_act (ym_action (ym_label kind_write (ym_octet a) ord_na x) D Q C) M H (seq_write M a (bytes_one x) u1) H" (yq_act_of ym_write_set ym_octet_set ym_no_set ym_no_set ym_pair_set))
				(by taut t m r s)))
		(theorem F yq_octet_read ((M H A X D Q C class) (ha #"is_set A") (hx #"is_set X"))
			#"value_defined M A ∧ pair A X ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet A) ord_na X) D Q C) M H M H"
			(proof
				(r #"value_defined M a ∧ pair a x ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet a) ord_na x) D Q C) M H M H" yq_octet_read_set)
				(c #"a = A ∧ x = X → ((value_defined M a ∧ pair a x ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet a) ord_na x) D Q C) M H M H) ↔ (value_defined M A ∧ pair A X ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet A) ord_na X) D Q C) M H M H))" (by congr))
				(f #"a = A → x = X → value_defined M A ∧ pair A X ∈ M → yq_act (ym_action (ym_label kind_read (ym_octet A) ord_na X) D Q C) M H M H" (by taut r c))
				(ax_mp hx (!! eex x (ax_mp ha (!! eex a f))))))
		(theorem F yq_octet_write ((M H A X D Q C class) (ha #"is_set A") (hx #"is_set X"))
			#"value_defined M A → yq_act (ym_action (ym_label kind_write (ym_octet A) ord_na X) D Q C) M H (seq_write M A (bytes_one X) u1) H"
			(proof
				(r #"value_defined M a → yq_act (ym_action (ym_label kind_write (ym_octet a) ord_na x) D Q C) M H (seq_write M a (bytes_one x) u1) H" yq_octet_write_set)
				(c #"a = A ∧ x = X → ((value_defined M a → yq_act (ym_action (ym_label kind_write (ym_octet a) ord_na x) D Q C) M H (seq_write M a (bytes_one x) u1) H) ↔ (value_defined M A → yq_act (ym_action (ym_label kind_write (ym_octet A) ord_na X) D Q C) M H (seq_write M A (bytes_one X) u1) H))" (by congr))
				(f #"a = A → x = X → value_defined M A → yq_act (ym_action (ym_label kind_write (ym_octet A) ord_na X) D Q C) M H (seq_write M A (bytes_one X) u1) H" (by taut r c))
				(ax_mp hx (!! eex x (ax_mp ha (!! eex a f))))))
		# One action takes the prefix from I to R
		(theorem F yq_one_set ((S class) (i a m h n j set) (bound q z set))
			#"pair i a ∈ S ∧ yq_act a m h n j → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair n j) ∧ reaches (yq_acts S) q z)"
			(proof
				(b #"bytes_at S i a ↔ pr i a ∈ S" xEdge)
				(p #"bytes_at S i a ↔ pair i a ∈ S" b)
				(e #"((u = pair i (pair m h) ∧ v = pair (ms i) (pair n j)) ∧ (pair i a ∈ S ∧ yq_act a m h n j)) → ((u = pair i (pair m h) ∧ v = pair (ms i) (pair n j)) ∧ (bytes_at S i a ∧ yq_act a m h n j))" (by taut p))
				(f #"((u = pair i (pair m h) ∧ v = pair (ms i) (pair n j)) ∧ (pair i a ∈ S ∧ yq_act a m h n j)) → ∃ i1 ∃ a1 ∃ m1 ∃ h1 ∃ n1 ∃ j1 ((u = pair i1 (pair m1 h1) ∧ v = pair (ms i1) (pair n1 j1)) ∧ (bytes_at S i1 a1 ∧ yq_act a1 m1 h1 n1 j1))" (by exi e i a m h n j))
				(d #"related (yq_acts S) u v ↔ ∃ i1 ∃ a1 ∃ m1 ∃ h1 ∃ n1 ∃ j1 ((u = pair i1 (pair m1 h1) ∧ v = pair (ms i1) (pair n1 j1)) ∧ (bytes_at S i1 a1 ∧ yq_act a1 m1 h1 n1 j1))" (!! q_acts_is x y i1 a1 m1 h1 n1 j1))
				(r #"reaches (yq_acts S) u u" reaches_refl)
				(s #"reaches (yq_acts S) u u ∧ related (yq_acts S) u v → reaches (yq_acts S) u v" reaches_step)
				(g #"((u = pair i (pair m h) ∧ v = pair (ms i) (pair n j)) ∧ (pair i a ∈ S ∧ yq_act a m h n j)) → u = pair i (pair m h) ∧ v = pair (ms i) (pair n j) ∧ reaches (yq_acts S) u v" (by taut f d r s))
				(k #"((u = pair i (pair m h) ∧ v = pair (ms i) (pair n j)) ∧ (pair i a ∈ S ∧ yq_act a m h n j)) → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair n j) ∧ reaches (yq_acts S) q z)" (by exi g u v))
				(l #"u = pair i (pair m h) → v = pair (ms i) (pair n j) → pair i a ∈ S ∧ yq_act a m h n j → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair n j) ∧ reaches (yq_acts S) q z)" (by taut k))
				(ax_mp ym_pair_set (!! eex v (ax_mp ym_pair_set (!! eex u l))))))
		(theorem F yq_one ((S I A M H N J R class) (bound q z set)
				(hi #"is_set I") (ha #"is_set A") (hm #"is_set M") (hh #"is_set H") (hn #"is_set N") (hj #"is_set J") (hr #"ms I = R"))
			#"pair I A ∈ S ∧ yq_act A M H N J → ∃ q ∃ z (q = pair I (pair M H) ∧ z = pair R (pair N J) ∧ reaches (yq_acts S) q z)"
			(proof
				(a0 #"pair i a ∈ S ∧ yq_act a m h n j → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair n j) ∧ reaches (yq_acts S) q z)" (!! yq_one_set q z))
				(c #"i = I ∧ a = A ∧ m = M ∧ h = H ∧ n = N ∧ j = J → (pair i a ∈ S ∧ yq_act a m h n j ↔ pair I A ∈ S ∧ yq_act A M H N J)" (by congr))
				(t0 #"i = I → ms i = ms I" (by congr))
				(t #"i = I → ms i = R" (mEqTrd t0 (La1i hr)))
				(d #"i = I ∧ ms i = R ∧ m = M ∧ h = H ∧ n = N ∧ j = J → (∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair n j) ∧ reaches (yq_acts S) q z) ↔ ∃ q ∃ z (q = pair I (pair M H) ∧ z = pair R (pair N J) ∧ reaches (yq_acts S) q z))" (by congr))
				(f #"i = I → a = A → m = M → h = H → n = N → j = J → pair I A ∈ S ∧ yq_act A M H N J → ∃ q ∃ z (q = pair I (pair M H) ∧ z = pair R (pair N J) ∧ reaches (yq_acts S) q z)" (by taut a0 c t d))
				(ax_mp hj (!! eex j (ax_mp hn (!! eex n (ax_mp hh (!! eex h (ax_mp hm (!! eex m (ax_mp ha (!! eex a (ax_mp hi (!! eex i f))))))))))))))
		(theorem F yq_space_read_set ((M H A C class) (x set))
			#"x = ym_domain M → yq_act (ym_space_load x A C) M H M H"
			(proof
				(t #"kind_read = kind_read" mEqId)
				(l #"ym_space = ym_space" mEqId)
				(m #"M = M" mEqId)
				(h #"H = H" mEqId)
				(s #"yq_effect kind_read ym_space M H M H x → yq_act (ym_space_load x A C) M H M H" (yq_act_of ym_read_set ym_space_set ym_acq_set ym_yes_set ym_pair_set))
				(by taut t l m h s (yq_effect kind_read ym_space M H M H x))))
		(theorem F yq_space_read ((M H A C X class) (hx #"is_set X"))
			#"X = ym_domain M → yq_act (ym_space_load X A C) M H M H"
			(proof
				(r #"x = ym_domain M → yq_act (ym_space_load x A C) M H M H" yq_space_read_set)
				(c #"x = X → ((x = ym_domain M → yq_act (ym_space_load x A C) M H M H) ↔ (X = ym_domain M → yq_act (ym_space_load X A C) M H M H))" (by congr))
				(f #"x = X → X = ym_domain M → yq_act (ym_space_load X A C) M H M H" (by taut r c))
				(ax_mp hx (!! eex x f))))
		(theorem F yq_space_write_set ((M H A C N class) (x set))
			#"N = yq_remap M x → yq_act (ym_space_store x A C) M H N H"
			(proof
				(t #"kind_write = kind_write" mEqId)
				(l #"ym_space = ym_space" mEqId)
				(h #"H = H" mEqId)
				(s #"yq_effect kind_write ym_space M H N H x → yq_act (ym_space_store x A C) M H N H" (yq_act_of ym_write_set ym_space_set ym_rel_set ym_yes_set ym_pair_set))
				(by taut t l h s (yq_effect kind_write ym_space M H N H x))))
		(theorem F yq_space_write ((M H A C N X class) (hx #"is_set X"))
			#"N = yq_remap M X → yq_act (ym_space_store X A C) M H N H"
			(proof
				(r #"N = yq_remap M x → yq_act (ym_space_store x A C) M H N H" yq_space_write_set)
				(c #"x = X → ((N = yq_remap M x → yq_act (ym_space_store x A C) M H N H) ↔ (N = yq_remap M X → yq_act (ym_space_store X A C) M H N H))" (by congr))
				(f #"x = X → N = yq_remap M X → yq_act (ym_space_store X A C) M H N H" (by taut r c))
				(ax_mp hx (!! eex x f))))
		(theorem F yq_chain ((R A B C class) (bound a b d c q z set))
			#"∃ a ∃ b (a = A ∧ b = B ∧ reaches R a b) → ∃ d ∃ c (d = B ∧ c = C ∧ reaches R d c) → ∃ q ∃ z (q = A ∧ z = C ∧ reaches R q z)"
			(proof
				(e #"b = B → d = B → b = d" (exp (mEqTrd anl (opsSym anr))))
				(c0 #"b = d → (reaches R b c ↔ reaches R d c)" (by subst))
				(t #"reaches R a b ∧ reaches R b c → reaches R a c" q_trans)
				(f #"(a = A ∧ b = B ∧ reaches R a b) ∧ (d = B ∧ c = C ∧ reaches R d c) → a = A ∧ c = C ∧ reaches R a c" (by taut e c0 t))
				(g #"(a = A ∧ b = B ∧ reaches R a b) ∧ (d = B ∧ c = C ∧ reaches R d c) → ∃ q ∃ z (q = A ∧ z = C ∧ reaches R q z)" (by exi f a c))
				(k #"a = A ∧ b = B ∧ reaches R a b → ∃ d ∃ c (d = B ∧ c = C ∧ reaches R d c) → ∃ q ∃ z (q = A ∧ z = C ∧ reaches R q z)" (!! opsElim d (!! opsElim c (exp g))))
				(!! eex a (!! eex b k))))))
