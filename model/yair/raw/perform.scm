(define-library (model yair raw perform)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw parts) F) model/yair/raw/parts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/perform"))
		(import-unit F model/yair/raw/parts:F)
		# The action at the cut has an event in the final graph
		(theorem F yq_perform_at ((bound z a set) (H B wff) (G M W N F S T L O X E D A C class) (i m h set)
				(ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E")
				(b #"H → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → bytes_at F i a → ex_kind G a = T → ex_loc G a = L → ex_val G a = X → B"))
			#"H → yq_ready G M W N F S i m h → pair i (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → B"
			(proof
				(g #"yq_ready G M W N F S i m h → yq_graph G M W N F" yq_ready_graph)
				(w #"yq_ready G M W N F S i m h → bytes_at S i z → bytes_at W i z" yq_ready_at)
				(e #"yq_graph G M W N F → bytes_at W i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → ∃ a (bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E)" (!! yq_label_event a ht hl ho hx he))
				(r #"H ∧ yq_ready G M W N F S i m h ∧ bytes_at S i z ∧ z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E → B" (by taut b))
				(k #"H ∧ yq_ready G M W N F S i m h ∧ bytes_at S i z ∧ z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → ∃ a (bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E) → B" (!! opsElim a r))
				(p #"bytes_at S i z ↔ pair i z ∈ S" yq_pair_at)
				(c #"z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → (pair i z ∈ S ↔ pair i (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S)" (by congr))
				(f #"z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → H → yq_ready G M W N F S i m h → pair i (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → B" (by taut g w e k p c))
				(ax_mp ym_action_set (!! eex z f))))
		(theorem F yq_perform ((bound i z a set) (H B wff) (G M W N F S I T L O X E D A C class) (m h set)
				(ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E")
				(b #"H → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D A C → bytes_at F i a → ex_kind G a = T → ex_loc G a = L → ex_val G a = X → B"))
			#"H → yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → B"
			(proof
				(r #"H ∧ i = I → yq_ready G M W N F S i m h → pair i (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → B" (!! yq_perform_at z a ht hl ho hx he (imp b)))
				(c #"i = I → (pair i (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S ↔ pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S)" (by congr))
				(d #"i = I → (yq_ready G M W N F S i m h ↔ yq_ready G M W N F S I m h)" (by congr))
				(n #"yq_ready G M W N F S I m h → pNat I" yq_ready_nat)
				(f #"H ∧ yq_ready G M W N F S I m h → finiteNat i ∧ i = I → pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → B" (by taut r c d))
				(exp (!! opsUseNat i (anwr n) (imp f)))))
		(theorem F yq_perform_same ((G F S Z V R class) (i z m h set))
			#"bytes_at S i z → z = Z → yq_act Z m h V R → yq_inv G F (ms i) V R → is_set V ∧ is_set R → ym_domain V = ym_domain m → yq_same G F S i m h (ms i)"
			(proof
				(c #"z = Z → (yq_act z m h V R ↔ yq_act Z m h V R)" (by congr))
				(s #"bytes_at S i z → yq_act z m h V R → yq_inv G F (ms i) V R → is_set V ∧ is_set R → ym_domain V = ym_domain m → yq_same G F S i m h (ms i)" yq_same_one)
				(by taut c s)))
		(theorem F yq_perform_skip ((G M W N F S Z class) (i z a m h set))
			#"yq_ready G M W N F S i m h → bytes_at S i z → z = Z → bytes_at F i a → ¬ a ∈ ex_W G → yq_act Z m h m h → yq_same G F S i m h (ms i)"
			(proof
				(v #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → ¬ a ∈ ex_W G → yq_inv G F (ms i) m h" yq_inv_step)
				(t #"is_set m ∧ is_set h" (iani set_is_set set_is_set))
				(d #"ym_domain m = ym_domain m" mEqId)
				(s #"bytes_at S i z → z = Z → yq_act Z m h m h → yq_inv G F (ms i) m h → is_set m ∧ is_set h → ym_domain m = ym_domain m → yq_same G F S i m h (ms i)" yq_perform_same)
				(by taut v t d s (yq_ready G M W N F S i m h))))
		# The two kinds of access give the same mapping guard at entry
		(theorem F yq_perform_access ((bound i z a set) (H Q wff) (G M W N F S I T L O X E D A C class) (m h set)
				(hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E")
				(r #"H → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_read (pair L (pair O (pair X E)))) D A C → bytes_at F i a → a ∈ ex_R G → raw_own G a → ex_loc G a = L → ex_val G a = X → Q ∧ yq_same G F S i m h (ms i)")
				(w #"H → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_write (pair L (pair O (pair X E)))) D A C → bytes_at F i a → a ∈ ex_W G → raw_own G a → ex_loc G a = L → ex_val G a = X → Q ∧ yq_same G F S i m h (ms i)"))
			#"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → H → Q ∧ yq_same G F S I m h (ms I)"
			(proof
				(g #"yq_ready G M W N F S i m h → yq_graph G M W N F" yq_ready_graph)
				(c #"i = I → (yq_same G F S i m h (ms i) ↔ yq_same G F S I m h (ms I))" (by congr))
				(l #"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_read → a ∈ ex_R G ∧ raw_own G a" yq_graph_read)
				(s #"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_write → a ∈ ex_W G ∧ raw_own G a" yq_graph_write)
				(b #"H → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_read (pair L (pair O (pair X E)))) D A C → bytes_at F i a → ex_kind G a = kind_read → ex_loc G a = L → ex_val G a = X → Q ∧ yq_same G F S I m h (ms I)" (by taut g c l r))
				(d #"H → i = I → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_write (pair L (pair O (pair X E)))) D A C → bytes_at F i a → ex_kind G a = kind_write → ex_loc G a = L → ex_val G a = X → Q ∧ yq_same G F S I m h (ms I)" (by taut g c s w))
				(u #"H → yq_ready G M W N F S I m h → pair I (ym_action (pair kind_read (pair L (pair O (pair X E)))) D A C) ∈ S → Q ∧ yq_same G F S I m h (ms I)" (!! yq_perform i z a ym_read_set hl ho hx he b))
				(v #"H → yq_ready G M W N F S I m h → pair I (ym_action (pair kind_write (pair L (pair O (pair X E)))) D A C) ∈ S → Q ∧ yq_same G F S I m h (ms I)" (!! yq_perform i z a ym_write_set hl ho hx he d))
				(x #"T = kind_read → (pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S ↔ pair I (ym_action (pair kind_read (pair L (pair O (pair X E)))) D A C) ∈ S)" (by congr))
				(y #"T = kind_write → (pair I (ym_action (pair T (pair L (pair O (pair X E)))) D A C) ∈ S ↔ pair I (ym_action (pair kind_write (pair L (pair O (pair X E)))) D A C) ∈ S)" (by congr))
				(by taut u v x y)))
		# The address of one octet need not be a number
		(theorem F yq_perform_read_octet ((G M W N F S D A C class) (i z a m h p x set))
			#"yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label kind_read (ym_octet p) ord_na x) D A C → bytes_at F i a → a ∈ ex_R G → raw_own G a → ex_loc G a = ym_octet p → ex_val G a = x → value_defined m p ∧ yq_same G F S i m h (ms i)"
			(proof
				(l #"yq_graph G M W N F → bytes_at F i a → yq_live G F i m → raw_own G a → ex_loc G a = ym_octet p → value_defined m p" yq_live_octet)
				(r #"yq_graph G M W N F → bytes_at F i a → yq_reads G F i m → a ∈ ex_R G → ex_loc G a = ym_octet p → ex_val G a = x → value_defined m p → bytes_at m p x" yq_reads_octet)
				(b #"bytes_at m p x ↔ pair p x ∈ m" yq_pair_at)
				(u #"value_defined m p ∧ pair p x ∈ m → yq_act (ym_action (ym_label kind_read (ym_octet p) ord_na x) D A C) m h m h" yq_octet_read_set)
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(s #"yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label kind_read (ym_octet p) ord_na x) D A C → bytes_at F i a → ¬ a ∈ ex_W G → yq_act (ym_action (ym_label kind_read (ym_octet p) ord_na x) D A C) m h m h → yq_same G F S i m h (ms i)" yq_perform_skip)
				(by taut l r b u n s (yq_ready G M W N F S i m h) (yq_inv G F i m h))))
		(theorem F yq_perform_write_octet ((G M W N F S D A C class) (i z a m h p x set))
			#"yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (ym_label kind_write (ym_octet p) ord_na x) D A C → bytes_at F i a → a ∈ ex_W G → raw_own G a → ex_loc G a = ym_octet p → ex_val G a = x → value_defined m p ∧ yq_same G F S i m h (ms i)"
			(proof
				(l #"yq_graph G M W N F → bytes_at F i a → yq_live G F i m → raw_own G a → ex_loc G a = ym_octet p → value_defined m p" yq_live_octet)
				(u #"value_defined m p → yq_act (ym_action (ym_label kind_write (ym_octet p) ord_na x) D A C) m h (seq_write m p (bytes_one x) u1) h" yq_octet_write_set)
				(v #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → a ∈ ex_W G → ex_loc G a = ym_octet p → ex_val G a = x → value_defined m p → yq_inv G F (ms i) (seq_write m p (bytes_one x) u1) h" yq_inv_store_octet)
				(t #"is_set (seq_write m p (bytes_one x) u1) ∧ is_set h" (iani (ax_mp set_is_set yq_octet_set) set_is_set))
				(d #"value_defined m p → ym_domain (seq_write m p (bytes_one x) u1) = ym_domain m" yq_octet_domain)
				(s #"bytes_at S i z → z = ym_action (ym_label kind_write (ym_octet p) ord_na x) D A C → yq_act (ym_action (ym_label kind_write (ym_octet p) ord_na x) D A C) m h (seq_write m p (bytes_one x) u1) h → yq_inv G F (ms i) (seq_write m p (bytes_one x) u1) h → is_set (seq_write m p (bytes_one x) u1) ∧ is_set h → ym_domain (seq_write m p (bytes_one x) u1) = ym_domain m → yq_same G F S i m h (ms i)" yq_perform_same)
				(by taut l u v t d s (yq_ready G M W N F S i m h) (yq_inv G F i m h))))
		(theorem F yq_perform_octet_set ((G M W N F S I T D A C class) (m h p x set))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet p) ord_na x) D A C) ∈ S → T = kind_read ∨ T = kind_write → value_defined m p ∧ yq_same G F S I m h (ms I)"
			(proof
				(o #"is_set ord_na" ym_no_set)
				(u #"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair (ym_octet p) (pair ord_na (pair x excl_no)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → T. → value_defined m p ∧ yq_same G F S I m h (ms I)" (!! yq_perform_access i z a ym_octet_set o set_is_set ym_no_set (La1i yq_perform_read_octet) (La1i yq_perform_write_octet)))
				(v #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet p) ord_na x) D A C) ∈ S → T = kind_read ∨ T = kind_write → T. → value_defined m p ∧ yq_same G F S I m h (ms I)" u)
				(t #"T." tru)
				(by taut v t)))
		(theorem F yq_perform_octet ((G M W N F S I T P X D A C class) (m h set))
			#"yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet P) ord_na X) D A C) ∈ S → T = kind_read ∨ T = kind_write → is_set P ∧ is_set X → value_defined m P ∧ yq_same G F S I m h (ms I)"
			(proof
				(u #"yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet p) ord_na x) D A C) ∈ S → T = kind_read ∨ T = kind_write → value_defined m p ∧ yq_same G F S I m h (ms I)" yq_perform_octet_set)
				(c #"p = P ∧ x = X → (pair I (ym_action (ym_label T (ym_octet p) ord_na x) D A C) ∈ S ↔ pair I (ym_action (ym_label T (ym_octet P) ord_na X) D A C) ∈ S)" (by congr))
				(d #"p = P → (value_defined m p ↔ value_defined m P)" (by congr))
				(f #"p = P ∧ x = X → yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet P) ord_na X) D A C) ∈ S → T = kind_read ∨ T = kind_write → value_defined m P ∧ yq_same G F S I m h (ms I)" (by taut u c d))
				(g #"is_set P ∧ is_set X → yq_ready G M W N F S I m h → pair I (ym_action (ym_label T (ym_octet P) ord_na X) D A C) ∈ S → T = kind_read ∨ T = kind_write → value_defined m P ∧ yq_same G F S I m h (ms I)" (!! yq_end_sets p x f))
				(by taut g)))
		# Ordinary and exclusive actions access the same word
		(theorem F yq_perform_read_word ((G M W N F S E D A C class) (i z a m h p k o x set) (he #"is_set E"))
			#"pNat p ∧ pNat k ∧ pNat x → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_read (pair (ym_word p k) (pair o (pair x E)))) D A C → bytes_at F i a → a ∈ ex_R G → raw_own G a → ex_loc G a = ym_word p k → ex_val G a = x → ym_mapped m p k ∧ yq_same G F S i m h (ms i)"
			(proof
				(l #"yq_graph G M W N F → bytes_at F i a → yq_live G F i m → raw_own G a → ex_loc G a = ym_word p k → ym_mapped m p k" yq_live_word)
				(r #"yq_graph G M W N F → bytes_at F i a → yq_reads G F i m → a ∈ ex_R G → ex_loc G a = ym_word p k → ex_val G a = x → pNat p ∧ pNat k → ym_mapped m p k → bytes_slice m p k = mem_raw_le k x" yq_reads_word)
				(u #"ym_mapped m p k ∧ bytes_slice m p k = mem_raw_le k x → yq_act (ym_action (pair kind_read (pair (ym_word p k) (pair o (pair x E)))) D A C) m h m h" (yq_word_read_set set_is_set he))
				(n #"a ∈ ex_R G → ¬ a ∈ ex_W G" ex_R_not_W)
				(s #"yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_read (pair (ym_word p k) (pair o (pair x E)))) D A C → bytes_at F i a → ¬ a ∈ ex_W G → yq_act (ym_action (pair kind_read (pair (ym_word p k) (pair o (pair x E)))) D A C) m h m h → yq_same G F S i m h (ms i)" yq_perform_skip)
				(by taut l r u n s (yq_ready G M W N F S i m h) (yq_inv G F i m h))))
		(theorem F yq_perform_write_word ((G M W N F S E D A C class) (i z a m h p k o x set) (he #"is_set E"))
			#"pNat p ∧ pNat k ∧ pNat x → yq_ready G M W N F S i m h → bytes_at S i z → z = ym_action (pair kind_write (pair (ym_word p k) (pair o (pair x E)))) D A C → bytes_at F i a → a ∈ ex_W G → raw_own G a → ex_loc G a = ym_word p k → ex_val G a = x → ym_mapped m p k ∧ yq_same G F S i m h (ms i)"
			(proof
				(l #"yq_graph G M W N F → bytes_at F i a → yq_live G F i m → raw_own G a → ex_loc G a = ym_word p k → ym_mapped m p k" yq_live_word)
				(u #"ym_mapped m p k → yq_act (ym_action (pair kind_write (pair (ym_word p k) (pair o (pair x E)))) D A C) m h (seq_write m p (mem_raw_le k x) k) h" (yq_word_write_set set_is_set he))
				(v #"yq_graph G M W N F → bytes_at F i a → yq_inv G F i m h → a ∈ ex_W G → ex_loc G a = ym_word p k → ex_val G a = x → ym_mapped m p k → pNat p ∧ pNat k ∧ pNat x → yq_inv G F (ms i) (seq_write m p (mem_raw_le k x) k) h" yq_inv_store_word)
				(t #"pNat p ∧ pNat k ∧ pNat x → is_set (seq_write m p (mem_raw_le k x) k) ∧ is_set h" (iand (ax_mp set_is_set yq_word_set) (La1i set_is_set)))
				(d #"pNat p ∧ pNat k ∧ pNat x → ym_mapped m p k → ym_domain (seq_write m p (mem_raw_le k x) k) = ym_domain m" yq_word_domain)
				(s #"bytes_at S i z → z = ym_action (pair kind_write (pair (ym_word p k) (pair o (pair x E)))) D A C → yq_act (ym_action (pair kind_write (pair (ym_word p k) (pair o (pair x E)))) D A C) m h (seq_write m p (mem_raw_le k x) k) h → yq_inv G F (ms i) (seq_write m p (mem_raw_le k x) k) h → is_set (seq_write m p (mem_raw_le k x) k) ∧ is_set h → ym_domain (seq_write m p (mem_raw_le k x) k) = ym_domain m → yq_same G F S i m h (ms i)" yq_perform_same)
				(by taut l u v t d s (yq_ready G M W N F S i m h) (yq_inv G F i m h))))
		(theorem F yq_perform_word ((G M W N F S I T E D A C class) (m h p k o x set) (he #"is_set E"))
			#"yq_ready G M W N F S I m h → pair I (ym_action (pair T (pair (ym_word p k) (pair o (pair x E)))) D A C) ∈ S → T = kind_read ∨ T = kind_write → pNat p ∧ pNat k ∧ pNat x → ym_mapped m p k ∧ yq_same G F S I m h (ms I)"
			'(!! yq_perform_access i z a ym_word_set set_is_set set_is_set he (yq_perform_read_word he) (yq_perform_write_word he)))
	))
