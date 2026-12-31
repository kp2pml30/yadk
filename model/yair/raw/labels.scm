(define-library (model yair raw labels)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw cuts) F) model/yair/raw/cuts:)
		(prefix (only (model yair raw actions) F) model/yair/raw/actions:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/labels"))
		(import-unit F model/yair/raw/cuts:F)
		(import-unit F model/yair/raw/actions:F)
		# Only the label has to agree, whatever the dependencies are
		(theorem F yq_event_label ((G F L D Q C class) (a i y z set))
			#"ym_event G F y a i a → y = z → z = ym_action L D Q C → ex_label G a = L"
			(proof
				(t #"y = z → z = ym_action L D Q C → y = ym_action L D Q C" Teqtr)
				(u #"y = ym_action L D Q C → y = ym_action l d q c → ym_action L D Q C = ym_action l d q c" Teqtr3)
				(p #"ym_action L D Q C = ym_action l d q c → L = l" ym_pair_left)
				(e #"L = l → l = ex_label G a → ex_label G a = L" (exp (opsSym (imp Teqtr))))
				(f #"y = ym_action l d q c ∧ l = ex_label G a ∧ (bytes_at F i a → ((related (imm_data G) a a ↔ i ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) a a ↔ i ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) a a ↔ i ∈ q) ∧ (related (imm_ctrl G) a a ↔ i ∈ c)) → y = z → z = ym_action L D Q C → ex_label G a = L" (by taut t u p e))
				(!! eex l (!! eex d (!! eex q (!! eex c f))))))
		(theorem F yq_graph_label ((G M W N F L D Q C class) (i a z set))
			#"yq_graph G M W N F → bytes_at F i a → bytes_at W i z → z = ym_action L D Q C → ex_label G a = L"
			(proof
				(ev #"yq_graph G M W N F → bytes_at F i a → ∃ y (bytes_at W i y ∧ ym_event G F y a i a)" (Lsyl (!! eex t (!! ym_fits_event y)) (!! yq_graph_fits t)))
				(u #"yq_graph G M W N F → bytes_at W i y → bytes_at W i z → y =s z" (Lsyl seq_unique yq_graph_seq))
				(e #"y = z ↔ y =s z" mSetEq)
				(l #"ym_event G F y a i a → y = z → z = ym_action L D Q C → ex_label G a = L" yq_event_label)
				(f #"bytes_at W i y ∧ ym_event G F y a i a → yq_graph G M W N F → bytes_at W i z → z = ym_action L D Q C → ex_label G a = L" (by taut u e l))
				(g #"∃ y (bytes_at W i y ∧ ym_event G F y a i a) → yq_graph G M W N F → bytes_at W i z → z = ym_action L D Q C → ex_label G a = L" (!! eex y f))
				(by taut ev g)))
		# Each field of the event is a set by well-formedness
		(theorem F yq_field_set ((G F class) (a set)) #"label_on G F → a ∈ ex_E G → is_set (value F a)"
			(proof
				(d #"label_on G F → function_on (ex_E G) F" anl)
				(exp (Lsyl value_is_set (sylc function_on_at (anwl d) anr)))))
		(theorem F yq_label_fields ((G T L O X E class) (a set) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"wf_labels G ∧ a ∈ ex_E G → ex_label G a = pair T (pair L (pair O (pair X E))) → ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E"
			(proof
				(w #"wf_labels G → label_on G (ex_tids G) ∧ label_on G (ex_kinds G) ∧ label_on G (ex_locs G) ∧ label_on G (ex_ords G) ∧ label_on G (ex_vals G) ∧ label_on G (ex_excls G)" Lid)
				(t #"label_on G (ex_kinds G) → a ∈ ex_E G → is_set (ex_kind G a)" yq_field_set)
				(l #"label_on G (ex_locs G) → a ∈ ex_E G → is_set (ex_loc G a)" yq_field_set)
				(o #"label_on G (ex_ords G) → a ∈ ex_E G → is_set (ex_ord G a)" yq_field_set)
				(x #"label_on G (ex_vals G) → a ∈ ex_E G → is_set (ex_val G a)" yq_field_set)
				(e #"label_on G (ex_excls G) → a ∈ ex_E G → is_set (ex_excl G a)" yq_field_set)
				(p #"wf_labels G ∧ a ∈ ex_E G → is_set (ex_kind G a)" (by taut w t))
				(q #"wf_labels G ∧ a ∈ ex_E G → is_set (ex_loc G a)" (by taut w l))
				(r #"wf_labels G ∧ a ∈ ex_E G → is_set (ex_ord G a)" (by taut w o))
				(s #"wf_labels G ∧ a ∈ ex_E G → is_set (ex_val G a)" (by taut w x))
				(u #"wf_labels G ∧ a ∈ ex_E G → is_set (ex_excl G a)" (by taut w e))
				(b1 #"(wf_labels G ∧ a ∈ ex_E G) ∧ ex_label G a = pair T (pair L (pair O (pair X E))) → ex_kind G a = T ∧ pair (ex_loc G a) (pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a))) = pair L (pair O (pair X E))" (pair_injd (anwl p) (La1i ym_pair_set) (La1i ht) (La1i ym_pair_set) anr))
				(b2 #"(wf_labels G ∧ a ∈ ex_E G) ∧ ex_label G a = pair T (pair L (pair O (pair X E))) → ex_loc G a = L ∧ pair (ex_ord G a) (pair (ex_val G a) (ex_excl G a)) = pair O (pair X E)" (pair_injd (anwl q) (La1i ym_pair_set) (La1i hl) (La1i ym_pair_set) (anrd b1)))
				(b3 #"(wf_labels G ∧ a ∈ ex_E G) ∧ ex_label G a = pair T (pair L (pair O (pair X E))) → ex_ord G a = O ∧ pair (ex_val G a) (ex_excl G a) = pair X E" (pair_injd (anwl r) (La1i ym_pair_set) (La1i ho) (La1i ym_pair_set) (anrd b2)))
				(b4 #"(wf_labels G ∧ a ∈ ex_E G) ∧ ex_label G a = pair T (pair L (pair O (pair X E))) → ex_val G a = X ∧ ex_excl G a = E" (pair_injd (anwl s) (anwl u) (La1i hx) (La1i he) (anrd b3)))
				(by taut b1 b2 b3 b4)))
		(theorem F pub yq_label_at ((G M W N F T L O X E D Q C class) (i a z set)
				(ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"yq_graph G M W N F → bytes_at F i a → bytes_at W i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E"
			(proof
				(w #"yq_graph G M W N F → wf_labels G" (Lsyl ex_labels (anld yq_graph_wf)))
				(e #"yq_graph G M W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G" yq_graph_event)
				(l #"yq_graph G M W N F → bytes_at F i a → bytes_at W i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → ex_label G a = pair T (pair L (pair O (pair X E)))" yq_graph_label)
				(f #"wf_labels G ∧ a ∈ ex_E G → ex_label G a = pair T (pair L (pair O (pair X E))) → ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E" (yq_label_fields ht hl ho hx he))
				(by taut w e l f)))
		(theorem F pub yq_label_event ((G M W N F T L O X E D Q C class) (i z set) (bound a set)
				(ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"yq_graph G M W N F → bytes_at W i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → ∃ a (bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E)"
			(proof
				(b #"yq_graph G M W N F → bytes_at W i z → word_below N i" (exp (anld (sylc seq_bound (anwl yq_graph_seq) anr))))
				(n #"yq_graph G M W N F → word_below N i → ∃ a bytes_at F i a" (!! yq_graph_number a))
				(l #"yq_graph G M W N F → bytes_at F i a → bytes_at W i z → z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E" (yq_label_at ht hl ho hx he))
				(f #"yq_graph G M W N F ∧ bytes_at W i z ∧ z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → bytes_at F i a → bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E" (by taut l))
				(g #"yq_graph G M W N F ∧ bytes_at W i z ∧ z = ym_action (pair T (pair L (pair O (pair X E)))) D Q C → (∃ a bytes_at F i a) → ∃ a (bytes_at F i a ∧ ex_kind G a = T ∧ ex_loc G a = L ∧ ex_ord G a = O ∧ ex_val G a = X ∧ ex_excl G a = E)" (!! eximd a f))
				(by taut b n g)))
		(theorem F pub yq_graph_read ((G M W N F class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_read → a ∈ ex_R G ∧ raw_own G a"
			(proof
				(e #"yq_graph G M W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G" yq_graph_event)
				(r #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(x #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(by taut e r x (raw_own G a))))
		(theorem F pub yq_graph_write ((G M W N F class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → ex_kind G a = kind_write → a ∈ ex_W G ∧ raw_own G a"
			(proof
				(e #"yq_graph G M W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G" yq_graph_event)
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(x #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(by taut e w x (raw_own G a))))
		# Word accesses have the same effect in and out of updates
		(theorem F yq_word_of ((T M H N class) (a k x set))
			#"ym_mapped M a k ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)) → yq_effect T (ym_word a k) M H N H x"
			(proof
				(l #"ym_word a k = ym_word a k" mEqId)
				(h #"H = H" mEqId)
				(b #"ym_mapped M a k ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)) → (ym_word a k = ym_word a k ∧ (ym_mapped M a k ∧ H = H)) ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k))" (by taut l h))
				(c #"ym_mapped M a k ∧ ((T = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (T = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)) → yq_on_word T (ym_word a k) M H N H x" (by exi b a k))
				(by taut c (yq_effect T (ym_word a k) M H N H x))))
		(theorem F yq_word_read_set ((M H O E D Q C class) (a k x set) (ho #"is_set O") (he #"is_set E"))
			#"ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x → yq_act (ym_action (pair kind_read (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H M H"
			(proof
				(t #"kind_read = kind_read" mEqId)
				(m #"M = M" mEqId)
				(r #"ym_mapped M a k ∧ ((kind_read = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ M = M)) ∨ (kind_read = kind_write ∧ M = seq_write M a (mem_raw_le k x) k)) → yq_effect kind_read (ym_word a k) M H M H x" yq_word_of)
				(s #"yq_effect kind_read (ym_word a k) M H M H x → yq_act (ym_action (pair kind_read (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H M H" (yq_act_of ym_read_set ym_word_set ho he ym_pair_set))
				(by taut t m r s)))
		(theorem F yq_word_write_set ((M H O E D Q C class) (a k x set) (ho #"is_set O") (he #"is_set E"))
			#"ym_mapped M a k → yq_act (ym_action (pair kind_write (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H (seq_write M a (mem_raw_le k x) k) H"
			(proof
				(t #"kind_write = kind_write" mEqId)
				(m #"seq_write M a (mem_raw_le k x) k = seq_write M a (mem_raw_le k x) k" mEqId)
				(r #"ym_mapped M a k ∧ ((kind_write = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ seq_write M a (mem_raw_le k x) k = M)) ∨ (kind_write = kind_write ∧ seq_write M a (mem_raw_le k x) k = seq_write M a (mem_raw_le k x) k)) → yq_effect kind_write (ym_word a k) M H (seq_write M a (mem_raw_le k x) k) H x" yq_word_of)
				(s #"yq_effect kind_write (ym_word a k) M H (seq_write M a (mem_raw_le k x) k) H x → yq_act (ym_action (pair kind_write (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H (seq_write M a (mem_raw_le k x) k) H" (yq_act_of ym_write_set ym_word_set ho he ym_pair_set))
				(by taut t m r s)))
		(theorem F yq_word_read ((M H A K O X E D Q C class) (ha #"is_set A") (hk #"is_set K") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"ym_mapped M A K ∧ bytes_slice M A K = mem_raw_le K X → yq_act (ym_action (pair kind_read (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H M H"
			(proof
				(r #"ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x → yq_act (ym_action (pair kind_read (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H M H" (yq_word_read_set ho he))
				(c #"a = A ∧ k = K ∧ x = X → ((ym_mapped M a k ∧ bytes_slice M a k = mem_raw_le k x → yq_act (ym_action (pair kind_read (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H M H) ↔ (ym_mapped M A K ∧ bytes_slice M A K = mem_raw_le K X → yq_act (ym_action (pair kind_read (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H M H))" (by congr))
				(f #"a = A → k = K → x = X → ym_mapped M A K ∧ bytes_slice M A K = mem_raw_le K X → yq_act (ym_action (pair kind_read (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H M H" (by taut r c))
				(ax_mp hx (!! eex x (ax_mp hk (!! eex k (ax_mp ha (!! eex a f))))))))
		(theorem F yq_word_write ((M H A K O X E D Q C class) (ha #"is_set A") (hk #"is_set K") (ho #"is_set O") (hx #"is_set X") (he #"is_set E"))
			#"ym_mapped M A K → yq_act (ym_action (pair kind_write (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H (seq_write M A (mem_raw_le K X) K) H"
			(proof
				(r #"ym_mapped M a k → yq_act (ym_action (pair kind_write (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H (seq_write M a (mem_raw_le k x) k) H" (yq_word_write_set ho he))
				(c #"a = A ∧ k = K ∧ x = X → ((ym_mapped M a k → yq_act (ym_action (pair kind_write (pair (ym_word a k) (pair O (pair x E)))) D Q C) M H (seq_write M a (mem_raw_le k x) k) H) ↔ (ym_mapped M A K → yq_act (ym_action (pair kind_write (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H (seq_write M A (mem_raw_le K X) K) H))" (by congr))
				(f #"a = A → k = K → x = X → ym_mapped M A K → yq_act (ym_action (pair kind_write (pair (ym_word A K) (pair O (pair X E)))) D Q C) M H (seq_write M A (mem_raw_le K X) K) H" (by taut r c))
				(ax_mp hx (!! eex x (ax_mp hk (!! eex k (ax_mp ha (!! eex a f))))))))
		(theorem F yq_fence ((M H O D Q C class) (ho #"is_set O"))
			#"yq_act (ym_action (ym_label_fence O) D Q C) M H M H"
			(proof
				(t #"kind_fence = kind_fence" mEqId)
				(m #"M = M" mEqId)
				(h #"H = H" mEqId)
				(s #"yq_effect kind_fence mz M H M H x → yq_act (ym_action (ym_label kind_fence mz O x) D Q C) M H M H" (yq_act_of ym_fence_set ym_no_set ho ym_no_set ym_pair_set))
				(c #"x = mz → (yq_act (ym_action (ym_label kind_fence mz O x) D Q C) M H M H ↔ yq_act (ym_action (ym_label kind_fence mz O mz) D Q C) M H M H)" (by congr))
				(f #"x = mz → yq_act (ym_action (ym_label kind_fence mz O mz) D Q C) M H M H" (by taut t m h s c (yq_effect kind_fence mz M H M H x)))
				(ax_mp ym_no_set (!! eex x f))))
		(theorem F yq_io_read_set ((M H D Q C class) (x set))
			#"x = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx x) D Q C) M H M H"
			(proof
				(t #"kind_read = kind_read" mEqId)
				(l #"ym_io = ym_io" mEqId)
				(m #"M = M" mEqId)
				(h #"H = H" mEqId)
				(s #"yq_effect kind_read ym_io M H M H x → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx x) D Q C) M H M H" (yq_act_of ym_read_set ym_io_set ym_rlx_set ym_yes_set ym_pair_set))
				(by taut t l m h s (yq_effect kind_read ym_io M H M H x))))
		(theorem F yq_io_read ((M H X D Q C class) (hx #"is_set X"))
			#"X = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx X) D Q C) M H M H"
			(proof
				(r #"x = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx x) D Q C) M H M H" yq_io_read_set)
				(c #"x = X → ((x = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx x) D Q C) M H M H) ↔ (X = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx X) D Q C) M H M H))" (by congr))
				(f #"x = X → X = H → yq_act (ym_action (ym_label_ex kind_read ym_io ord_rlx X) D Q C) M H M H" (by taut r c))
				(ax_mp hx (!! eex x f))))
		(theorem F yq_io_write_set ((M H D Q C class) (x set))
			#"yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D Q C) M H M x"
			(proof
				(t #"kind_write = kind_write" mEqId)
				(l #"ym_io = ym_io" mEqId)
				(m #"M = M" mEqId)
				(h #"x = x" mEqId)
				(s #"yq_effect kind_write ym_io M H M x x → yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D Q C) M H M x" (yq_act_of ym_write_set ym_io_set ym_rlx_set ym_yes_set ym_pair_set))
				(by taut t l m h s (yq_effect kind_write ym_io M H M x x))))
		(theorem F yq_io_write ((M H X D Q C class) (hx #"is_set X"))
			#"yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D Q C) M H M X"
			(proof
				(r #"yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D Q C) M H M x" yq_io_write_set)
				(c #"x = X → (yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx x) D Q C) M H M x ↔ yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D Q C) M H M X)" (by congr))
				(f #"x = X → yq_act (ym_action (ym_label_ex kind_write ym_io ord_rlx X) D Q C) M H M X" (by taut r c))
				(ax_mp hx (!! eex x f))))))
