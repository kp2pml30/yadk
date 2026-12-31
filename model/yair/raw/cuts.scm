(define-library (model yair raw cuts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw order) F) model/yair/raw/order:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/cuts"))
		(import-unit F model/yair/raw/order:F)
		(def F yq_graph ((G M W N F class) (dummy t x set)) wff
			#"((single_consistent G ∧ imm_wf G) ∧ ym_init G M ∧ (¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M)) ∧ (seq_of W N seq_univ ∧ ∃ t ((¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F))")
		(theorem F pub yq_state_seq ((P L M B class) (s g d c e w n k set)) #"ym_at P L M B s → s = ym_state g d c e w n k → seq_of w n seq_univ"
			(proof
				(i #"ym_at P L M B s → ym_inv s" ym_at_deps)
				(j #"ym_inv s → s = ym_state g d c e w n k → ym_deps_ok d c w n" ym_inv_at)
				(q #"ym_deps_ok d c w n → seq_of w n seq_univ" (Lsyl anl ym_ok_seq))
				(by taut i j q)))
		(theorem F yq_runs_init ((P L T M G class)) #"ym_runs P L T M G → ym_init G M" (with-dummies (u x v s) 'an3lr))
		(theorem F yq_graph_parts ((G M W N F class) (bound t x set))
			#"yq_graph G M W N F ↔ ((single_consistent G ∧ imm_wf G) ∧ ym_init G M ∧ (¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M)) ∧ (seq_of W N seq_univ ∧ ∃ t ((¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F))" (proof Lbiid))
		(theorem F pub yq_runs_graph ((P L M G W N F class) (t b set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ¬ raw_reuse G ym_shared → ¬ ym_loose G M → ym_fits G t W N F → seq_of W N seq_univ → yq_graph G M W N F"
			(proof
				(s #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → single_consistent G ∧ imm_wf G" yq_runs_single)
				(i #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ym_init G M" yq_runs_init)
				(n #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ¬ t = tid_init" yq_runs_not_init)
				(f #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)" (!! iald x yq_runs_thread))
				(k #"ym_runs P L (adjoin_class empty_class (pair t b)) M G ∧ ym_fits G t W N F → (¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F" (by taut n f))
				(e #"ym_runs P L (adjoin_class empty_class (pair t b)) M G ∧ ym_fits G t W N F → ∃ u ((¬ u = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G u)) ∧ ym_fits G u W N F)" (by exi k t))
				(h #"yq_graph G M W N F ↔ ((single_consistent G ∧ imm_wf G) ∧ ym_init G M ∧ (¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M)) ∧ (seq_of W N seq_univ ∧ ∃ u ((¬ u = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G u)) ∧ ym_fits G u W N F))" (!! yq_graph_parts u x))
				(by taut s i e h)))
		(theorem F pub yq_graph_single ((G M W N F class)) #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" (proof (Lsyl an3l (bi1i (!! yq_graph_parts t x)))))
		(theorem F pub yq_graph_wf ((G M W N F class)) #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" '(Lsyl single_wf (anld yq_graph_single)))
		(theorem F pub yq_graph_init ((G M W N F class)) #"yq_graph G M W N F → ym_init G M" (proof (Lsyl anllr (bi1i (!! yq_graph_parts t x)))))
		(theorem F pub yq_graph_safe ((G M W N F class)) #"yq_graph G M W N F → ¬ raw_reuse G ym_shared ∧ ¬ ym_loose G M" (proof (Lsyl anlr (bi1i (!! yq_graph_parts t x)))))
		(theorem F pub yq_graph_seq ((G M W N F class)) #"yq_graph G M W N F → seq_of W N seq_univ" (proof (Lsyl anrl (bi1i (!! yq_graph_parts t x)))))
		(theorem F yq_graph_thread ((G M W N F class) (bound t x set))
			#"yq_graph G M W N F → ∃ t ((¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F)" (proof anrr))
		(theorem F pub yq_graph_fits ((G M W N F class) (bound t set)) #"yq_graph G M W N F → ∃ t ym_fits G t W N F"
			(proof (Lsyl (!! eximi t anr) (!! yq_graph_thread t x))))
		(theorem F yq_fits_seq ((G T W N F class)) #"ym_fits G T W N F → seq_of F N (ex_thread G T)"
			(proof (Lsyl an3l (!! ym_fits_parts a b i j z l d q c))))
		(theorem F pub yq_graph_number ((G M W N F class) (i set) (bound a set)) #"yq_graph G M W N F → word_below N i → ∃ a bytes_at F i a"
			(proof
				(k #"ym_fits G t W N F → word_below N i → ∃ a bytes_at F i a" (Lsyl (!! seq_total a) yq_fits_seq))
				(Lsyl (!! eex t k) (!! yq_graph_fits t))))
		(theorem F pub yq_graph_bound ((G M W N F class) (i a set)) #"yq_graph G M W N F → bytes_at F i a → word_below N i"
			(proof
				(k #"ym_fits G t W N F → bytes_at F i a → word_below N i" (exp (anld (sylc seq_bound (anwl yq_fits_seq) anr))))
				(Lsyl (!! eex t k) (!! yq_graph_fits t))))
		(theorem F pub yq_graph_po ((G M W N F class) (i j a b set)) #"yq_graph G M W N F → bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)"
			(proof (Lsyl (!! eex t ym_fits_po) (!! yq_graph_fits t))))
		(theorem F yq_graph_unique ((G M W N F class) (i a x set)) #"yq_graph G M W N F → bytes_at F i x → bytes_at F i a → x = a"
			(proof
				(k #"ym_fits G t W N F → bytes_at F i x → bytes_at F i a → x =s a" (Lsyl seq_unique yq_fits_seq))
				(u #"yq_graph G M W N F → bytes_at F i x → bytes_at F i a → x =s a" (Lsyl (!! eex t k) (!! yq_graph_fits t)))
				(e #"x = a ↔ x =s a" mSetEq)
				(by taut u e)))
		(theorem F yq_graph_event ((G M W N F class) (i a set)) #"yq_graph G M W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G"
			(proof
				(b #"ym_fits G t W N F → bytes_at F i a → word_below N i ∧ a ∈_class ex_thread G t" (Lsyl seq_bound yq_fits_seq))
				(m #"a ∈ ex_thread G t ↔ a ∈_class ex_thread G t" set_mem)
				(e #"a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ex_tid G a = t" in_ex_thread)
				(n #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(c #"ex_tid G a = t → ex_tid G a = tid_init → t = tid_init" Teqtr3)
				(k #"(¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G" (by taut b m e n c))
				(Lsyl (!! eex t k) (!! yq_graph_thread t x))))
		(theorem F yq_graph_index ((G M W N F class) (a set) (bound i set)) #"yq_graph G M W N F → a ∈ ex_E G ∧ ¬ a ∈ ex_init G → ∃ i bytes_at F i a"
			(proof
				(s #"∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t) → ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)" Lid)
				(m #"∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t) → (a ∈ ex_E G ∧ ¬ a ∈ ex_init G → a ∈ ex_thread G t)" (by inst s a))
				(n #"ym_fits G t W N F → a ∈ ex_thread G t → ∃ i bytes_at F i a" (!! ym_fits_number i))
				(k #"(¬ t = tid_init ∧ ∀ x (x ∈ ex_E G ∧ ¬ x ∈ ex_init G → x ∈ ex_thread G t)) ∧ ym_fits G t W N F → a ∈ ex_E G ∧ ¬ a ∈ ex_init G → ∃ i bytes_at F i a" (by taut m n))
				(Lsyl (!! eex t k) (!! yq_graph_thread t x))))
		(def F yq_future ((F I class) (x set) (dummy j set)) wff #"∃ j (bytes_at F j x ∧ ¬ paLT j I)")
		(theorem F yq_graph_nat ((G M W N F class) (i a set)) #"yq_graph G M W N F → bytes_at F i a → pNat i"
			'(exp (word_belowNat (imp yq_graph_bound))))
		(theorem F yq_future_of ((F I class) (j x set)) #"bytes_at F j x ∧ ¬ paLT j I → yq_future F I x"
			(proof (h #"bytes_at F j x ∧ ¬ paLT j I → bytes_at F j x ∧ ¬ paLT j I" Lid) (by exi h j)))
		(theorem F pub yq_future_here ((G M W N F class) (i a set)) #"yq_graph G M W N F → bytes_at F i a → yq_future F i a"
			'(exp (Lsyl yq_future_of (iand anr (Lsyl ordIrrefl (imp yq_graph_nat))))))
		(theorem F pub yq_future_event ((G M W N F I class) (x set)) #"yq_graph G M W N F → yq_future F I x → x ∈ ex_E G ∧ ¬ x ∈ ex_init G"
			(proof (!! opsElim j (exp (sylc yq_graph_event anl anrl)))))
		(theorem F pub yq_future_zero ((G M W N F class) (x set)) #"yq_graph G M W N F → (yq_future F mz x ↔ x ∈ ex_E G ∧ ¬ x ∈ ex_init G)"
			(proof
				(n #"yq_graph G M W N F → x ∈ ex_E G ∧ ¬ x ∈ ex_init G → ∃ j bytes_at F j x" (!! yq_graph_index j))
				(k #"yq_graph G M W N F → bytes_at F j x → yq_future F mz x" (exp (Lsyl yq_future_of (iand anr (Lsyl ordZeroLeast (imp yq_graph_nat))))))
				(e #"yq_graph G M W N F → ∃ j bytes_at F j x → yq_future F mz x" (!! opsElim j k))
				(f #"yq_graph G M W N F → yq_future F mz x → x ∈ ex_E G ∧ ¬ x ∈ ex_init G" yq_future_event)
				(by taut n e f)))
		(theorem F pub yq_future_end ((G M W N F class) (x set)) #"yq_graph G M W N F → ¬ yq_future F N x"
			(proof
				(l #"yq_graph G M W N F → bytes_at F j x → paLT j N" (exp (anrd (imp yq_graph_bound))))
				(k #"bytes_at F j x ∧ ¬ paLT j N → ¬ yq_graph G M W N F" (by taut l))
				(h #"yq_future F N x → ¬ yq_graph G M W N F" (!! eex j k))
				(by taut h)))
		# At the cut, or beyond it
		(theorem F yq_cut_split ((I J class)) #"pNat I ∧ pNat J → ¬ paLT J I → I = J ∨ paLT I J" (proof (by lia :cert ((0 1)))))
		(theorem F yq_cut_after ((I J class)) #"pNat I ∧ pNat J → (¬ paLT J (ms I) ↔ paLT I J)"
			(proof
				(a #"pNat I ∧ pNat J → ¬ paLT J (ms I) → paLT I J" (by lia :cert ((0 1))))
				(b #"pNat I ∧ pNat J → paLT I J → ¬ paLT J (ms I)" (by lia :cert ((0 1))))
				(by taut a b)))
		(theorem F pub yq_future_step ((G M W N F class) (i a x set))
			#"yq_graph G M W N F → bytes_at F i a → (yq_future F i x ↔ x = a ∨ yq_future F (ms i) x)"
			(proof
				(i1 #"yq_graph G M W N F → bytes_at F i a → pNat i" yq_graph_nat)
				(j1 #"yq_graph G M W N F → bytes_at F j x → pNat j" yq_graph_nat)
				(c #"i = j → (bytes_at F i x ↔ bytes_at F j x)" (by subst))
				(u #"yq_graph G M W N F → bytes_at F i x → bytes_at F i a → x = a" yq_graph_unique)
				(l #"pNat i ∧ pNat j → ¬ paLT j i → i = j ∨ paLT i j" yq_cut_split)
				(b #"pNat i ∧ pNat j → (¬ paLT j (ms i) ↔ paLT i j)" yq_cut_after)
				(f #"bytes_at F j x ∧ ¬ paLT j (ms i) → yq_future F (ms i) x" yq_future_of)
				(k #"yq_graph G M W N F ∧ bytes_at F i a → bytes_at F j x ∧ ¬ paLT j i → x = a ∨ yq_future F (ms i) x" (by taut i1 j1 c u l b f))
				(g #"yq_graph G M W N F ∧ bytes_at F i a → yq_future F i x → x = a ∨ yq_future F (ms i) x" (!! opsElim j k))
				(e #"x = a → (bytes_at F i x ↔ bytes_at F i a)" (by subst))
				(h #"yq_graph G M W N F → bytes_at F i x → yq_future F i x" yq_future_here)
				(m #"pNat i ∧ pNat j → ¬ paLT j (ms i) → ¬ paLT j i" (by lia :cert ((0 1))))
				(p #"yq_graph G M W N F ∧ bytes_at F i a → bytes_at F j x ∧ ¬ paLT j (ms i) → bytes_at F j x ∧ ¬ paLT j i" (by taut i1 j1 m))
				(q #"yq_graph G M W N F ∧ bytes_at F i a → yq_future F (ms i) x → yq_future F i x" (!! eximd j p))
				(by taut g e h q)))
		(theorem F yq_graph_after ((G M W N F class) (i a x set))
			#"yq_graph G M W N F → bytes_at F i a → related (ex_po G) a x → x ∈ ex_E G ∧ ¬ x ∈ ex_init G"
			(proof
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(e #"yq_graph G M W N F → bytes_at F i a → a ∈ ex_E G ∧ ¬ a ∈ ex_init G" yq_graph_event)
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(s #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a x → a ∈ ex_E G ∧ x ∈ ex_E G" strict_order_on)
				(r #"strict_order (ex_E G) (ex_po G) → related (ex_po G) a x → ¬ related (ex_po G) x a" strict_order_asym)
				(n #"ex_wf G → x ∈ ex_init G ∧ a ∈ ex_E G ∧ ¬ a ∈ ex_init G → related (ex_po G) x a" ex_po_init)
				(by taut w e o s r n)))
		(theorem F pub yq_future_po ((G M W N F class) (i a x set))
			#"yq_graph G M W N F → bytes_at F i a → (yq_future F (ms i) x ↔ related (ex_po G) a x)"
			(proof
				(i1 #"yq_graph G M W N F → bytes_at F i a → pNat i" yq_graph_nat)
				(j1 #"yq_graph G M W N F → bytes_at F j x → pNat j" yq_graph_nat)
				(b #"pNat i ∧ pNat j → (¬ paLT j (ms i) ↔ paLT i j)" yq_cut_after)
				(o #"yq_graph G M W N F → bytes_at F i a ∧ bytes_at F j x → (paLT i j ↔ related (ex_po G) a x)" yq_graph_po)
				(k #"yq_graph G M W N F ∧ bytes_at F i a → bytes_at F j x ∧ ¬ paLT j (ms i) → related (ex_po G) a x" (by taut i1 j1 b o))
				(g #"yq_graph G M W N F ∧ bytes_at F i a → yq_future F (ms i) x → related (ex_po G) a x" (!! opsElim j k))
				(a1 #"yq_graph G M W N F → bytes_at F i a → related (ex_po G) a x → x ∈ ex_E G ∧ ¬ x ∈ ex_init G" yq_graph_after)
				(n #"yq_graph G M W N F → x ∈ ex_E G ∧ ¬ x ∈ ex_init G → ∃ j bytes_at F j x" (!! yq_graph_index j))
				(f #"bytes_at F j x ∧ ¬ paLT j (ms i) → yq_future F (ms i) x" yq_future_of)
				(p #"yq_graph G M W N F ∧ bytes_at F i a ∧ related (ex_po G) a x → bytes_at F j x → yq_future F (ms i) x" (by taut i1 j1 b o f))
				(q #"yq_graph G M W N F ∧ bytes_at F i a ∧ related (ex_po G) a x → ∃ j bytes_at F j x → yq_future F (ms i) x" (!! opsElim j p))
				(by taut g a1 n q)))
		(def F yq_clear ((G F I D class) (x set) (dummy y set)) wff #"¬ ∃ y (yq_future F I y ∧ y ∈ D ∧ related (ex_po G) y x)")
		(theorem F pub yq_clear_here ((G M W N F D class) (i a set)) #"yq_graph G M W N F → bytes_at F i a → yq_clear G F i D a"
			(proof
				(o #"yq_graph G M W N F → bytes_at F j y ∧ bytes_at F i a → (paLT j i ↔ related (ex_po G) y a)" yq_graph_po)
				(k #"yq_graph G M W N F ∧ bytes_at F i a → bytes_at F j y ∧ ¬ paLT j i → ¬ related (ex_po G) y a" (by taut o))
				(n #"yq_graph G M W N F ∧ bytes_at F i a → yq_future F i y → ¬ related (ex_po G) y a" (!! opsElim j k))
				(p #"yq_future F i y ∧ y ∈ D ∧ related (ex_po G) y a → ¬ (yq_graph G M W N F ∧ bytes_at F i a)" (by taut n))
				(q #"∃ y (yq_future F i y ∧ y ∈ D ∧ related (ex_po G) y a) → ¬ (yq_graph G M W N F ∧ bytes_at F i a)" (!! eex y p))
				(exp (Lcon2 q))))
		(theorem F pub yq_clear_step ((G M W N F D class) (i a x set))
			#"yq_graph G M W N F → bytes_at F i a → ¬ a ∈ D → yq_clear G F (ms i) D x → yq_clear G F i D x"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i a → (yq_future F i y ↔ y = a ∨ yq_future F (ms i) y)" yq_future_step)
				(c #"y = a → (y ∈ D ↔ a ∈ D)" (by congr))
				(k #"yq_graph G M W N F ∧ bytes_at F i a ∧ ¬ a ∈ D → yq_future F i y ∧ y ∈ D ∧ related (ex_po G) y x → yq_future F (ms i) y ∧ y ∈ D ∧ related (ex_po G) y x" (by taut s c))
				(exp (exp (con3d (!! eximd y k))))))
		(theorem F pub yq_clear_po ((G M W N F D class) (i a x set) (bound y set))
			#"yq_graph G M W N F → bytes_at F i a → (yq_clear G F (ms i) D x ↔ ¬ ∃ y (y ∈ D ∧ (related (ex_po G) a y ∧ related (ex_po G) y x)))"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i a → (yq_future F (ms i) y ↔ related (ex_po G) a y)" yq_future_po)
				(k #"yq_graph G M W N F ∧ bytes_at F i a → (yq_future F (ms i) y ∧ y ∈ D ∧ related (ex_po G) y x ↔ y ∈ D ∧ (related (ex_po G) a y ∧ related (ex_po G) y x))" (by taut s))
				(exp (noteqd (!! exeqd y k)))))))
