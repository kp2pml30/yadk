(define-library (model yair raw special)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw live) F) model/yair/raw/live:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/special"))
		(import-unit F model/yair/raw/live:F)
		(theorem F pub yq_read_init ((G M W N F L class) (r set) (bound u set))
			#"yq_graph G M W N F → r ∈ ex_R G → ex_loc G r = L → yq_clear G F mz (yq_stores G L) r → ∃ u (u ∈ ex_init G ∧ ex_loc G u = ex_loc G r ∧ ex_val G u = ex_val G r)"
			(proof
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(c #"ex_complete G → r ∈ ex_R G → ∃ u related (ex_rf G) u r" (!! ex_complete_at u))
				(h #"ex_wf G → related (ex_rf G) u r → (u ∈ ex_W G ∧ r ∈ ex_R G) ∧ (ex_loc G u = ex_loc G r ∧ ex_val G u = ex_val G r)" ex_rf_at)
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(p #"single_consistent G → related (ex_rf G) u r → related (ex_po G) u r" single_rf_po)
				(t #"ex_loc G u = ex_loc G r → ex_loc G r = L → ex_loc G u = L" Teqtr)
				(d #"u ∈ yq_stores G L ↔ u ∈ ex_W G ∧ ex_loc G u = L" yq_stores_at)
				(i #"yq_graph G M W N F → yq_clear G F mz (yq_stores G L) r → u ∈ yq_stores G L ∧ related (ex_po G) u r → u ∈ ex_init G" yq_clear_init)
				(k #"yq_graph G M W N F ∧ ex_loc G r = L ∧ yq_clear G F mz (yq_stores G L) r → related (ex_rf G) u r → u ∈ ex_init G ∧ ex_loc G u = ex_loc G r ∧ ex_val G u = ex_val G r" (by taut w h s p t d i))
				(e #"yq_graph G M W N F ∧ ex_loc G r = L ∧ yq_clear G F mz (yq_stores G L) r → ∃ u related (ex_rf G) u r → ∃ u (u ∈ ex_init G ∧ ex_loc G u = ex_loc G r ∧ ex_val G u = ex_val G r)" (!! eximd u k))
				(by taut w c e)))
		(def F yq_special ((G F I L X class) (dummy x set)) wff
			#"∀ x (yq_future F I x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F I (yq_stores G L) x → ex_val G x = X)")
		(theorem F yq_special_at ((G F I L X class) (x set))
			#"yq_special G F I L X → yq_future F I x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F I (yq_stores G L) x → ex_val G x = X"
			(proof
				(h #"yq_special G F I L X → ∀ r (yq_future F I r ∧ r ∈ ex_R G ∧ ex_loc G r = L ∧ yq_clear G F I (yq_stores G L) r → ex_val G r = X)" Lid)
				(by inst h x)))
		(theorem F yq_special_start ((G M W N F L X class) (bound u set) (h #"ym_init G M → u ∈ ex_init G → ex_loc G u = L → ex_val G u = X"))
			#"yq_graph G M W N F → yq_special G F mz L X"
			(proof
				(i #"yq_graph G M W N F → ym_init G M" yq_graph_init)
				(t #"ex_loc G u = ex_loc G x → ex_loc G x = L → ex_loc G u = L" Teqtr)
				(v #"ex_val G u = ex_val G x → ex_val G u = X → ex_val G x = X" Teqtr3)
				(k #"u ∈ ex_init G ∧ ex_loc G u = ex_loc G x ∧ ex_val G u = ex_val G x → ym_init G M → ex_loc G x = L → ex_val G x = X" (by taut h t v))
				(e #"∃ u (u ∈ ex_init G ∧ ex_loc G u = ex_loc G x ∧ ex_val G u = ex_val G x) → ym_init G M → ex_loc G x = L → ex_val G x = X" (!! eex u k))
				(r #"yq_graph G M W N F → x ∈ ex_R G → ex_loc G x = L → yq_clear G F mz (yq_stores G L) x → ∃ u (u ∈ ex_init G ∧ ex_loc G u = ex_loc G x ∧ ex_val G u = ex_val G x)" (!! yq_read_init u))
				(j #"yq_graph G M W N F → yq_future F mz x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F mz (yq_stores G L) x → ex_val G x = X" (by taut i e r))
				(!! iald x j)))
		(theorem F pub yq_special_space ((G M W N F class)) #"yq_graph G M W N F → yq_special G F mz ym_space (ym_domain M)"
			'(!! yq_special_start u yq_init_space))
		(theorem F pub yq_special_io ((G M W N F class)) #"yq_graph G M W N F → yq_special G F mz ym_io mz"
			'(!! yq_special_start u yq_init_io))
		(theorem F pub yq_special_here ((G M W N F L X class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → yq_special G F i L X → a ∈ ex_R G ∧ ex_loc G a = L → ex_val G a = X"
			(proof
				(f #"yq_graph G M W N F → bytes_at F i a → yq_future F i a" yq_future_here)
				(c #"yq_graph G M W N F → bytes_at F i a → yq_clear G F i (yq_stores G L) a" yq_clear_here)
				(r #"yq_special G F i L X → yq_future F i a ∧ a ∈ ex_R G ∧ ex_loc G a = L ∧ yq_clear G F i (yq_stores G L) a → ex_val G a = X" yq_special_at)
				(by taut f c r)))
		(theorem F pub yq_special_step ((G M W N F L X class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → ¬ a ∈ yq_stores G L → yq_special G F i L X → yq_special G F (ms i) L X"
			(proof
				(f #"yq_graph G M W N F → bytes_at F i a → (yq_future F i x ↔ x = a ∨ yq_future F (ms i) x)" yq_future_step)
				(c #"yq_graph G M W N F → bytes_at F i a → ¬ a ∈ yq_stores G L → yq_clear G F (ms i) (yq_stores G L) x → yq_clear G F i (yq_stores G L) x" yq_clear_step)
				(r #"yq_special G F i L X → yq_future F i x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F i (yq_stores G L) x → ex_val G x = X" yq_special_at)
				(k #"yq_graph G M W N F ∧ bytes_at F i a ∧ ¬ a ∈ yq_stores G L ∧ yq_special G F i L X → yq_future F (ms i) x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F (ms i) (yq_stores G L) x → ex_val G x = X" (by taut f c r))
				(exp (exp (exp (!! iald x k))))))
		# The intervening stores in yq_last_rf are exactly the ones that yq_clear excludes
		(theorem F yq_special_last ((G M W N F L class) (i a x set) (bound v set))
			#"yq_graph G M W N F → bytes_at F i a → ex_loc G x = L → yq_clear G F (ms i) (yq_stores G L) x → ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G x) ∧ (related (ex_po G) a v ∧ related (ex_po G) v x))"
			(proof
				(c #"yq_graph G M W N F → bytes_at F i a → (yq_clear G F (ms i) (yq_stores G L) x ↔ ¬ ∃ v (v ∈ yq_stores G L ∧ (related (ex_po G) a v ∧ related (ex_po G) v x)))" (!! yq_clear_po v))
				(d #"v ∈ yq_stores G L ↔ v ∈ ex_W G ∧ ex_loc G v = L" yq_stores_at)
				(t #"ex_loc G v = ex_loc G x → ex_loc G x = L → ex_loc G v = L" Teqtr)
				(k #"ex_loc G x = L → (v ∈ ex_W G ∧ ex_loc G v = ex_loc G x) ∧ (related (ex_po G) a v ∧ related (ex_po G) v x) → v ∈ yq_stores G L ∧ (related (ex_po G) a v ∧ related (ex_po G) v x)" (by taut d t))
				(e #"ex_loc G x = L → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G x) ∧ (related (ex_po G) a v ∧ related (ex_po G) v x)) → ∃ v (v ∈ yq_stores G L ∧ (related (ex_po G) a v ∧ related (ex_po G) v x))" (!! eximd v k))
				(by taut c e)))
		(theorem F pub yq_special_store ((G M W N F L class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → a ∈ yq_stores G L → yq_special G F (ms i) L (ex_val G a)"
			(proof
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(d #"a ∈ yq_stores G L ↔ a ∈ ex_W G ∧ ex_loc G a = L" yq_stores_at)
				(l #"ex_loc G a = L → ex_loc G x = L → ex_loc G a = ex_loc G x" (exp (mEqTrd anl (opsSym anr))))
				(p #"yq_graph G M W N F → bytes_at F i a → (yq_future F (ms i) x ↔ related (ex_po G) a x)" yq_future_po)
				(c #"yq_graph G M W N F → bytes_at F i a → ex_loc G x = L → yq_clear G F (ms i) (yq_stores G L) x → ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G x) ∧ (related (ex_po G) a v ∧ related (ex_po G) v x))" (!! yq_special_last v))
				(r #"single_consistent G → (a ∈ ex_W G ∧ x ∈ ex_R G) ∧ ex_loc G a = ex_loc G x ∧ related (ex_po G) a x → ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G x) ∧ (related (ex_po G) a v ∧ related (ex_po G) v x)) → related (ex_rf G) a x" (!! yq_last_rf v))
				(h #"ex_wf G → related (ex_rf G) a x → (a ∈ ex_W G ∧ x ∈ ex_R G) ∧ (ex_loc G a = ex_loc G x ∧ ex_val G a = ex_val G x)" ex_rf_at)
				(t #"ex_val G a = ex_val G x → ex_val G x = ex_val G a" Teqcom)
				(k #"yq_graph G M W N F ∧ bytes_at F i a ∧ a ∈ yq_stores G L → yq_future F (ms i) x ∧ x ∈ ex_R G ∧ ex_loc G x = L ∧ yq_clear G F (ms i) (yq_stores G L) x → ex_val G x = ex_val G a" (by taut s w d l p c r h t))
				(exp (exp (!! iald x k)))))
		(def F yq_final ((G F I H class) (dummy x set)) wff #"¬ ∃ x (yq_future F I x ∧ x ∈ yq_stores G ym_io) → ym_trace G H")
		(theorem F yq_final_parts ((G F I H class) (bound x set))
			#"yq_final G F I H ↔ (¬ ∃ x (yq_future F I x ∧ x ∈ yq_stores G ym_io) → ym_trace G H)" (proof Lbiid))
		(theorem F yq_trace_parts ((G H class) (bound x y set))
			#"ym_trace G H ↔ (H = mz ∧ ¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)) ∨ ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y)" (proof Lbiid))
		(theorem F yq_trace_last ((G H class) (a set) (bound y set))
			#"a ∈ yq_stores G ym_io → ex_val G a = H → ¬ ∃ y related (ex_mo G) a y → ym_trace G H"
			(proof
				(d #"a ∈ yq_stores G ym_io ↔ a ∈ ex_W G ∧ ex_loc G a = ym_io" yq_stores_at)
				(k #"a ∈ yq_stores G ym_io ∧ ex_val G a = H ∧ ¬ ∃ y related (ex_mo G) a y → (a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = H ∧ ¬ ∃ y related (ex_mo G) a y" (by taut d))
				(e #"a ∈ yq_stores G ym_io ∧ ex_val G a = H ∧ ¬ ∃ y related (ex_mo G) a y → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y)" (by exi k a))
				(t #"ym_trace G H ↔ (H = mz ∧ ¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)) ∨ ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = H ∧ ¬ ∃ y related (ex_mo G) x y)" (!! yq_trace_parts x y))
				(by taut e t)))
		(theorem F yq_mo_io ((G class) (a y set))
			#"ex_wf G → a ∈ yq_stores G ym_io → related (ex_mo G) a y → y ∈ yq_stores G ym_io"
			(proof
				(d #"a ∈ yq_stores G ym_io ↔ a ∈ ex_W G ∧ ex_loc G a = ym_io" yq_stores_at)
				(e #"y ∈ yq_stores G ym_io ↔ y ∈ ex_W G ∧ ex_loc G y = ym_io" yq_stores_at)
				(m #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(w #"strict_order (ex_W G) (ex_mo G) → related (ex_mo G) a y → a ∈ ex_W G ∧ y ∈ ex_W G" strict_order_on)
				(l #"ex_wf G → related (ex_mo G) a y → ex_loc G a = ex_loc G y" ex_mo_loc)
				(t #"ex_loc G a = ex_loc G y → ex_loc G a = ym_io → ex_loc G y = ym_io" Teqtr3)
				(by taut d e m w l t)))
		# Without a store of its own the thread leaves only the init write, if any
		(theorem F yq_io_init ((G M W N F class) (a set) (bound x set))
			#"yq_graph G M W N F → ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → a ∈ yq_stores G ym_io → a ∈ ex_init G"
			(proof
				(f #"yq_graph G M W N F → (yq_future F mz a ↔ a ∈ ex_E G ∧ ¬ a ∈ ex_init G)" yq_future_zero)
				(d #"a ∈ yq_stores G ym_io ↔ a ∈ ex_W G ∧ ex_loc G a = ym_io" yq_stores_at)
				(w #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(k #"yq_future F mz a ∧ a ∈ yq_stores G ym_io → yq_future F mz a ∧ a ∈ yq_stores G ym_io" Lid)
				(e #"yq_future F mz a ∧ a ∈ yq_stores G ym_io → ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io)" (by exi k a))
				(by taut f d w e)))
		(theorem F yq_io_last_init ((G M W N F class) (a set) (bound x set))
			#"yq_graph G M W N F → ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → a ∈ ex_W G ∧ ex_loc G a = ym_io → ym_trace G mz"
			(proof
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(d #"a ∈ yq_stores G ym_io ↔ a ∈ ex_W G ∧ ex_loc G a = ym_io" yq_stores_at)
				(p #"yq_graph G M W N F → ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → a ∈ yq_stores G ym_io → a ∈ ex_init G" (!! yq_io_init x))
				(q #"yq_graph G M W N F → ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → y ∈ yq_stores G ym_io → y ∈ ex_init G" (!! yq_io_init x))
				(r #"ex_wf G → a ∈ yq_stores G ym_io → related (ex_mo G) a y → y ∈ yq_stores G ym_io" yq_mo_io)
				(u #"ex_wf G → a ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G a = ex_loc G y → a = y" ex_init_unique)
				(l #"ex_wf G → related (ex_mo G) a y → ex_loc G a = ex_loc G y" ex_mo_loc)
				(m #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(n #"strict_order (ex_W G) (ex_mo G) → ¬ related (ex_mo G) y y" strict_order_irrefl)
				(c #"a = y → (related (ex_mo G) a y ↔ related (ex_mo G) y y)" (by congr))
				(k #"related (ex_mo G) a y → ¬ (yq_graph G M W N F ∧ ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) ∧ a ∈ yq_stores G ym_io)" (by taut w p q r u l m n c))
				(e #"∃ y related (ex_mo G) a y → ¬ (yq_graph G M W N F ∧ ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) ∧ a ∈ yq_stores G ym_io)" (!! eex y k))
				(i #"yq_graph G M W N F → ym_init G M" yq_graph_init)
				(v #"ym_init G M → a ∈ ex_init G → ex_loc G a = ym_io → ex_val G a = mz" yq_init_io)
				(t #"a ∈ yq_stores G ym_io → ex_val G a = mz → ¬ ∃ y related (ex_mo G) a y → ym_trace G mz" (!! yq_trace_last y))
				(by taut d p e i v t)))
		(theorem F pub yq_final_zero ((G M W N F class)) #"yq_graph G M W N F → yq_final G F mz mz"
			(proof
				(h #"yq_graph G M W N F ∧ ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → a ∈ ex_W G ∧ ex_loc G a = ym_io → ym_trace G mz" (imp (!! yq_io_last_init x)))
				(e #"yq_graph G M W N F ∧ ¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → ∃ a (a ∈ ex_W G ∧ ex_loc G a = ym_io) → ym_trace G mz" (!! opsElim a h))
				(z #"mz = mz" mEqId)
				(t #"ym_trace G mz ↔ (mz = mz ∧ ¬ ∃ a (a ∈ ex_W G ∧ ex_loc G a = ym_io)) ∨ ∃ a ((a ∈ ex_W G ∧ ex_loc G a = ym_io) ∧ ex_val G a = mz ∧ ¬ ∃ y related (ex_mo G) a y)" (!! yq_trace_parts a y))
				(f #"yq_final G F mz mz ↔ (¬ ∃ x (yq_future F mz x ∧ x ∈ yq_stores G ym_io) → ym_trace G mz)" (!! yq_final_parts x))
				(by taut e z t f)))
		(theorem F pub yq_final_step ((G M W N F H class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → ¬ a ∈ yq_stores G ym_io → yq_final G F i H → yq_final G F (ms i) H"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i a → (yq_future F i x ↔ x = a ∨ yq_future F (ms i) x)" yq_future_step)
				(c #"x = a → (x ∈ yq_stores G ym_io ↔ a ∈ yq_stores G ym_io)" (by congr))
				(k #"yq_graph G M W N F ∧ bytes_at F i a ∧ ¬ a ∈ yq_stores G ym_io → yq_future F i x ∧ x ∈ yq_stores G ym_io → yq_future F (ms i) x ∧ x ∈ yq_stores G ym_io" (by taut s c))
				(e #"yq_graph G M W N F ∧ bytes_at F i a ∧ ¬ a ∈ yq_stores G ym_io → ∃ x (yq_future F i x ∧ x ∈ yq_stores G ym_io) → ∃ x (yq_future F (ms i) x ∧ x ∈ yq_stores G ym_io)" (!! eximd x k))
				(p #"yq_final G F i H ↔ (¬ ∃ x (yq_future F i x ∧ x ∈ yq_stores G ym_io) → ym_trace G H)" (!! yq_final_parts x))
				(q #"yq_final G F (ms i) H ↔ (¬ ∃ x (yq_future F (ms i) x ∧ x ∈ yq_stores G ym_io) → ym_trace G H)" (!! yq_final_parts x))
				(by taut e p q)))
		(theorem F pub yq_final_store ((G M W N F class) (i a set))
			#"yq_graph G M W N F → bytes_at F i a → a ∈ yq_stores G ym_io → yq_final G F (ms i) (ex_val G a)"
			(proof
				(s #"yq_graph G M W N F → single_consistent G ∧ imm_wf G" yq_graph_single)
				(w #"yq_graph G M W N F → ex_wf G ∧ ex_complete G" yq_graph_wf)
				(m #"single_consistent G → related (ex_mo G) a y → related (ex_po G) a y" single_mo_po)
				(r #"ex_wf G → a ∈ yq_stores G ym_io → related (ex_mo G) a y → y ∈ yq_stores G ym_io" yq_mo_io)
				(p #"yq_graph G M W N F → bytes_at F i a → (yq_future F (ms i) y ↔ related (ex_po G) a y)" yq_future_po)
				(k #"yq_graph G M W N F ∧ bytes_at F i a ∧ a ∈ yq_stores G ym_io → related (ex_mo G) a y → yq_future F (ms i) y ∧ y ∈ yq_stores G ym_io" (by taut s w m r p))
				(e #"yq_graph G M W N F ∧ bytes_at F i a ∧ a ∈ yq_stores G ym_io → ∃ y related (ex_mo G) a y → ∃ y (yq_future F (ms i) y ∧ y ∈ yq_stores G ym_io)" (!! eximd y k))
				(v #"ex_val G a = ex_val G a" mEqId)
				(t #"a ∈ yq_stores G ym_io → ex_val G a = ex_val G a → ¬ ∃ y related (ex_mo G) a y → ym_trace G (ex_val G a)" (!! yq_trace_last y))
				(f #"yq_final G F (ms i) (ex_val G a) ↔ (¬ ∃ y (yq_future F (ms i) y ∧ y ∈ yq_stores G ym_io) → ym_trace G (ex_val G a))" (!! yq_final_parts y))
				(by taut e v t f)))
		(theorem F pub yq_final_end ((G M W N F H class)) #"yq_graph G M W N F → yq_final G F N H → ym_trace G H"
			(proof
				(n #"yq_graph G M W N F → ¬ yq_future F N x" yq_future_end)
				(k #"yq_future F N x ∧ x ∈ yq_stores G ym_io → ¬ yq_graph G M W N F" (by taut n))
				(e #"∃ x (yq_future F N x ∧ x ∈ yq_stores G ym_io) → ¬ yq_graph G M W N F" (!! eex x k))
				(f #"yq_final G F N H ↔ (¬ ∃ x (yq_future F N x ∧ x ∈ yq_stores G ym_io) → ym_trace G H)" (!! yq_final_parts x))
				(by taut e f)))
	))
