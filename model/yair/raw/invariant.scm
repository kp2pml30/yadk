(define-library (model yair raw invariant)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw covered) F) model/yair/raw/covered:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/invariant"))
		(import-unit F model/yair/raw/covered:F)
		# The memory and the trace before action I agree with the accesses still to come
		(def F local yq_inv ((G F I U H class)) wff
			#"yq_functional U ∧ yq_live G F I U ∧ yq_reads G F I U ∧ yq_special G F I ym_space (ym_domain U) ∧ yq_special G F I ym_io H ∧ yq_final G F I H")
		(theorem F yq_inv_functional ((G F I U H class)) #"yq_inv G F I U H → yq_functional U" 'an5l)
		(theorem F yq_inv_live ((G F I U H class)) #"yq_inv G F I U H → yq_live G F I U" 'an4lr)
		(theorem F yq_inv_reads ((G F I U H class)) #"yq_inv G F I U H → yq_reads G F I U" 'an3lr)
		(theorem F yq_inv_space ((G F I U H class)) #"yq_inv G F I U H → yq_special G F I ym_space (ym_domain U)" 'anllr)
		(theorem F yq_inv_io ((G F I U H class)) #"yq_inv G F I U H → yq_special G F I ym_io H" 'anlr)
		(theorem F yq_inv_final ((G F I U H class)) #"yq_inv G F I U H → yq_final G F I H" 'anr)
		(theorem F yq_inv_zero ((G M W N F P T class)) #"yq_graph G M W N F → ym_wf P T M → yq_inv G F mz M mz"
			(proof
				(f #"ym_wf P T M → yq_functional M" yq_wf_functional)
				(l #"yq_graph G M W N F → yq_live G F mz M" yq_live_zero)
				(r #"yq_graph G M W N F → yq_reads G F mz M" yq_reads_zero)
				(s #"yq_graph G M W N F → yq_special G F mz ym_space (ym_domain M)" yq_special_space)
				(o #"yq_graph G M W N F → yq_special G F mz ym_io mz" yq_special_io)
				(t #"yq_graph G M W N F → yq_final G F mz mz" yq_final_zero)
				(by taut f l r s o t (yq_inv G F mz M mz))))
		(theorem F yq_inv_end ((G M W N F U H class)) #"yq_graph G M W N F → yq_inv G F N U H → ym_trace G H"
			'(syl5 yq_inv_final yq_final_end))
		# A store replaces the value of its own location and leaves the other special location alone
		(def F local yq_after ((G L X Y class) (v set)) wff
			#"(v ∈ yq_stores G L ∧ Y = ex_val G v) ∨ (¬ v ∈ yq_stores G L ∧ Y = X)")
		(theorem F yq_after_skip ((G L X class) (v set)) #"¬ v ∈ ex_W G → yq_after G L X X v"
			(proof
				(s #"v ∈ yq_stores G L ↔ v ∈ ex_W G ∧ ex_loc G v = L" yq_stores_at)
				(e #"X = X" mEqId)
				(by taut s e (yq_after G L X X v))))
		(theorem F yq_after_other ((G L X Y E class) (v set) (n #"¬ E = L"))
			#"ex_loc G v = E → Y = X → yq_after G L X Y v"
			(proof
				(s #"v ∈ yq_stores G L ↔ v ∈ ex_W G ∧ ex_loc G v = L" yq_stores_at)
				(e #"ex_loc G v = E → ex_loc G v = L → E = L" Teqtr3)
				(by taut s e n (yq_after G L X Y v))))
		(theorem F yq_after_write ((G L X Y Z class) (v set))
			#"v ∈ ex_W G → ex_loc G v = L → ex_val G v = Z → Y = Z → yq_after G L X Y v"
			(proof
				(s #"v ∈ yq_stores G L ↔ v ∈ ex_W G ∧ ex_loc G v = L" yq_stores_at)
				(e #"Y = Z → ex_val G v = Z → Y = ex_val G v" Teqtr4)
				(by taut s e (yq_after G L X Y v))))
		(theorem F yq_after_live ((G M W N F U V class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → yq_after G ym_space (ym_domain U) (ym_domain V) v → yq_live G F (ms i) V"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → ¬ v ∈ yq_stores G ym_space → ym_domain V = ym_domain U → yq_live G F (ms i) V" yq_live_step)
				(w #"yq_graph G M W N F → bytes_at F i v → v ∈ yq_stores G ym_space → ym_domain V = ex_val G v → yq_live G F (ms i) V" yq_live_space)
				(by taut s w (yq_after G ym_space (ym_domain U) (ym_domain V) v))))
		(theorem F yq_after_special ((G M W N F L X Y class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_special G F i L X → yq_after G L X Y v → yq_special G F (ms i) L Y"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i v → ¬ v ∈ yq_stores G L → yq_special G F i L X → yq_special G F (ms i) L X" yq_special_step)
				(w #"yq_graph G M W N F → bytes_at F i v → v ∈ yq_stores G L → yq_special G F (ms i) L (ex_val G v)" yq_special_store)
				(a #"Y = X → (yq_special G F (ms i) L Y ↔ yq_special G F (ms i) L X)" (by congr))
				(b #"Y = ex_val G v → (yq_special G F (ms i) L Y ↔ yq_special G F (ms i) L (ex_val G v))" (by congr))
				(by taut s w a b (yq_after G L X Y v))))
		(theorem F yq_after_final ((G M W N F H J class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_final G F i H → yq_after G ym_io H J v → yq_final G F (ms i) J"
			(proof
				(s #"yq_graph G M W N F → bytes_at F i v → ¬ v ∈ yq_stores G ym_io → yq_final G F i H → yq_final G F (ms i) H" yq_final_step)
				(w #"yq_graph G M W N F → bytes_at F i v → v ∈ yq_stores G ym_io → yq_final G F (ms i) (ex_val G v)" yq_final_store)
				(a #"J = H → (yq_final G F (ms i) J ↔ yq_final G F (ms i) H)" (by congr))
				(b #"J = ex_val G v → (yq_final G F (ms i) J ↔ yq_final G F (ms i) (ex_val G v))" (by congr))
				(by taut s w a b (yq_after G ym_io H J v))))
		(theorem F yq_inv_next ((G M W N F U H V J class) (i v set))
			#"yq_graph G M W N F → bytes_at F i v → yq_inv G F i U H → yq_functional V → yq_reads G F (ms i) V → yq_after G ym_space (ym_domain U) (ym_domain V) v → yq_after G ym_io H J v → yq_inv G F (ms i) V J"
			(proof
				(l #"yq_graph G M W N F → bytes_at F i v → yq_live G F i U → yq_after G ym_space (ym_domain U) (ym_domain V) v → yq_live G F (ms i) V" yq_after_live)
				(s #"yq_graph G M W N F → bytes_at F i v → yq_special G F i ym_space (ym_domain U) → yq_after G ym_space (ym_domain U) (ym_domain V) v → yq_special G F (ms i) ym_space (ym_domain V)" yq_after_special)
				(o #"yq_graph G M W N F → bytes_at F i v → yq_special G F i ym_io H → yq_after G ym_io H J v → yq_special G F (ms i) ym_io J" yq_after_special)
				(t #"yq_graph G M W N F → bytes_at F i v → yq_final G F i H → yq_after G ym_io H J v → yq_final G F (ms i) J" yq_after_final)
				(by taut l s o t (yq_inv G F i U H) (yq_inv G F (ms i) V J))))
	))
