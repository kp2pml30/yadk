(define-library (model yair raw paths)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw invariant) F) model/yair/raw/invariant:)
		(prefix (only (model yair raw covered) F) model/yair/raw/covered:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/paths"))
		(import-unit F model/yair/raw/invariant:F)
		(import-unit F model/yair/raw/covered:F)
		(def F yq_included ((S W class) (dummy i a set)) wff #"∀ i ∀ a (bytes_at S i a → bytes_at W i a)")
		(theorem F pub yq_included_at ((S W class) (i a set)) #"yq_included S W → bytes_at S i a → bytes_at W i a"
			(proof
				(h #"yq_included S W → ∀ j ∀ b (bytes_at S j b → bytes_at W j b)" Lid)
				(by inst h i a)))
		(theorem F pub yq_included_refl ((S class)) #"yq_included S S" (proof (!! ax_gen i (!! ax_gen a Lid))))
		(theorem F pub yq_included_trans ((S T W class)) #"yq_included S T → yq_included T W → yq_included S W"
			(proof
				(s #"yq_included S T → bytes_at S i a → bytes_at T i a" yq_included_at)
				(t #"yq_included T W → bytes_at T i a → bytes_at W i a" yq_included_at)
				(h #"yq_included S T ∧ yq_included T W → bytes_at S i a → bytes_at W i a" (by taut s t))
				(exp (!! iald i (!! iald a h)))))
		(theorem F pub yq_domain_defined ((U V class) (a set)) #"ym_domain V = ym_domain U → value_defined V a → value_defined U a"
			(proof
				(v #"a ∈ ym_domain V ↔ value_defined V a" yq_domain_at)
				(u #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(e #"ym_domain V = ym_domain U → (a ∈ ym_domain V ↔ a ∈ ym_domain U)" (by congr))
				(by taut v u e)))
		(theorem F yq_domain_defined_set ((U V A class)) #"ym_domain V = ym_domain U → is_set A → value_defined V A → value_defined U A"
			(proof
				(d #"ym_domain V = ym_domain U → value_defined V a → value_defined U a" yq_domain_defined)
				(c #"a = A → ((value_defined V a → value_defined U a) ↔ (value_defined V A → value_defined U A))" (by congr))
				(h #"ym_domain V = ym_domain U → a = A → value_defined V A → value_defined U A" (by taut d c))
				(!! opsElim a h)))
		(theorem F pub yq_domain_mapped ((U V P K class)) #"ym_domain V = ym_domain U → is_set P → ym_mapped V P K → ym_mapped U P K"
			(proof
				(n #"word_below K i → pNat i" (word_belowNat Lid))
				(s #"is_set P → pNat i → is_set (pAdd P i)" yq_add_set)
				(m #"ym_mapped V P K → word_below K i → value_defined V (pAdd P i)" yq_mapped_at)
				(d #"ym_domain V = ym_domain U → is_set (pAdd P i) → value_defined V (pAdd P i) → value_defined U (pAdd P i)" yq_domain_defined_set)
				(h #"ym_domain V = ym_domain U ∧ is_set P ∧ ym_mapped V P K → word_below K i → value_defined U (pAdd P i)" (by taut n s m d))
				(exp (exp (!! iald i h)))))
		# A step has the actions S so far, and the run has W
		(def F local yq_ready ((G M W N F S I U H class)) wff #"yq_graph G M W N F ∧ yq_included S W ∧ pNat I ∧ yq_inv G F I U H")
		(theorem F yq_ready_of ((G M W N F S I U H class))
			#"yq_graph G M W N F → yq_included S W → pNat I → yq_inv G F I U H → yq_ready G M W N F S I U H" '(exp (exp (exp Lid))))
		(theorem F yq_ready_graph ((G M W N F S I U H class)) #"yq_ready G M W N F S I U H → yq_graph G M W N F" 'an3l)
		(theorem F yq_ready_included ((G M W N F S I U H class)) #"yq_ready G M W N F S I U H → yq_included S W" 'anllr)
		(theorem F yq_ready_nat ((G M W N F S I U H class)) #"yq_ready G M W N F S I U H → pNat I" 'anlr)
		(theorem F yq_ready_inv ((G M W N F S I U H class)) #"yq_ready G M W N F S I U H → yq_inv G F I U H" 'anr)
		(theorem F yq_ready_at ((G M W N F S I U H class) (i a set)) #"yq_ready G M W N F S I U H → bytes_at S i a → bytes_at W i a"
			'(Lsyl yq_included_at yq_ready_included))
		# A segment of S reaches a new memory and trace and leaves the invariant there
		(def F local yq_path ((G F S I U H J V R class) (dummy q z set)) wff
			#"yq_inv G F J V R ∧ ∃ q ∃ z (q = pair I (pair U H) ∧ z = pair J (pair V R) ∧ reaches (yq_acts S) q z)")
		(theorem F yq_path_inv ((G F S I U H J V R class)) #"yq_path G F S I U H J V R → yq_inv G F J V R"
			(with-dummies (q z) 'anl))
		(theorem F yq_path_reaches ((G F S I U H J V R class) (bound q z set))
			#"yq_path G F S I U H J V R → ∃ q ∃ z (q = pair I (pair U H) ∧ z = pair J (pair V R) ∧ reaches (yq_acts S) q z)" 'anr)
		(theorem F yq_path_ready ((G M W N F S I U H J V R class))
			#"yq_ready G M W N F S I U H → yq_path G F S I U H J V R → pNat J → yq_ready G M W N F S J V R"
			(proof
				(i #"yq_path G F S I U H J V R → yq_inv G F J V R" yq_path_inv)
				(by taut i (yq_ready G M W N F S I U H) (yq_ready G M W N F S J V R))))
		(theorem F yq_path_empty ((G F S I U H class)) #"yq_inv G F I U H → yq_path G F S I U H I U H"
			(proof
				(h #"x = pair I (pair U H) → x = pair I (pair U H) ∧ x = pair I (pair U H) ∧ reaches (yq_acts S) x x" (iand (iand Lid Lid) (La1i reaches_refl)))
				(r #"x = pair I (pair U H) → ∃ q ∃ z (q = pair I (pair U H) ∧ z = pair I (pair U H) ∧ reaches (yq_acts S) q z)" (by exi h x x))
				(iand Lid (La1i (ax_mp ym_pair_set (!! eex x r))))))
		(theorem F yq_path_one_set ((G F S class) (i a m h v r set))
			#"bytes_at S i a → yq_act a m h v r → yq_inv G F (ms i) v r → yq_path G F S i m h (ms i) v r"
			(proof
				(p #"bytes_at S i a ↔ pair i a ∈ S" yq_pair_at)
				(e #"pair i a ∈ S ∧ yq_act a m h v r → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair v r) ∧ reaches (yq_acts S) q z)" (!! yq_one_set q z))
				(k #"bytes_at S i a ∧ yq_act a m h v r → ∃ q ∃ z (q = pair i (pair m h) ∧ z = pair (ms i) (pair v r) ∧ reaches (yq_acts S) q z)" (by taut p e))
				(exp (exp (iand anr (anwl k))))))
		(theorem F yq_end_sets ((bound v r set) (C wff) (V R class) (h #"v = V ∧ r = R → C"))
			#"is_set V ∧ is_set R → C" '(imp (!! eex v (!! opsElim r (exp h)))))
		(theorem F yq_path_one ((G F S V R class) (i a m h set))
			#"bytes_at S i a → yq_act a m h V R → yq_inv G F (ms i) V R → is_set V ∧ is_set R → yq_path G F S i m h (ms i) V R"
			(proof
				(o #"bytes_at S i a → yq_act a m h v r → yq_inv G F (ms i) v r → yq_path G F S i m h (ms i) v r" yq_path_one_set)
				(c #"v = V ∧ r = R → ((yq_act a m h v r → yq_inv G F (ms i) v r → yq_path G F S i m h (ms i) v r) ↔ (yq_act a m h V R → yq_inv G F (ms i) V R → yq_path G F S i m h (ms i) V R))" (by congr))
				(k #"v = V ∧ r = R → bytes_at S i a → yq_act a m h V R → yq_inv G F (ms i) V R → yq_path G F S i m h (ms i) V R" (by taut o c))
				(f #"is_set V ∧ is_set R → bytes_at S i a → yq_act a m h V R → yq_inv G F (ms i) V R → yq_path G F S i m h (ms i) V R" (!! yq_end_sets v r k))
				(by taut f)))
		(theorem F yq_path_chain ((G F S I U H J V R K X Y class))
			#"yq_path G F S I U H J V R → yq_path G F S J V R K X Y → yq_path G F S I U H K X Y"
			(proof
				(s #"yq_path G F S I U H J V R → ∃ a ∃ b (a = pair I (pair U H) ∧ b = pair J (pair V R) ∧ reaches (yq_acts S) a b)" (!! yq_path_reaches a b))
				(t #"yq_path G F S J V R K X Y → ∃ d ∃ c (d = pair J (pair V R) ∧ c = pair K (pair X Y) ∧ reaches (yq_acts S) d c)" (!! yq_path_reaches d c))
				(j #"∃ a ∃ b (a = pair I (pair U H) ∧ b = pair J (pair V R) ∧ reaches (yq_acts S) a b) → ∃ d ∃ c (d = pair J (pair V R) ∧ c = pair K (pair X Y) ∧ reaches (yq_acts S) d c) → ∃ q ∃ z (q = pair I (pair U H) ∧ z = pair K (pair X Y) ∧ reaches (yq_acts S) q z)" (!! yq_chain a b d c q z))
				(k #"yq_path G F S I U H J V R ∧ yq_path G F S J V R K X Y → ∃ q ∃ z (q = pair I (pair U H) ∧ z = pair K (pair X Y) ∧ reaches (yq_acts S) q z)" (by taut s t j))
				(exp (iand (anwr yq_path_inv) k))))
	))
