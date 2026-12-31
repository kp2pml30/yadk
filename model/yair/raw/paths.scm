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
	))
