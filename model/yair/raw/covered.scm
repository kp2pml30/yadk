(define-library (model yair raw covered)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw preserve) F) model/yair/raw/preserve:)
		(prefix (only (model yair raw labels) F) model/yair/raw/labels:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/covered"))
		(import-unit F model/yair/raw/preserve:F)
		(import-unit F model/yair/raw/labels:F)
		(def F yq_part ((W I S class) (dummy j v t set)) wff
			#"∀ j ∀ v ∀ t (pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v)")
		(theorem F pub yq_part_at ((W I S class) (j v t set))
			#"yq_part W I S → pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v"
			(proof
				(h #"yq_part W I S → ∀ i ∀ a ∀ u (pNat i ∧ bytes_at S i a ∧ pAdd I i = u → bytes_at W u a)" Lid)
				(by inst h j v t)))
		(theorem F pub yq_part_lookup ((W I S class) (j v t set))
			#"yq_part W I S → pNat j → bytes_at S j v → pAdd I j = t → bytes_at W t v"
			(proof
				(h #"yq_part W I S → pNat j ∧ bytes_at S j v ∧ pAdd I j = t → bytes_at W t v" yq_part_at)
				(by taut h)))
		(theorem F yq_covered_shrink ((G F I U Z class)) #"Z ⊆ ym_domain U → yq_covered G F I U Z"
			(proof
				(s #"Z ⊆ ym_domain U → a ∈ Z → a ∈ ym_domain U" sub_mem)
				(d #"a ∈ ym_domain U ↔ value_defined U a" yq_domain_at)
				(h #"Z ⊆ ym_domain U → yq_future F I r ∧ r ∈ ex_R G ∧ ym_touches G a r ∧ a ∈ Z ∧ yq_clear G F I (yq_affects G a) r → value_defined U a" (by taut s d))
				(!! iald r (!! iald a h))))
	))
