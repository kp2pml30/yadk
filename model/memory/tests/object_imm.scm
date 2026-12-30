(define-library (model memory tests object_imm)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory object imm) F) model/memory/object/imm:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/object_imm"))
		(import-unit F model/memory/object/imm:F)
		(theorem F pub object_imm_wf ((G class)) #"object_imm G → ex_wf G"
			(proof
				(c #"object_imm G → object_consistent G" object_imm_consistent)
				(w #"object_consistent G → ex_wf G" consistent_wf)
				(by taut c w)))
		(theorem F pub object_imm_not_back ((G class) (a b set)) #"object_imm G → related (object_rhb G) a b → ¬ related (ex_eco G) b a"
			(proof
				(c #"object_imm G → object_consistent G" object_imm_consistent)
				(k #"object_consistent G → object_coherent G ∧ object_atomic G" consistent_c20)
				(h #"object_coherent G → related (object_rhb G) a b → ¬ a = b ∧ ¬ related (ex_eco G) b a" coherent_at)
				(by taut c k h)))
		(theorem F pub sw_is_imm_hb ((G class) (a b set)) #"ex_wf G → related (object_sw G) a b → related (imm_hb G) a b"
			(proof
				(s #"ex_wf G → object_sw G ⊆ imm_sw G" object_sw_imm)
				(r #"object_sw G ⊆ imm_sw G → related (object_sw G) a b → related (imm_sw G) a b" related_sub)
				(h #"imm_sw G ⊆ imm_hb G" imm_sw_sub_hb)
				(q #"imm_sw G ⊆ imm_hb G → related (imm_sw G) a b → related (imm_hb G) a b" related_sub)
				(by taut s r h q)))
		(theorem F pub object_imm_empty () #"object_imm empty_class"
			(proof
				(u #"object_imm empty_class ↔ imm_consistent empty_class ∧ (wf_new empty_class ∧ typed empty_class ∧ fresh empty_class)" Lbiid)
				(i #"imm_consistent empty_class" imm_consistent_empty)
				(nw #"wf_new empty_class" wf_new_empty)
				(ty #"typed empty_class" typed_empty)
				(fr #"fresh empty_class" fresh_empty)
				(by taut u i nw ty fr)))))
